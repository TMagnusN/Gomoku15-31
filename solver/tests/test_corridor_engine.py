#!/usr/bin/env python3
"""Regression tests for timeout handling (Finding 2) and upward propagation (Finding 3)."""

import json
import os
import sys
import tempfile
import unittest
from unittest import mock

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, os.path.join(REPO_ROOT, "solver", "repair"))

import corridor_engine
import check_j10_all4
import check_a16_f10_cost


def _first_exception():
    path = os.path.join(REPO_ROOT, "solver", "repair", "exceptions.json")
    with open(path) as f:
        return json.load(f)[0]


class TestTimeoutHandling(unittest.TestCase):
    def _make_engine(self, tmpdir):
        corridor_engine.STATE_PATH = os.path.join(tmpdir, "corridor_state.json")
        corridor_engine.STATUS_PATH = os.path.join(tmpdir, "STATUS.md")
        corridor_engine.CAND_PATH = os.path.join(tmpdir, "CANDIDATE.json")
        corridor_engine.STOP_PATH = os.path.join(tmpdir, "STOP")
        return corridor_engine.CorridorEngine()

    def test_timeout_on_first_exception_is_unknown_not_dead(self):
        """Review counterexample (Finding 2):
        On the first exceptions.json position, if v295 returns OPEN and v298 returns TIMEOUT,
        corridor_engine must report UNKNOWN and must NOT mark the node DEAD / cost >= 30.
        """
        row = _first_exception()
        B = row["blackMoves"]
        W = row["whiteMoves"]
        with tempfile.TemporaryDirectory() as tmp:
            eng = self._make_engine(tmp)
            nid = eng.add_black_node("fixture_0", B, W)
            with mock.patch.object(corridor_engine, "run_v295", return_value=("OPEN", "OPEN")),                  mock.patch.object(corridor_engine, "run_v298", return_value=("TIMEOUT", "TIMEOUT")):
                eng.process_node(eng.nodes[nid])
            node = eng.nodes[nid]
            self.assertEqual(node["status"], "UNKNOWN")
            self.assertNotEqual(node["status"], "DEAD")
            self.assertNotIn(">= 30", node["note"])

    def test_exact_endgame_cost_timeout_returns_unknown(self):
        row = _first_exception()
        B = row["blackMoves"]
        W = row["whiteMoves"]
        H = row["horizon31"]
        with mock.patch.object(corridor_engine, "run_v298", return_value=("TIMEOUT", "TIMEOUT")):
            res = corridor_engine.exact_endgame_cost(B, W, H, 30)
        self.assertEqual(res, ("UNKNOWN", None, None))

    def test_unresolved_white_replies_not_counted_toward_cutoff(self):
        """Unresolved White replies (TIMEOUT) must not count toward limit and must yield UNKNOWN."""
        B = [112, 126, 141, 158, 113, 99, 111, 94, 156, 157, 125, 172, 114, 159]
        W = [128, 98, 143, 97, 95, 127, 96, 110, 171, 155, 173, 82, 115, 160]
        # H=3 (ply 29). Root v298 returns FALSE, PASS-gate returns TRUE for move 0 only (FALSE for rest),
        # ply-33 gate returns TRUE for move 0, and White replies all return TIMEOUT.
        def fake_v298(b, w, turn, h, **kwargs):
            if len(b) == len(B) and len(w) == len(W):
                return ("FALSE", "answer=FALSE")
            if len(b) == len(B) + 1 and len(w) == len(W) and turn == 1:
                return ("TRUE", "answer=TRUE") if b[-1] == 0 else ("FALSE", "answer=FALSE")
            if len(b) == len(B) + 1 and len(w) == len(W) and turn == 2:
                return ("TRUE", "answer=TRUE")
            return ("TIMEOUT", "TIMEOUT")

        with mock.patch.object(corridor_engine, "run_v298", side_effect=fake_v298):
            res = corridor_engine.exact_endgame_cost(B, W, 3, 2)
        self.assertEqual(res, ("UNKNOWN", None, None))

    def test_check_j10_all4_and_check_a16_f10_preserve_unknown(self):
        row = _first_exception()
        B = row["blackMoves"]
        W = row["whiteMoves"]
        H = row["horizon31"]
        check_j10_all4.memo.clear()
        check_a16_f10_cost.memo.clear()
        with mock.patch.object(check_j10_all4, "run_v298", return_value="TIMEOUT"):
            self.assertEqual(check_j10_all4.exact_cost(B, W, H, 30), ("UNKNOWN", None, None))
        with mock.patch.object(check_a16_f10_cost, "run_v298", return_value="TIMEOUT"):
            self.assertEqual(check_a16_f10_cost.exact_cost(B, W, H, 30), ("UNKNOWN", None, None))


class TestPropagation(unittest.TestCase):
    def _make_engine(self, tmpdir):
        corridor_engine.STATE_PATH = os.path.join(tmpdir, "corridor_state.json")
        corridor_engine.STATUS_PATH = os.path.join(tmpdir, "STATUS.md")
        corridor_engine.CAND_PATH = os.path.join(tmpdir, "CANDIDATE.json")
        corridor_engine.STOP_PATH = os.path.join(tmpdir, "STOP")
        return corridor_engine.CorridorEngine()

    def test_sole_solved_child_marks_parent_and_root_solved(self):
        """Finding 3: marking a sole BLACK child SOLVED must propagate up to parent MOVE and grandparent BLACK."""
        with tempfile.TemporaryDirectory() as tmp:
            eng = self._make_engine(tmp)
            root = "alternative08"
            rn = eng.nodes[root]
            rn["status"] = "EXPANDED"
            mid = eng.add_move_node(f"{root}__B_H9", root, 127, rn["B"] + [127], rn["W"], [155])
            cid = eng.nodes[mid]["children"][0]
            eng.nodes[cid]["status"] = "SOLVED"
            eng.nodes[cid]["cost"] = 4
            eng.propagate(cid)
            self.assertEqual(eng.nodes[mid]["status"], "SOLVED")
            self.assertEqual(eng.nodes[mid]["cost"], 4)
            self.assertEqual(eng.nodes[root]["status"], "SOLVED")
            self.assertEqual(eng.nodes[root]["cost"], 4)
            self.assertEqual(eng.nodes[root]["best_move"], "H9")
            self.assertTrue(os.path.exists(corridor_engine.CAND_PATH))

    def test_dead_child_marks_parent_move_and_exhausted_black_dead(self):
        """Finding 3: a DEAD child must mark its parent MOVE DEAD, and an EXPANDED BLACK parent DEAD when all moves die."""
        with tempfile.TemporaryDirectory() as tmp:
            eng = self._make_engine(tmp)
            root = "alternative08"
            rn = eng.nodes[root]
            rn["status"] = "EXPANDED"
            mid = eng.add_move_node(f"{root}__B_H9", root, 127, rn["B"] + [127], rn["W"], [155, 99])
            c0, c1 = eng.nodes[mid]["children"]
            eng.nodes[c0]["status"] = "DEAD"
            eng.propagate(c0)
            self.assertEqual(eng.nodes[mid]["status"], "DEAD")
            self.assertEqual(eng.nodes[c1]["status"], "PRUNED")
            self.assertEqual(eng.nodes[root]["status"], "DEAD")

    def test_direct_root_solved_emits_candidate_alert(self):
        """Finding 3: direct root completion must write CANDIDATE.json."""
        with tempfile.TemporaryDirectory() as tmp:
            eng = self._make_engine(tmp)
            root = "after08"
            eng.nodes[root]["status"] = "SOLVED"
            eng.nodes[root]["cost"] = 0
            eng.nodes[root]["best_move"] = "H10"
            eng.propagate(root)
            self.assertTrue(os.path.exists(corridor_engine.CAND_PATH))
            with open(corridor_engine.CAND_PATH) as f:
                cand = json.load(f)
            self.assertEqual(cand["root"], root)
            self.assertEqual(cand["cost"], 0)
            self.assertEqual(cand["best_move"], "H10")


if __name__ == "__main__":
    unittest.main()
