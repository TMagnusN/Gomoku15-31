#!/usr/bin/env python3
"""Regression tests for PR #1 review findings (rounds 1 and 2)."""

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


def _make_nested_timeout_oracle(
    base_B,
    base_W,
    h12,
    j9,
    h6,
    other_ys,
    j9_opt_b,
    j9_opt_ys,
    j9_fb_b,
    j9_fb_ys,
    h6_opt_b,
    h6_opt_ys,
    h6_fb_b,
    h6_fb_ys,
    timeout_j9_opt=False,
    timeout_h6_opt=False,
):
    """Build a deterministic v298 oracle for a ply23_F11_I12-like H=5 tree.

    Without timeouts:
      - H12 has 25 refuted White replies: J9 (exact cost 3 via j9_opt_b),
        H6 (exact cost 1 via h6_opt_b), and 23 others (exact cost 1 each).
      - Exact parent cost = 3 + 1 + 23 = 27 (< 28 and < 30).
    With timeout_j9_opt=True:
      - j9_opt_b times out at ply-33 gate; fallback j9_fb_b has exact cost 5.
      - Fallback parent sum = 5 + 1 + 23 = 29 (>= 28).
    With timeout_h6_opt=True:
      - h6_opt_b times out at ply-33 gate; fallback h6_fb_b has exact cost 6.
      - Fallback parent sum = 3 + 6 + 23 = 32 (>= 30).
    """
    base_b_set = frozenset(base_B)
    base_w_set = frozenset(base_W)
    refuted_parent_ys = {j9, h6} | set(other_ys)
    j9_opt_y_set = set(j9_opt_ys)
    j9_fb_y_set = set(j9_fb_ys)
    h6_opt_y_set = set(h6_opt_ys)
    h6_fb_y_set = set(h6_fb_ys)

    def oracle(B, W, turn, h):
        bs = frozenset(B)
        ws = frozenset(W)
        db = bs - base_b_set
        dw = ws - base_w_set

        # Root (H=5): ply-31 FALSE, ply-33 TRUE
        if not db and not dw:
            if turn == 1 and h == 5:
                return "FALSE"
            if turn == 1 and h == 7:
                return "TRUE"
            return "FALSE"

        # Depth 1: after Black move x from root
        if len(db) == 1 and not dw:
            x = next(iter(db))
            if x != h12:
                return "FALSE"
            if turn == 1 and h == 3:
                return "TRUE"
            if turn == 2 and h == 6:
                return "TRUE"
            return "FALSE"

        # Depth 1 White reply y after H12 (H=3)
        if db == {h12} and len(dw) == 1:
            y = next(iter(dw))
            if turn == 1 and h == 3:
                return "FALSE" if y in refuted_parent_ys else "TRUE"
            if turn == 1 and h == 5:
                return "TRUE"
            return "FALSE"

        # Depth 2: Black move under W:y (from H=3 -> H=1)
        if len(db) == 2 and h12 in db and len(dw) == 1:
            x2 = next(iter(db - {h12}))
            y1 = next(iter(dw))
            if y1 == j9:
                if x2 == j9_opt_b:
                    if turn == 1 and h == 1:
                        return "TRUE"
                    if turn == 2 and h == 4:
                        return "TIMEOUT" if timeout_j9_opt else "TRUE"
                if x2 == j9_fb_b:
                    if turn == 1 and h == 1:
                        return "TRUE"
                    if turn == 2 and h == 4:
                        return "TRUE"
                return "FALSE"
            if y1 == h6:
                if x2 == h6_opt_b:
                    if turn == 1 and h == 1:
                        return "TRUE"
                    if turn == 2 and h == 4:
                        return "TIMEOUT" if timeout_h6_opt else "TRUE"
                if x2 == h6_fb_b:
                    if turn == 1 and h == 1:
                        return "TRUE"
                    if turn == 2 and h == 4:
                        return "TRUE"
                return "FALSE"
            if y1 in other_ys:
                # Exact cost 1 via a single Black move (first empty square not equal to h12/y1)
                if x2 == j9_opt_b:
                    if turn == 1 and h == 1:
                        return "TRUE"
                    if turn == 2 and h == 4:
                        return "TRUE"
                return "FALSE"
            return "FALSE"

        # Depth 2 White reply y2 (H=1)
        if len(db) == 2 and h12 in db and len(dw) == 2:
            x2 = next(iter(db - {h12}))
            if j9 in dw:
                y2 = next(iter(dw - {j9}))
                if x2 == j9_opt_b:
                    if turn == 1 and h == 1:
                        return "FALSE" if y2 in j9_opt_y_set else "TRUE"
                    if turn == 1 and h == 3:
                        return "TRUE"
                if x2 == j9_fb_b:
                    if turn == 1 and h == 1:
                        return "FALSE" if y2 in j9_fb_y_set else "TRUE"
                    if turn == 1 and h == 3:
                        return "TRUE"
            if h6 in dw:
                y2 = next(iter(dw - {h6}))
                if x2 == h6_opt_b:
                    if turn == 1 and h == 1:
                        return "FALSE" if y2 in h6_opt_y_set else "TRUE"
                    if turn == 1 and h == 3:
                        return "TRUE"
                if x2 == h6_fb_b:
                    if turn == 1 and h == 1:
                        return "FALSE" if y2 in h6_fb_y_set else "TRUE"
                    if turn == 1 and h == 3:
                        return "TRUE"
            other_match = dw & set(other_ys)
            if other_match and x2 == j9_opt_b:
                y1 = next(iter(other_match))
                y2 = next(iter(dw - {y1}))
                # Exactly 1 refuted reply (j9_fb_b) of cost 1
                if turn == 1 and h == 1:
                    return "FALSE" if y2 == j9_fb_b else "TRUE"
                if turn == 1 and h == 3:
                    return "TRUE"
            return "TRUE"

        return "FALSE"

    return oracle


class TestTimeoutHandling(unittest.TestCase):
    def _make_engine(self, tmpdir):
        corridor_engine.STATE_PATH = os.path.join(tmpdir, "corridor_state.json")
        corridor_engine.STATUS_PATH = os.path.join(tmpdir, "STATUS.md")
        corridor_engine.CAND_PATH = os.path.join(tmpdir, "CANDIDATE.json")
        corridor_engine.STOP_PATH = os.path.join(tmpdir, "STOP")
        return corridor_engine.CorridorEngine()

    def test_timeout_on_first_exception_is_unknown_not_dead(self):
        """Review counterexample (Round 1 Finding 2):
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

    def test_nested_timeout_does_not_produce_false_lower_bound(self):
        """Round 2 Finding H1(a): nested timeout on a ply23_F11_I12-like tree.
        When a child falls back to a higher-cost win after a timeout on a cheaper move,
        the parent must NOT subtract that upper bound as minimal and must NOT return
        LOWER_BOUND (at 28 or 30) or mark the node DEAD.
        """
        # 13 Black + 13 White stones => ply 27, H31 = 5
        base_B = [112, 126, 141, 158, 113, 99, 111, 94, 156, 157, 125, 114, 159]
        base_W = [128, 98, 143, 97, 95, 127, 96, 110, 171, 155, 173, 115, 160]
        occ = set(base_B) | set(base_W)
        h12 = 172
        j9 = 129
        h6 = 82
        free = [i for i in range(225) if i not in occ and i not in (h12, j9, h6)]
        j9_opt_b = free[0]
        j9_fb_b = free[1]
        h6_opt_b = free[2]
        h6_fb_b = free[3]
        other_ys = free[4:27]  # 23 replies of exact cost 1 each
        j9_opt_ys = free[27:30]  # 3 replies
        j9_fb_ys = free[30:35]   # 5 replies
        h6_opt_ys = free[35:36]  # 1 reply
        h6_fb_ys = free[36:42]   # 6 replies

        # 1. Baseline without timeouts: exact cost is 27 via H12
        oracle_clean = _make_nested_timeout_oracle(
            base_B, base_W, h12, j9, h6, other_ys,
            j9_opt_b, j9_opt_ys, j9_fb_b, j9_fb_ys,
            h6_opt_b, h6_opt_ys, h6_fb_b, h6_fb_ys,
        )
        with mock.patch.object(corridor_engine, "run_v298", side_effect=lambda b, w, t, h, **kw: (oracle_clean(b, w, t, h), "")):
            self.assertEqual(corridor_engine.exact_endgame_cost(base_B, base_W, 5, 28), ("SOLVED", 27, "H12"))
            self.assertEqual(corridor_engine.exact_endgame_cost(base_B, base_W, 5, 30), ("SOLVED", 27, "H12"))

        # 2. Timeout on J9's optimal move at limit 28: must NOT return LOWER_BOUND
        oracle_j9 = _make_nested_timeout_oracle(
            base_B, base_W, h12, j9, h6, other_ys,
            j9_opt_b, j9_opt_ys, j9_fb_b, j9_fb_ys,
            h6_opt_b, h6_opt_ys, h6_fb_b, h6_fb_ys,
            timeout_j9_opt=True,
        )
        with mock.patch.object(corridor_engine, "run_v298", side_effect=lambda b, w, t, h, **kw: (oracle_j9(b, w, t, h), "")):
            res_ce = corridor_engine.exact_endgame_cost(base_B, base_W, 5, 28)
            self.assertEqual(res_ce, ("UNKNOWN", None, None))
        check_j10_all4.memo.clear()
        with mock.patch.object(check_j10_all4, "run_v298", side_effect=lambda b, w, t, h, **kw: oracle_j9(b, w, t, h)):
            self.assertEqual(check_j10_all4.exact_cost(base_B, base_W, 5, 28), ("UNKNOWN", None, None))
        check_a16_f10_cost.memo.clear()
        with mock.patch.object(check_a16_f10_cost, "run_v298", side_effect=lambda b, w, t, h, **kw: oracle_j9(b, w, t, h)):
            self.assertEqual(check_a16_f10_cost.exact_cost(base_B, base_W, 5, 28), ("UNKNOWN", None, None))

        # 3. Timeout on H6's optimal move at limit 30: must NOT return LOWER_BOUND or mark DEAD in process_node
        oracle_h6 = _make_nested_timeout_oracle(
            base_B, base_W, h12, j9, h6, other_ys,
            j9_opt_b, j9_opt_ys, j9_fb_b, j9_fb_ys,
            h6_opt_b, h6_opt_ys, h6_fb_b, h6_fb_ys,
            timeout_h6_opt=True,
        )
        with mock.patch.object(corridor_engine, "run_v298", side_effect=lambda b, w, t, h, **kw: (oracle_h6(b, w, t, h), "")):
            self.assertEqual(corridor_engine.exact_endgame_cost(base_B, base_W, 5, 30), ("UNKNOWN", None, None))
        check_j10_all4.memo.clear()
        with mock.patch.object(check_j10_all4, "run_v298", side_effect=lambda b, w, t, h, **kw: oracle_h6(b, w, t, h)):
            self.assertEqual(check_j10_all4.exact_cost(base_B, base_W, 5, 30), ("UNKNOWN", None, None))
        check_a16_f10_cost.memo.clear()
        with mock.patch.object(check_a16_f10_cost, "run_v298", side_effect=lambda b, w, t, h, **kw: oracle_h6(b, w, t, h)):
            self.assertEqual(check_a16_f10_cost.exact_cost(base_B, base_W, 5, 30), ("UNKNOWN", None, None))

        with tempfile.TemporaryDirectory() as tmp:
            eng = self._make_engine(tmp)
            nid = eng.add_black_node("ply23_like", base_B, base_W)
            with mock.patch.object(corridor_engine, "run_v295", return_value=("OPEN", "OPEN")),                  mock.patch.object(corridor_engine, "run_v298", side_effect=lambda b, w, t, h, **kw: (oracle_h6(b, w, t, h), "")):
                eng.process_node(eng.nodes[nid])
            self.assertEqual(eng.nodes[nid]["status"], "UNKNOWN")
            self.assertNotEqual(eng.nodes[nid]["status"], "DEAD")

    def test_cached_upper_bound_not_reused_as_lower_bound(self):
        """Round 2 Finding H1(b) / CacheReview.lean:
        Take exceptions.json[0] with White's final J9 replaced by A1 (0).
        Call exact_cost(B, W, 1, 30) with TIMEOUT at H=1 and TRUE at H=3.
        Then exact_cost(B, W, 1, 1) must NOT return LOWER_BOUND from the cached upper bound:
        it must re-query and return SOLVED 0 (when H=1 returns TRUE) or UNKNOWN (when H=1 times out).
        """
        row = _first_exception()
        B = list(row["blackMoves"])
        W = list(row["whiteMoves"])
        W[-1] = 0  # Replace White's final J9 (129) with A1 (0)

        for mod in (check_j10_all4, check_a16_f10_cost):
            # Case A: second call succeeds at H=1 -> must re-query and return SOLVED 0
            mod.memo.clear()
            h1_calls = []

            def fake_v298_recover(b, w, t, h, **kw):
                if h == 1:
                    h1_calls.append(1)
                    return "TIMEOUT" if len(h1_calls) == 1 else "TRUE"
                if h == 3:
                    return "TRUE"
                return "FALSE"

            with mock.patch.object(mod, "run_v298", side_effect=fake_v298_recover):
                r1 = mod.exact_cost(B, W, 1, 30)
                self.assertEqual(r1, ("UPPER_BOUND", (0, 1), "LAST"))
                r2 = mod.exact_cost(B, W, 1, 1)
                self.assertEqual(r2, ("SOLVED", 0, None))
                self.assertEqual(len(h1_calls), 2)

            # Case B: second call still times out at H=1 -> must return UNKNOWN, not LOWER_BOUND
            mod.memo.clear()

            def fake_v298_still_timeout(b, w, t, h, **kw):
                if h == 1:
                    return "TIMEOUT"
                if h == 3:
                    return "TRUE"
                return "FALSE"

            with mock.patch.object(mod, "run_v298", side_effect=fake_v298_still_timeout):
                r1 = mod.exact_cost(B, W, 1, 30)
                self.assertEqual(r1, ("UPPER_BOUND", (0, 1), "LAST"))
                r2 = mod.exact_cost(B, W, 1, 1)
                self.assertEqual(r2, ("UNKNOWN", None, None))


class TestPropagation(unittest.TestCase):
    def _make_engine(self, tmpdir):
        corridor_engine.STATE_PATH = os.path.join(tmpdir, "corridor_state.json")
        corridor_engine.STATUS_PATH = os.path.join(tmpdir, "STATUS.md")
        corridor_engine.CAND_PATH = os.path.join(tmpdir, "CANDIDATE.json")
        corridor_engine.STOP_PATH = os.path.join(tmpdir, "STOP")
        return corridor_engine.CorridorEngine()

    def test_sole_solved_child_marks_parent_and_root_solved(self):
        """Round 1 Finding 3: marking a sole BLACK child SOLVED propagates up to parent MOVE and root."""
        with tempfile.TemporaryDirectory() as tmp:
            eng = self._make_engine(tmp)
            root = "alternative08"
            rn = eng.nodes[root]
            rn["status"] = "EXPANDED"
            mid = eng.add_move_node(f"{root}__B_H9", root, 127, rn["B"] + [127], rn["W"], [155])
            cid = eng.nodes[mid]["children"][0]
            eng.nodes[cid]["status"] = "SOLVED"
            eng.nodes[cid]["cost"] = 4
            eng.nodes[cid]["cost_lb"] = 4
            eng.propagate(cid)
            self.assertEqual(eng.nodes[mid]["status"], "SOLVED")
            self.assertEqual(eng.nodes[mid]["cost"], 4)
            self.assertEqual(eng.nodes[root]["status"], "SOLVED")
            self.assertEqual(eng.nodes[root]["cost"], 4)
            self.assertEqual(eng.nodes[root]["best_move"], "H9")
            self.assertTrue(os.path.exists(corridor_engine.CAND_PATH))

    def test_dead_child_marks_parent_move_and_exhausted_black_dead(self):
        """Round 1 Finding 3: a DEAD child marks its parent MOVE DEAD, and an exhaustively EXPANDED BLACK parent DEAD."""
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
        """Round 1 Finding 3: direct root completion writes CANDIDATE.json."""
        with tempfile.TemporaryDirectory() as tmp:
            eng = self._make_engine(tmp)
            root = "after08"
            eng.nodes[root]["status"] = "SOLVED"
            eng.nodes[root]["cost"] = 0
            eng.nodes[root]["cost_lb"] = 0
            eng.nodes[root]["best_move"] = "H10"
            eng.propagate(root)
            self.assertTrue(os.path.exists(corridor_engine.CAND_PATH))
            with open(corridor_engine.CAND_PATH) as f:
                cand = json.load(f)
            self.assertEqual(cand["root"], root)
            self.assertEqual(cand["cost"], 0)
            self.assertEqual(cand["best_move"], "H10")

    def _build_two_reply_tree(self, eng):
        """Reviewer's synthetic tree (Round 2 Finding H2):
        root -> M_root with two White replies:
          - W1 (exact cost 13)
          - W2 (EXPANDED) with Black choice of M_17 -> C_17 (cost 17) or M_1 -> C_1 (cost 1).
        """
        root = "alternative08"
        rn = eng.nodes[root]
        rn["status"] = "EXPANDED"
        m_root = eng.add_move_node(f"{root}__B_H9", root, 127, rn["B"] + [127], rn["W"], [155, 99])
        w1, w2 = eng.nodes[m_root]["children"]
        eng.nodes[w2]["status"] = "EXPANDED"
        w2n = eng.nodes[w2]
        m17 = eng.add_move_node(f"{w2}__B_A1", w2, 0, w2n["B"] + [0], w2n["W"], [1])
        m1 = eng.add_move_node(f"{w2}__B_B1", w2, 2, w2n["B"] + [2], w2n["W"], [3])
        c17 = eng.nodes[m17]["children"][0]
        c1 = eng.nodes[m1]["children"][0]
        return root, m_root, w1, w2, m17, m1, c17, c1

    def test_propagation_visit_order_17_then_13_then_1_finds_14(self):
        """Round 2 Finding H2 (order A): visiting 17 first must NOT prune the 1 or mark root DEAD."""
        with tempfile.TemporaryDirectory() as tmp:
            eng = self._make_engine(tmp)
            root, m_root, w1, w2, m17, m1, c17, c1 = self._build_two_reply_tree(eng)

            # Visit 17 first
            eng.nodes[c17]["status"] = "SOLVED"
            eng.nodes[c17]["cost"] = 17
            eng.nodes[c17]["cost_lb"] = 17
            eng.propagate(c17)
            self.assertNotEqual(eng.nodes[m1]["status"], "PRUNED")
            self.assertEqual(eng.nodes[c1]["status"], "PENDING")
            self.assertNotEqual(eng.nodes[root]["status"], "DEAD")

            # Visit 13 next: 13 + 17 = 30, but W2 still has open sibling M_1 (cost_lb = 0)
            eng.nodes[w1]["status"] = "SOLVED"
            eng.nodes[w1]["cost"] = 13
            eng.nodes[w1]["cost_lb"] = 13
            eng.propagate(w1)
            self.assertNotEqual(eng.nodes[m_root]["status"], "DEAD")
            self.assertNotEqual(eng.nodes[root]["status"], "DEAD")
            self.assertEqual(eng.nodes[c1]["status"], "PENDING")

            # Visit 1 last: 13 + 1 = 14 < 30 -> candidate costing 14
            eng.nodes[c1]["status"] = "SOLVED"
            eng.nodes[c1]["cost"] = 1
            eng.nodes[c1]["cost_lb"] = 1
            eng.propagate(c1)
            self.assertEqual(eng.nodes[root]["status"], "SOLVED")
            self.assertEqual(eng.nodes[root]["cost"], 14)
            self.assertTrue(os.path.exists(corridor_engine.CAND_PATH))
            with open(corridor_engine.CAND_PATH) as f:
                cand = json.load(f)
            self.assertEqual(cand["cost"], 14)

    def test_propagation_visit_order_1_then_13_finds_14(self):
        """Round 2 Finding H2 (order B): visiting 1 first also reports candidate costing 14."""
        with tempfile.TemporaryDirectory() as tmp:
            eng = self._make_engine(tmp)
            root, m_root, w1, w2, m17, m1, c17, c1 = self._build_two_reply_tree(eng)

            # Visit 1 first
            eng.nodes[c1]["status"] = "SOLVED"
            eng.nodes[c1]["cost"] = 1
            eng.nodes[c1]["cost_lb"] = 1
            eng.propagate(c1)
            self.assertNotEqual(eng.nodes[root]["status"], "DEAD")

            # Visit 13 next
            eng.nodes[w1]["status"] = "SOLVED"
            eng.nodes[w1]["cost"] = 13
            eng.nodes[w1]["cost_lb"] = 13
            eng.propagate(w1)
            self.assertEqual(eng.nodes[root]["status"], "SOLVED")
            self.assertEqual(eng.nodes[root]["cost"], 14)
            self.assertTrue(os.path.exists(corridor_engine.CAND_PATH))
            with open(corridor_engine.CAND_PATH) as f:
                cand = json.load(f)
            self.assertEqual(cand["cost"], 14)


class TestHeuristicExclusions(unittest.TestCase):
    def _make_engine(self, tmpdir):
        corridor_engine.STATE_PATH = os.path.join(tmpdir, "corridor_state.json")
        corridor_engine.STATUS_PATH = os.path.join(tmpdir, "STATUS.md")
        corridor_engine.CAND_PATH = os.path.join(tmpdir, "CANDIDATE.json")
        corridor_engine.STOP_PATH = os.path.join(tmpdir, "STOP")
        return corridor_engine.CorridorEngine()

    def test_after08_does_not_exclude_i8_and_exhausted_shortlist_is_unknown(self):
        """Round 2 Finding M3:
        1. after08 must NOT exclude I8 (113) based on the withdrawn after10=30 assumption.
        2. When many moves time out in PASS-gate, only H10 (142) is retained, and H10 is later
           refuted (DEAD), after08 must be marked UNKNOWN, never DEAD.
        """
        with tempfile.TemporaryDirectory() as tmp:
            eng = self._make_engine(tmp)
            root = "after08"
            rn = eng.nodes[root]
            seen_pass_moves = set()
            h10 = 142
            open_reply = 110  # F8

            def fake_v295(B, W, turn, rem, sec=1, **kw):
                # Step A quick check on root itself
                if len(B) == len(rn["B"]) and len(W) == len(rn["W"]):
                    return ("OPEN", "OPEN")
                # PASS-gate on candidate Black moves (no new White stone)
                if len(B) == len(rn["B"]) + 1 and len(W) == len(rn["W"]):
                    mv = B[-1]
                    seen_pass_moves.add(mv)
                    if mv == h10:
                        return ("PROVED", "STATUS=PROVED")
                    return ("TIMEOUT", "TIMEOUT")
                # White-reply scan for H10: all proved except open_reply
                if len(B) == len(rn["B"]) + 1 and B[-1] == h10 and len(W) == len(rn["W"]) + 1:
                    if W[-1] == open_reply:
                        return ("OPEN", "OPEN")
                    return ("PROVED", "STATUS=PROVED")
                return ("OPEN", "OPEN")

            with mock.patch.object(corridor_engine, "run_v295", side_effect=fake_v295):
                eng.process_node(rn)

            # I8 (113) was NOT excluded from after08 candidates
            self.assertIn(113, seen_pass_moves)
            self.assertEqual(rn["status"], "EXPANDED")
            self.assertTrue(rn["incomplete_expansion"])
            self.assertEqual(len(rn["children"]), 1)

            # Refute the sole retained move H10
            mid = rn["children"][0]
            cid = eng.nodes[mid]["children"][0]
            eng.nodes[cid]["status"] = "DEAD"
            eng.propagate(cid)

            self.assertEqual(eng.nodes[mid]["status"], "DEAD")
            self.assertEqual(rn["status"], "UNKNOWN")
            self.assertNotEqual(rn["status"], "DEAD")


if __name__ == "__main__":
    unittest.main()
