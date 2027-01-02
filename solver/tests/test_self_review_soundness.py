#!/usr/bin/env python3
"""Self-review soundness and property-based regression tests for driver.py,
corridor_engine.py, check_j10_all4.py, check_a16_f10_cost.py, and check_new_cands.py.
"""

import math
import os
import random
import sys
import tempfile
import time
import unittest
from unittest import mock

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "solver", "campaign"))
sys.path.insert(0, os.path.join(ROOT, "solver", "repair"))

import driver
import corridor_engine as ce
import check_j10_all4
import check_a16_f10_cost
import check_new_cands


def make_isolated_driver(tmp_dir):
    drv = driver.CampaignDriver()
    return drv


class TestDriverSelfReview(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self._orig = {
            "STATE_PATH": driver.STATE_PATH,
            "EVENTS_PATH": driver.EVENTS_PATH,
            "STATUS_PATH": driver.STATUS_PATH,
            "CANDIDATE_PATH": driver.CANDIDATE_PATH,
            "LOGS_DIR": driver.LOGS_DIR,
            "ADD_QUEUE_PATH": driver.ADD_QUEUE_PATH,
            "STOP_EPOCH": driver.STOP_EPOCH,
        }
        driver.STATE_PATH = os.path.join(self.tmp.name, "state.json")
        driver.EVENTS_PATH = os.path.join(self.tmp.name, "events.jsonl")
        driver.STATUS_PATH = os.path.join(self.tmp.name, "STATUS.md")
        driver.CANDIDATE_PATH = os.path.join(self.tmp.name, "CANDIDATE")
        driver.LOGS_DIR = os.path.join(self.tmp.name, "logs")
        driver.ADD_QUEUE_PATH = os.path.join(self.tmp.name, "add_queue.jsonl")
        driver.STOP_EPOCH = time.time() + 3600
        os.makedirs(driver.LOGS_DIR, exist_ok=True)
        self.addCleanup(self._restore)

    def _restore(self):
        for k, v in self._orig.items():
            setattr(driver, k, v)

    def _board_31_stones(self, b_extra, w_extra):
        """Construct a valid 31-stone position (16 B, 15 W) with no 5-in-a-row."""
        # Use non-collinear scattered filler stones on rows 10..14 (indices 150..224)
        used = set(b_extra) | set(w_extra)
        b = list(b_extra)
        w = list(w_extra)
        # Checkerboard-like stride (skip every 3rd col) to avoid any accidental 4/5-in-a-row
        fillers = []
        for r in range(10, 15):
            for c in range(0, 15, 2):
                if (r + c // 2) % 2 == 0:
                    idx = r * 15 + c
                    if idx not in used:
                        fillers.append(idx)
        for r in range(10, 15):
            for c in range(1, 15, 2):
                if (r + c // 2) % 2 == 1:
                    idx = r * 15 + c
                    if idx not in used:
                        fillers.append(idx)
        it = iter(fillers)
        while len(b) < 16:
            b.append(next(it))
        while len(w) < 15:
            w.append(next(it))
        self.assertEqual(len(b) + len(w), 31)
        self.assertFalse(driver.has_five(set(b)))
        self.assertFalse(driver.has_five(set(w)))
        return b, w

    # Gomoku/Exceptions.lean, ByHistory base case:
    #   | 1, allow, b, w => Force 1 .black b w ∨ (allow [] ∧ Force 3 .black b w)
    # After Black's 31st ply the 15-move White history is complete, so every
    # White reply at ply 32 belongs to that same single history.
    def test_double_4_at_ply32_counts_one_exception(self):
        """At stones=31 (turn=2, proven_ply=33), double_4 counts exactly 1 exception."""
        # Black open four at H8,I8,J8,K8 (winning squares G8 and L8); White has no immediate five.
        b_core = [driver.coord_to_idx(c) for c in ("H8", "I8", "J8", "K8")]
        w_core = [driver.coord_to_idx(c) for c in ("A1", "C1", "E1")]
        b, w = self._board_31_stones(b_core, w_core)
        self.assertEqual(len(driver.winning_moves_in_one(set(w), set(b))), 0)
        self.assertGreaterEqual(len(driver.winning_moves_in_one(set(b), set(w))), 2)

        drv = driver.CampaignDriver()
        drv.add_node("d4_31", "double_4 at 31 stones", b, w, turn=2, priority=1)
        drv.solve_node("d4_31")
        node = drv.state["nodes"]["d4_31"]
        self.assertEqual(node["status"], "TRUE")
        self.assertEqual(node["proven_ply"], 33)
        self.assertEqual(node["last_info"]["method"], "double_4")
        # ByHistory base case: the already fixed history counts once.
        self.assertEqual(node["exc_count"], 1)

    def test_forced_white_reply_at_ply32_counts_one_exception(self):
        """At stones=31 (turn=2), forced_white_reply propagates exactly 1 exception."""
        # Black closed four at A1,B1,C1,D1 (only winning square is E1).
        b_core = [driver.coord_to_idx(c) for c in ("A1", "B1", "C1", "D1")]
        w_core = [driver.coord_to_idx(c) for c in ("A3", "C3", "E3")]
        b, w = self._board_31_stones(b_core, w_core)
        self.assertEqual(driver.winning_moves_in_one(set(b), set(w)), [driver.coord_to_idx("E1")])
        self.assertEqual(len(driver.winning_moves_in_one(set(w), set(b))), 0)

        drv = driver.CampaignDriver()
        drv.add_node("fwr_31", "forced_white_reply at 31 stones", b, w, turn=2, priority=1)
        drv.solve_node("fwr_31")
        node = drv.state["nodes"]["fwr_31"]
        self.assertEqual(node["status"], "SPLIT")
        self.assertEqual(node["last_info"]["forced_white_reply"], "E1")
        self.assertNotIn("unblocked_exc", node["last_info"])
        self.assertNotIn("unblocked_ply", node["last_info"])
        cid = node["children"][0]
        # Suppose even the forced reply wins at ply 33 (1 exception)
        drv.state["nodes"][cid]["status"] = "TRUE"
        drv.state["nodes"][cid]["proven_ply"] = 33
        drv.state["nodes"][cid]["exc_count"] = 1
        drv.propagate_up(cid)
        self.assertEqual(node["status"], "TRUE")
        self.assertEqual(node["proven_ply"], 33)
        # ByHistory base case: non-blocking ply-32 replies lose immediately at
        # ply 33 and belong to the same completed White history.
        self.assertEqual(node["exc_count"], 1)

    def test_white_turn_shortcuts_at_ply30_with_ply31_wins(self):
        """At stones=29, non-blocking or unavoidable wins at ply 31 cost 0 exceptions."""
        cases = [
            ("double29", ("H8", "I8", "J8", "K8"), ("A1", "C1", "E1")),
            ("forced29_0", ("A1", "B1", "C1", "D1"), ("A3", "C3", "E3")),
            ("forced29_1", ("A1", "B1", "C1", "D1"), ("A3", "C3", "E3")),
        ]
        for label, b_names, w_names in cases:
            with self.subTest(label=label):
                b, w = self._board_31_stones(
                    [driver.coord_to_idx(c) for c in b_names],
                    [driver.coord_to_idx(c) for c in w_names],
                )
                b, w = b[:-1], w[:-1]
                self.assertEqual(len(b) + len(w), 29)
                drv = driver.CampaignDriver()
                drv.add_node(label, label, b, w, turn=2, priority=1)
                drv.solve_node(label)
                node = drv.state["nodes"][label]
                late = label == "forced29_1"
                if label == "double29":
                    self.assertEqual(node["last_info"]["method"], "double_4")
                else:
                    self.assertEqual(node["status"], "SPLIT")
                    self.assertNotIn("unblocked_exc", node["last_info"])
                    cid = node["children"][0]
                    child = drv.state["nodes"][cid]
                    child["status"] = "TRUE"
                    # White's ply-30 move completes the 15-move history.
                    child["exc_count"] = 1 if late else 0
                    child["proven_ply"] = 33 if late else 31
                    drv.propagate_up(cid)
                self.assertEqual(node["status"], "TRUE")
                self.assertEqual(node["exc_count"], 1 if late else 0)
                self.assertEqual(node["proven_ply"], 33 if late else 31)

    def test_min_exc_none_near2_is_not_false(self):
        """min_exc_v2 returning None (ab=false) is near2-only and must fall through to v298_t1, not FALSE."""
        b = [driver.coord_to_idx(c) for c in ("A1", "C1", "E1", "G1", "I1", "K1", "M1", "O1", "B3", "D3")]
        w = [driver.coord_to_idx(c) for c in ("A5", "C5", "E5", "G5", "I5", "K5", "M5", "O5", "B7", "D7")]
        drv = driver.CampaignDriver()
        drv.add_node("n20", "20 stones", b, w, turn=1, priority=1)

        calls = []

        def fake_run_cmd(node_id, cmd, timeout_sec, log_path):
            calls.append(os.path.basename(cmd[0]))
            if "min_exc" in cmd[0]:
                return (0, "=> None (nodes=1234, ab=false)", False)
            # v298_t1 returns UNKNOWN/timeout -> should SPLIT, not FALSE
            return (0, "answer=UNKNOWN", True)

        with mock.patch.object(drv, "_run_cmd", side_effect=fake_run_cmd):
            drv.solve_node("n20")

        node = drv.state["nodes"]["n20"]
        self.assertEqual(len(calls), 2)
        self.assertEqual(node["status"], "SPLIT")

    def test_v295_disproved_is_not_false(self):
        """v295 DISPROVED/BOUNDED_FAIL uses restricted OR moves and must not mark node FALSE."""
        b = [driver.coord_to_idx(c) for c in ("H8", "I9", "J10")]
        w = [driver.coord_to_idx(c) for c in ("A1", "C1", "E1")]
        drv = driver.CampaignDriver()
        drv.add_node("n6", "6 stones", b, w, turn=1, priority=1)

        def fake_run_cmd(node_id, cmd, timeout_sec, log_path):
            return (0, "STATUS=BOUNDED_FAIL pn=1000000000 dn=0 rem_ply=27 total_ply=-1", False)

        with mock.patch.object(drv, "_run_cmd", side_effect=fake_run_cmd):
            drv.solve_node("n6")

        node = drv.state["nodes"]["n6"]
        self.assertEqual(node["status"], "SPLIT")

    def test_white_split_expands_all_empties_and_black_near2_is_unknown(self):
        """White split expands all empty squares; Black near2-only split becomes UNKNOWN (not FALSE) if all children FALSE."""
        b = [driver.coord_to_idx("H8")]
        w = [driver.coord_to_idx("I9")]
        drv = driver.CampaignDriver()
        drv.add_node("w_node", "white turn", b, w, turn=2, priority=1, requires_all_white_replies=True)
        drv._split_node("w_node")
        wn = drv.state["nodes"]["w_node"]
        self.assertEqual(len(wn["children"]), 225 - 2)
        self.assertTrue(wn["last_info"]["all_white_expanded"])

        drv.add_node("b_node", "black turn", b, w, turn=1, priority=1)
        drv._split_node("b_node")
        bn = drv.state["nodes"]["b_node"]
        self.assertTrue(bn["last_info"]["incomplete_expansion"])
        self.assertLess(len(bn["children"]), 225 - 2)
        for cid in bn["children"]:
            drv.state["nodes"][cid]["status"] = "FALSE"
        drv.propagate_up(bn["children"][-1])
        self.assertEqual(bn["status"], "UNKNOWN")

    def test_both_have_five_white_takes_precedence_in_driver_and_bounds(self):
        """Per Gomoku/Rules.lean:48-50 & Exceptions.lean:23 (¬ Five w ∧ (Five b ∨ ...)), White five wins."""
        b5 = [driver.coord_to_idx(c) for c in ("H8", "I8", "J8", "K8", "L8")]
        w5 = [driver.coord_to_idx(c) for c in ("A1", "B1", "C1", "D1", "E1")]

        drv = driver.CampaignDriver()
        drv.add_node("both5", "both have five", b5, w5, turn=1, priority=1)
        drv.solve_node("both5")
        self.assertEqual(drv.state["nodes"]["both5"]["status"], "FALSE")
        self.assertEqual(drv.state["nodes"]["both5"]["last_info"]["method"], "white_5")

        for fn, memo_kw in (
            (ce.exact_endgame_bounds, {"memo": {}}),
            (check_j10_all4.exact_bounds, {}),
            (check_a16_f10_cost.exact_bounds, {}),
        ):
            check_j10_all4.memo.clear()
            check_a16_f10_cost.memo.clear()
            lb, ub, mv = fn(b5, w5, 3, 30, **memo_kw)
            self.assertGreaterEqual(lb, 30)
            self.assertIsNone(ub)
            self.assertIsNone(mv)

    def test_black_win_in_1_at_ply33_counts_one_exception(self):
        """At stones=32 (turn=1, ply 33), black_win_in_1 counts exactly 1 exception."""
        b_core = [driver.coord_to_idx(c) for c in ("A1", "B1", "C1", "D1")]
        w_core = [driver.coord_to_idx(c) for c in ("A3", "C3", "E3", "G3")]
        b, w = self._board_31_stones(b_core, w_core)
        # Add one extra White stone (16 B, 16 W = 32 stones, Black to move at ply 33).
        used = set(b) | set(w) | {driver.coord_to_idx("E1")}
        extra_w = next(i for i in range(60, 120) if i not in used)
        w32 = w + [extra_w]
        self.assertEqual(len(b) + len(w32), 32)
        self.assertFalse(driver.has_five(set(w32)))

        drv = driver.CampaignDriver()
        drv.add_node("bwin32", "win in 1 at 32 stones", b, w32, turn=1, priority=1)
        drv.solve_node("bwin32")
        node = drv.state["nodes"]["bwin32"]
        self.assertEqual(node["status"], "TRUE")
        self.assertEqual(node["last_info"]["method"], "black_win_in_1")
        self.assertEqual(node["proven_ply"], 33)
        self.assertEqual(node["exc_count"], 1)

    def test_exact_bounds_finds_black_win_in_1_without_calling_v298_on_five(self):
        """When Black has an immediate win-in-1, exact_endgame_bounds returns (0, 0, move) even if v298 would timeout or fail on B+[x]."""
        b_c4 = [0, 1, 2, 3]          # A1..D1 -> wins at E1 (4)
        w_o4 = [112, 113, 114, 115]  # H8..K8 -> White threatens G8/L8

        # Simulate root v298 timeout; the H>=3 expansion must detect has_five(B+[x]) directly
        # instead of passing a 5-in-a-row board to v298(turn=2), which returns answer=FALSE.
        with mock.patch.object(ce, "run_v298", side_effect=[("TIMEOUT", "root_to")]):
            lb, ub, mv = ce.exact_endgame_bounds(b_c4, w_o4, 3, 30, memo={})
        self.assertEqual((lb, ub, mv), (0, 0, "E1"))

        check_j10_all4.memo.clear()
        with mock.patch.object(check_j10_all4, "run_v298", side_effect=["TIMEOUT"]):
            self.assertEqual(check_j10_all4.exact_bounds(b_c4, w_o4, 3, 30), (0, 0, "E1"))

        check_a16_f10_cost.memo.clear()
        with mock.patch.object(check_a16_f10_cost, "run_v298", side_effect=["TIMEOUT"]):
            self.assertEqual(check_a16_f10_cost.exact_bounds(b_c4, w_o4, 3, 30), (0, 0, "E1"))

    def test_process_node_checks_terminal_five_before_solvers(self):
        """CorridorEngine.process_node must mark White five DEAD and Black five SOLVED(0) before calling v295/v298."""
        orig_state = ce.STATE_PATH
        orig_status = ce.STATUS_PATH
        orig_cand = ce.CAND_PATH
        ce.STATE_PATH = os.path.join(self.tmp.name, "ce_state.json")
        ce.STATUS_PATH = os.path.join(self.tmp.name, "ce_status.md")
        ce.CAND_PATH = os.path.join(self.tmp.name, "ce_cand.json")
        try:
            eng = ce.CorridorEngine()
            b7 = [112, 113, 114, 115, 150, 152, 154]
            w7_five = [0, 1, 2, 3, 4, 180, 182]
            eng.add_black_node("w5_node", b7, w7_five)
            with mock.patch.object(ce, "run_v295", side_effect=AssertionError("v295 should not run")),                  mock.patch.object(ce, "run_v298", side_effect=AssertionError("v298 should not run")):
                eng.process_node(eng.nodes["w5_node"])
            self.assertEqual(eng.nodes["w5_node"]["status"], "DEAD")
            self.assertEqual(eng.nodes["w5_node"]["cost_lb"], ce.EXC_LIMIT)

            b7_five = [112, 113, 114, 115, 116, 150, 152]
            w7_no5 = [0, 1, 2, 3, 180, 182, 184]
            eng.add_black_node("b5_node", b7_five, w7_no5)
            with mock.patch.object(ce, "run_v295", side_effect=AssertionError("v295 should not run")),                  mock.patch.object(ce, "run_v298", side_effect=AssertionError("v298 should not run")):
                eng.process_node(eng.nodes["b5_node"])
            self.assertEqual(eng.nodes["b5_node"]["status"], "SOLVED")
            self.assertEqual(eng.nodes["b5_node"]["cost"], 0)
            self.assertEqual(eng.nodes["b5_node"]["cost_lb"], 0)
        finally:
            ce.STATE_PATH = orig_state
            ce.STATUS_PATH = orig_status
            ce.CAND_PATH = orig_cand

    def test_prune_other_children_prunes_pending_under_solved_sibling(self):
        """prune_other_children must also prune PENDING descendants under an already-SOLVED sibling MOVE."""
        orig_state = ce.STATE_PATH
        orig_cand = ce.CAND_PATH
        ce.STATE_PATH = os.path.join(self.tmp.name, "ce_prune_other.json")
        ce.CAND_PATH = os.path.join(self.tmp.name, "ce_prune_other_cand.json")
        try:
            eng = ce.CorridorEngine()
            eng.nodes = {}
            eng.roots = ["r"]
            eng.add_black_node("r", [112], [128])
            eng.add_move_node("r__B_G8", "r", 111, [112, 111], [128], [113])
            eng.add_move_node("r__B_H9", "r", 127, [112, 127], [128], [114])
            # Under sibling r__B_H9, child is SOLVED with an unpruned PENDING grandchild
            child_h9 = "r__B_H9__W_J8"
            eng.nodes["r__B_H9"]["status"] = "SOLVED"
            eng.nodes["r__B_H9"]["cost"] = 5
            eng.nodes[child_h9]["status"] = "SOLVED"
            eng.nodes[child_h9]["cost"] = 5
            eng.add_move_node(f"{child_h9}__B_K9", child_h9, 130, [112, 127, 130], [128, 114], [131])
            grandchild = f"{child_h9}__B_K9__W_L9"
            self.assertEqual(eng.nodes[grandchild]["status"], "PENDING")

            # Now r__B_G8 wins with cost 0 at root
            eng.nodes["r__B_G8__W_I8"]["status"] = "SOLVED"
            eng.nodes["r__B_G8__W_I8"]["cost"] = 0
            eng.nodes["r__B_G8__W_I8"]["cost_lb"] = 0
            eng.propagate("r__B_G8__W_I8")
            self.assertEqual(eng.nodes[grandchild]["status"], "PRUNED")
        finally:
            ce.STATE_PATH = orig_state
            ce.CAND_PATH = orig_cand

    def test_handle_root_true_skips_candidate_when_exc_is_none(self):
        """_handle_root_true must not write CANDIDATE when exc_count is None."""
        drv = driver.CampaignDriver()
        drv.add_node("r1", "root", [112], [128], turn=1, priority=1)
        rn = drv.state["nodes"]["r1"]
        rn["status"] = "TRUE"
        rn["proven_ply"] = 33
        rn["exc_count"] = None
        drv._handle_root_true("r1")
        self.assertFalse(os.path.exists(driver.CANDIDATE_PATH))


class TestCorridorAndBoundsSelfReview(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self._orig_cand = ce.CAND_PATH
        ce.CAND_PATH = os.path.join(self.tmp.name, "CANDIDATE.json")
        self.addCleanup(self._restore)

    def _restore(self):
        ce.CAND_PATH = self._orig_cand

    def _make_engine(self):
        eng = object.__new__(ce.CorridorEngine)
        eng.nodes = {}
        eng.roots = ["R"]
        eng.stats = {"expanded": 0, "proved0": 0, "solved_lt30": 0, "dead": 0}
        eng.last_status_ts = 0
        return eng

    def test_no_fabricated_cost_lb_from_cost_or_legacy_state(self):
        """propagate and _node_lb must never fabricate cost_lb from cost (upper bound)."""
        eng = self._make_engine()
        eng.add_black_node("R", [112], [128])
        eng.nodes["R"]["status"] = "EXPANDED"
        eng.add_move_node("M", "R", 113, [112, 113], [128], [129, 130])
        c0, c1 = eng.nodes["M"]["children"]
        eng.nodes[c0].update({"status": "SOLVED", "cost": 17, "cost_lb": 0, "note": "partial bound [0, 17]"})
        eng.nodes[c1].update({"status": "SOLVED", "cost": 13, "cost_lb": 13, "note": "exact 13"})
        eng.propagate(c0)
        eng.propagate(c1)
        self.assertEqual(eng.nodes[c0]["cost_lb"], 0)
        self.assertNotEqual(eng.nodes["M"]["status"], "DEAD")
        self.assertEqual(eng.nodes["M"]["status"], "UNKNOWN")

        # Legacy node without cost_lb key must default _node_lb to 0
        del eng.nodes[c0]["cost_lb"]
        self.assertEqual(eng._node_lb(eng.nodes[c0]), 0)

    def test_prune_subtree_prunes_pending_under_solved_and_propagate_stops_at_pruned(self):
        """prune_subtree must recurse through SOLVED nodes to prune PENDING descendants; propagate stops at PRUNED."""
        eng = self._make_engine()
        eng.add_black_node("R", [112], [128])
        eng.nodes["R"]["status"] = "EXPANDED"
        eng.add_move_node("M", "R", 114, [112, 114], [128], [130, 131])
        b1, b2 = eng.nodes["M"]["children"]
        eng.nodes[b1]["status"] = "EXPANDED"
        eng.add_move_node("M1a", b1, 115, [112, 114, 115], [128, 130], [132])
        eng.add_move_node("M1b", b1, 116, [112, 114, 116], [128, 130], [133])
        c_m1a = eng.nodes["M1a"]["children"][0]
        c_m1b = eng.nodes["M1b"]["children"][0]
        eng.nodes[c_m1a].update({"status": "SOLVED", "cost": 17, "cost_lb": 17})
        eng.propagate(c_m1a)
        eng.nodes[b2].update({"status": "DEAD", "cost_lb": 30})
        eng.propagate(b2)
        self.assertEqual(eng.nodes["M"]["status"], "DEAD")
        self.assertEqual(eng.nodes[c_m1b]["status"], "PRUNED")

        # Also verify propagate does not un-prune a PRUNED ancestor
        eng.nodes["M1b"]["status"] = "PRUNED"
        eng.nodes[c_m1b].update({"status": "SOLVED", "cost": 1, "cost_lb": 1})
        eng.propagate(c_m1b)
        self.assertEqual(eng.nodes["M1b"]["status"], "PRUNED")

    def test_check_new_cands_preserves_unknown_on_timeout(self):
        """check_new_cands.check_candidate must return UNKNOWN (never LOWER_BOUND) on timeouts."""
        B = [112, 126, 141]
        W = [128, 98, 143]
        with mock.patch.object(ce, "run_v298", return_value=("TIMEOUT", "TIMEOUT")):
            status, lb, ub, details = check_new_cands.check_candidate(B, W, 3, ["D7"], 3)
        self.assertEqual(status, "UNKNOWN")
        self.assertEqual(lb, 0)
        self.assertIsNone(ub)

    def test_exact_bounds_rejects_board_where_white_already_has_five(self):
        """All exact_bounds implementations must reject boards where White already has 5-in-a-row."""
        B = [driver.coord_to_idx(c) for c in ("H8", "I8", "J8", "K8")]
        W = [driver.coord_to_idx(c) for c in ("A1", "B1", "C1", "D1", "E1")]
        with mock.patch.object(ce, "run_v298", return_value=("TRUE", "mock")), \
             mock.patch.object(check_j10_all4, "run_v298", return_value="TRUE"), \
             mock.patch.object(check_a16_f10_cost, "run_v298", return_value="TRUE"):
            check_j10_all4.memo.clear()
            check_a16_f10_cost.memo.clear()
            lb1, ub1, _ = ce.exact_endgame_bounds(B, W, 5, 30, memo={})
            lb2, ub2, _ = check_j10_all4.exact_bounds(B, W, 5, 30)
            lb3, ub3, _ = check_a16_f10_cost.exact_bounds(B, W, 5, 30)
        self.assertGreaterEqual(lb1, 30)
        self.assertIsNone(ub1)
        self.assertGreaterEqual(lb2, 30)
        self.assertIsNone(ub2)
        self.assertGreaterEqual(lb3, 30)
        self.assertIsNone(ub3)

    def test_exact_endgame_bounds_property_against_brute_force_dp(self):
        """Property test: exact_endgame_bounds matches brute-force DP with random timeouts & shared memo."""
        BASE_B = list(range(4, 114))
        BASE_W = list(range(114, 225))
        ALL_CELLS = [0, 1, 2, 3]

        for trial in range(60):
            rng = random.Random(2027 + trial)
            H0 = 5 if trial % 2 == 0 else 3
            leaf_p31 = {}
            leaf_p33 = {}
            pass_p31 = {}

            def get_p31(B_ex, W_ex, H):
                key = (frozenset(B_ex), frozenset(W_ex), H)
                if H == 1:
                    if key not in leaf_p31:
                        leaf_p31[key] = rng.random() < 0.3
                    return leaf_p31[key]
                emp = [i for i in ALL_CELLS if i not in B_ex and i not in W_ex]
                return any(
                    all(get_p31(B_ex | {x}, W_ex | {y}, H - 2) for y in emp if y != x)
                    for x in emp
                )

            def get_p33_t2(B_ex, W_ex, H_plus_1):
                H_parent = H_plus_1 - 1
                emp = [i for i in ALL_CELLS if i not in B_ex and i not in W_ex]
                return all(get_p33_t1(B_ex, W_ex | {y}, H_parent - 2) for y in emp)

            def get_p33_t1(B_ex, W_ex, H):
                if get_p31(B_ex, W_ex, H):
                    return True
                key = (frozenset(B_ex), frozenset(W_ex), H)
                if H == 1:
                    if key not in leaf_p33:
                        leaf_p33[key] = rng.random() < 0.7
                    return leaf_p33[key]
                emp = [i for i in ALL_CELLS if i not in B_ex and i not in W_ex]
                return any(get_p33_t2(B_ex | {x}, W_ex, H + 1) for x in emp)

            def get_pass(B_ex, W_ex, H_minus_2):
                key = (frozenset(B_ex), frozenset(W_ex), H_minus_2)
                if key not in pass_p31:
                    emp = [i for i in ALL_CELLS if i not in B_ex and i not in W_ex]
                    any_y = any(get_p31(B_ex, W_ex | {y}, H_minus_2) for y in emp)
                    pass_p31[key] = True if any_y else (rng.random() < 0.25)
                return pass_p31[key]

            def true_cost(B_ex, W_ex, H):
                if get_p31(B_ex, W_ex, H):
                    return 0
                if H == 1:
                    return 1 if get_p33_t1(B_ex, W_ex, 1) else math.inf
                emp = [i for i in ALL_CELLS if i not in B_ex and i not in W_ex]
                best = math.inf
                for x in emp:
                    if not get_p33_t2(B_ex | {x}, W_ex, H + 1):
                        continue
                    tot = sum(true_cost(B_ex | {x}, W_ex | {y}, H - 2) for y in emp if y != x)
                    if tot < best:
                        best = tot
                return best

            tc0 = true_cost(frozenset(), frozenset(), H0)
            timeout_prob = 0.0 if trial < 20 else rng.uniform(0.05, 0.45)

            def mock_v298(B, W, turn, h, sec=15, tt_bits=19, maxnodes=25_000_000):
                B_ex = frozenset(i for i in B if i < 4)
                W_ex = frozenset(i for i in W if i < 4)
                if rng.random() < timeout_prob:
                    return (rng.choice(["TIMEOUT", "UNK"]), "mock_to")
                if turn == 2:
                    return ("TRUE" if get_p33_t2(B_ex, W_ex, h) else "FALSE", "mock")
                if len(B_ex) == len(W_ex) + 1:
                    return ("TRUE" if get_pass(B_ex, W_ex, h) else "FALSE", "mock")
                cur_H = H0 - (len(B_ex) + len(W_ex))
                if cur_H == 1 and h == 3:
                    return ("TRUE" if get_p33_t1(B_ex, W_ex, 1) else "FALSE", "mock")
                return ("TRUE" if get_p31(B_ex, W_ex, h) else "FALSE", "mock")

            # Patch has_five to False on the synthetic 221-stone filler board
            with mock.patch.object(ce, "run_v298", side_effect=mock_v298), \
                 mock.patch.object(ce, "has_five", return_value=False):
                memo = {}
                for lim in [rng.randint(1, 6) for _ in range(3)]:
                    lb, ub, _ = ce.exact_endgame_bounds(BASE_B, BASE_W, H0, lim, memo=memo)
                    self.assertLessEqual(lb, tc0, f"trial={trial} lim={lim} lb={lb} > tc0={tc0}")
                    if ub is not None:
                        self.assertGreaterEqual(ub, tc0, f"trial={trial} lim={lim} ub={ub} < tc0={tc0}")
                        self.assertLessEqual(lb, ub)
                    if timeout_prob == 0.0:
                        if tc0 >= lim:
                            self.assertGreaterEqual(lb, lim)
                        else:
                            self.assertEqual((lb, ub), (tc0, tc0))


if __name__ == "__main__":
    unittest.main()
