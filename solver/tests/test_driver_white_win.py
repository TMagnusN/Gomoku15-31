#!/usr/bin/env python3
"""Regression tests for immediate-win priority in solver/campaign/driver.py."""

import os
import sys
import tempfile
import unittest

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, os.path.join(REPO_ROOT, "solver", "campaign"))

import driver


class TestDriverImmediateWin(unittest.TestCase):
    def _make_driver(self, tmpdir):
        driver.STATE_PATH = os.path.join(tmpdir, "state.json")
        driver.EVENTS_PATH = os.path.join(tmpdir, "events.jsonl")
        driver.STATUS_PATH = os.path.join(tmpdir, "STATUS.md")
        driver.CANDIDATE_PATH = os.path.join(tmpdir, "CANDIDATE")
        driver.LOGS_DIR = os.path.join(tmpdir, "logs")
        os.makedirs(driver.LOGS_DIR, exist_ok=True)
        return driver.CampaignDriver()

    def test_white_wins_before_black_double_4(self):
        """Review counterexample: H8 A1 I8 B1 J8 C1 O15 D1 K8, White to move.
        Black threatens five at G8 and L8, but White wins immediately at E1.
        Must NOT return TRUE (and must return FALSE via white_win_in_1).
        """
        with tempfile.TemporaryDirectory() as tmp:
            drv = self._make_driver(tmp)
            b = driver.parse_stones("H8,I8,J8,O15,K8")
            w = driver.parse_stones("A1,B1,C1,D1")
            drv.add_node("white_wins_e1", "review counterexample", b=b, w=w, turn=2, priority=1.0)
            drv.solve_node("white_wins_e1")
            node = drv.state["nodes"]["white_wins_e1"]
            self.assertEqual(node["status"], "FALSE")
            self.assertNotEqual(node["status"], "TRUE")
            self.assertEqual(node["last_info"].get("method"), "white_win_in_1")
            self.assertIn("E1", node["last_info"].get("moves", []))

    def test_white_wins_before_forced_block_shortcut(self):
        """When White has an immediate five, White must win rather than forced-blocking Black's single four."""
        with tempfile.TemporaryDirectory() as tmp:
            drv = self._make_driver(tmp)
            # Black has four in a row H8..K8 with G8 blocked by White, so only L8 threatens five.
            # White has A1..D1 and wins immediately at E1.
            b = driver.parse_stones("H8,I8,J8,K8,O15")
            w = driver.parse_stones("A1,B1,C1,D1,G8")
            drv.add_node("white_wins_vs_single4", "white wins vs single 4", b=b, w=w, turn=2, priority=1.0)
            drv.solve_node("white_wins_vs_single4")
            node = drv.state["nodes"]["white_wins_vs_single4"]
            self.assertEqual(node["status"], "FALSE")
            self.assertEqual(node["last_info"].get("method"), "white_win_in_1")
            self.assertEqual(node["children"], [])

    def test_black_double_4_when_white_has_no_immediate_win(self):
        """When White has no immediate five, Black's open four (two winning squares) still returns TRUE."""
        with tempfile.TemporaryDirectory() as tmp:
            drv = self._make_driver(tmp)
            b = driver.parse_stones("H8,I8,J8,K8,O15")
            w = driver.parse_stones("A1,B1,C1,A3")
            drv.add_node("black_double4", "legit double 4", b=b, w=w, turn=2, priority=1.0)
            drv.solve_node("black_double4")
            node = drv.state["nodes"]["black_double4"]
            self.assertEqual(node["status"], "TRUE")
            self.assertEqual(node["last_info"].get("method"), "double_4")

    def test_black_immediate_win_on_black_turn(self):
        """On Black's turn, an immediate Black five returns TRUE without invoking external solvers."""
        with tempfile.TemporaryDirectory() as tmp:
            drv = self._make_driver(tmp)
            b = driver.parse_stones("H8,I8,J8,K8")
            w = driver.parse_stones("A1,B1,C1,D1")
            drv.add_node("black_wins_now", "black wins in 1", b=b, w=w, turn=1, priority=1.0)
            drv.solve_node("black_wins_now")
            node = drv.state["nodes"]["black_wins_now"]
            self.assertEqual(node["status"], "TRUE")
            self.assertEqual(node["proven_ply"], 9)
            self.assertEqual(node["last_info"].get("method"), "black_win_in_1")


if __name__ == "__main__":
    unittest.main()
