"""Unit tests for scripts/export_lean_cert.py (all 9 frame rules + single-JSON CLI)."""
from __future__ import annotations

import json
import math
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import export_lean_cert as elc  # noqa: E402


class TestExportLeanCert(unittest.TestCase):
    def test_4_in_4_keeps_pi_half_axis_aligned(self) -> None:
        # In verify_exact.py, 5_4_in_4 has ang = pi/2 and container side 3.0.
        raw = [0.0, -2.0, math.pi / 2.0, 1.0, -1.0, math.pi / 2.0]
        metric_rat, s_rat, poses = elc.transform_verify_exact_coords("4", "4", 3.0, raw)
        self.assertEqual(metric_rat, Fraction(3))
        self.assertEqual(s_rat, Fraction(3))
        # First piece rotated by -pi/4 and scaled by 1/sqrt(2): (0, -2) -> (-1, -1)
        cx, cy, ca, sa = poses[0]
        self.assertEqual((cx, cy), (Fraction(-1), Fraction(-1)))
        # Unit square at theta' = pi/2 has ca = 0, sa = 1 (axis-aligned!)
        self.assertEqual((ca, sa), (Fraction(0), Fraction(1)))
        part = elc._transform_part(elc.SHAPE_PARTS_RAT["4"][0], cx, cy, ca, sa)
        self.assertTrue(elc._check_in_container(part, "4", s_rat))

    def test_4_in_domino_scale_and_angle(self) -> None:
        # 51_4_in_DOMINO sample: metric_s = 5.5, (-7.0710678118654755, -3.1819805153394642, pi/4)
        s2 = math.sqrt(2.0)
        raw = [-5.0 * s2, -2.25 * s2, math.pi / 4.0]
        metric_rat, s_rat, poses = elc.transform_verify_exact_coords("4", "DOMINO", 5.5, raw)
        self.assertEqual(metric_rat, Fraction(11, 2))
        self.assertEqual(s_rat, Fraction(11, 2))
        cx, cy, ca, sa = poses[0]
        self.assertEqual((cx, cy), (Fraction(-5), Fraction(-9, 4)))
        self.assertEqual(ca * ca + sa * sa, Fraction(1))
        part = elc._transform_part(elc.SHAPE_PARTS_RAT["4"][0], cx, cy, ca, sa)
        self.assertTrue(elc._check_in_container(part, "DOMINO", s_rat))

    def test_4_in_l_halves_internal_scale(self) -> None:
        # 37_4_in_L sample: metric_s = 8.0 => internal S = 4.0, lo = -10/3.
        # Unit square at (-17/6, -17/6) touches bottom-left corner (-10/3, -10/3).
        s2 = math.sqrt(2.0)
        raw = [(-17.0 / 6.0) * s2, (-17.0 / 6.0) * s2, math.pi / 4.0]
        metric_rat, s_rat, poses = elc.transform_verify_exact_coords("4", "L", 8.0, raw)
        self.assertEqual(metric_rat, Fraction(8))
        self.assertEqual(s_rat, Fraction(4))
        cx, cy, ca, sa = poses[0]
        part = elc._transform_part(elc.SHAPE_PARTS_RAT["4"][0], cx, cy, ca, sa)
        self.assertTrue(elc._check_in_container(part, "L", s_rat))
        self.assertIsNotNone(elc._find_l_cutout_witness(part, s_rat))

    def test_domino_in_4_rotates_without_scaling(self) -> None:
        # 25_DOMINO_in_4 sample: metric_s = 8.0, (0.35355339, -4.59619408, pi/4) -> (-3, -3.5, 0)
        inv_s2 = 1.0 / math.sqrt(2.0)
        cx0, cy0 = -3.0, -3.5
        rx = cx0 * inv_s2 - cy0 * inv_s2
        ry = cx0 * inv_s2 + cy0 * inv_s2
        metric_rat, s_rat, poses = elc.transform_verify_exact_coords("DOMINO", "4", 8.0, [rx, ry, math.pi / 4.0])
        self.assertEqual(metric_rat, Fraction(8))
        self.assertEqual(s_rat, Fraction(8))
        cx, cy, ca, sa = poses[0]
        self.assertEqual((cx, cy, ca, sa), (Fraction(-3), Fraction(-7, 2), Fraction(1), Fraction(0)))
        part = elc._transform_part(elc.SHAPE_PARTS_RAT["DOMINO"][0], cx, cy, ca, sa)
        self.assertTrue(elc._check_in_container(part, "4", s_rat))

    def test_domino_in_l_preserves_axis_aligned_frame(self) -> None:
        raw = [-19.0 / 6.0, -11.0 / 3.0, 0.0]
        metric_rat, s_rat, poses = elc.transform_verify_exact_coords("DOMINO", "L", 5.0, raw)
        self.assertEqual(metric_rat, Fraction(5))
        self.assertEqual(s_rat, Fraction(5))
        cx, cy, ca, sa = poses[0]
        self.assertEqual((cx, cy, ca, sa), (Fraction(-19, 6), Fraction(-11, 3), Fraction(1), Fraction(0)))
        part = elc._transform_part(elc.SHAPE_PARTS_RAT["DOMINO"][0], cx, cy, ca, sa)
        self.assertTrue(elc._check_in_container(part, "L", s_rat))
        self.assertIsNotNone(elc._find_l_cutout_witness(part, s_rat))

    def test_l_in_l_exact_fit(self) -> None:
        # L centered at (0, 0) fits exactly inside L at S = 1.
        metric_rat, s_rat, poses = elc.transform_verify_exact_coords("L", "L", 1.0, [0.0, 0.0, 0.0])
        self.assertEqual((metric_rat, s_rat), (Fraction(1), Fraction(1)))
        cx, cy, ca, sa = poses[0]
        for bp in elc.SHAPE_PARTS_RAT["L"]:
            part = elc._transform_part(bp, cx, cy, ca, sa)
            self.assertTrue(elc._check_in_container(part, "L", s_rat))
            self.assertIsNotNone(elc._find_l_cutout_witness(part, s_rat))

    def test_single_json_cli_writes_target_and_proof(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "out"
            sol_path = Path(td) / "sol.json"
            sol_path.write_text(
                json.dumps({
                    "problem_id": "1_L_in_L",
                    "inner": "L",
                    "container": "L",
                    "n": 1,
                    "metric_s": 1.0,
                    "coordinates": [0.0, 0.0, 0.0],
                }),
                encoding="utf-8",
            )
            proc = subprocess.run(
                [sys.executable, str(ROOT / "scripts" / "export_lean_cert.py"),
                 "--json", str(sol_path), "--out-dir", str(out_dir)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
            self.assertTrue((out_dir / "Spec" / "Targets" / "P_1_L_in_L.lean").is_file())
            self.assertTrue((out_dir / "Proofs" / "Feasibility" / "P_1_L_in_L.lean").is_file())


if __name__ == "__main__":
    unittest.main()
