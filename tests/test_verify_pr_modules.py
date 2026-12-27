"""Unit tests for PR proof module validation in scripts/verify_lean_submission.py."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import verify_lean_submission as vls  # noqa: E402


class TestVerifyPrModules(unittest.TestCase):
    def test_valid_proof_paths_convert_cleanly(self) -> None:
        self.assertEqual(
            vls.proof_rel_to_module("Proofs/Feasibility/P_21_4_in_4.lean"),
            "Proofs.Feasibility.P_21_4_in_4",
        )
        self.assertEqual(
            vls.proof_rel_to_module("Proofs/Optimality/Opt_1_4_in_4.lean"),
            "Proofs.Optimality.Opt_1_4_in_4",
        )

    def test_unsafe_paths_rejected(self) -> None:
        for bad in (
            "Spec/Basic.lean",
            "Proofs/../Spec/Basic.lean",
            "Proofs/Feasibility/bad-name.lean",
            "Proofs/Feasibility/a;rm.lean",
            "Proofs/Feasibility/a.b.lean",
        ):
            with self.assertRaises(ValueError, msg=bad):
                vls.proof_rel_to_module(bad)


if __name__ == "__main__":
    unittest.main()
