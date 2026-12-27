"""Unit tests for scripts/export_verified_manifest.py."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import export_verified_manifest as evm  # noqa: E402


class TestExportVerifiedManifest(unittest.TestCase):
    def test_manifest_counts_and_schema(self) -> None:
        m = evm.build_manifest(ROOT)
        self.assertEqual(m["schema"], "shape-packing-lean/verified-proofs/v1")
        self.assertEqual(m["counts"]["tier1_feasible"], 26)
        self.assertEqual(m["counts"]["tier2_optimal"], 4)
        self.assertEqual(m["counts"]["total"], 30)
        for p in m["proofs"]:
            self.assertEqual(p["axioms"], "unverified")
            self.assertTrue((ROOT / p["proof_path"]).is_file())
            self.assertTrue((ROOT / p["target_path"]).is_file())

    def test_manifest_rejects_uncategorized_proof(self) -> None:
        import tempfile
        with tempfile.TemporaryDirectory() as td:
            tp = Path(td)
            (tp / "lean-toolchain").write_text("leanprover/lean4:v4.37.1\n", encoding="utf-8")
            (tp / "Spec" / "Targets").mkdir(parents=True)
            (tp / "Spec" / "Targets" / "Bad.lean").write_text("abbrev Bad_Spec := True\n", encoding="utf-8")
            (tp / "Proofs" / "Misc").mkdir(parents=True)
            (tp / "Proofs" / "Misc" / "Bad.lean").write_text("theorem Bad_proof := trivial\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                evm.build_manifest(tp)


if __name__ == "__main__":
    unittest.main()
