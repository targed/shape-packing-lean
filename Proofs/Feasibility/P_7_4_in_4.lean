import Spec.Metric
import Spec.Targets.P_7_4_in_4

namespace ShapePacking.Proofs

private def P_7_4_in_4_poses : List Pose := [
  { cx := ⟨-1, 1⟩, cy := ⟨-1, 1⟩, ca := ⟨1, 1⟩, sa := ⟨0, 1⟩ },
  { cx := ⟨0, 1⟩, cy := ⟨-1, 1⟩, ca := ⟨1, 1⟩, sa := ⟨0, 1⟩ },
  { cx := ⟨1, 1⟩, cy := ⟨-1, 1⟩, ca := ⟨1, 1⟩, sa := ⟨0, 1⟩ },
  { cx := ⟨-1, 1⟩, cy := ⟨0, 1⟩, ca := ⟨1, 1⟩, sa := ⟨0, 1⟩ },
  { cx := ⟨0, 1⟩, cy := ⟨0, 1⟩, ca := ⟨1, 1⟩, sa := ⟨0, 1⟩ },
  { cx := ⟨1, 1⟩, cy := ⟨0, 1⟩, ca := ⟨1, 1⟩, sa := ⟨0, 1⟩ },
  { cx := ⟨-1, 1⟩, cy := ⟨1, 1⟩, ca := ⟨1, 1⟩, sa := ⟨0, 1⟩ }
]

private def P_7_4_in_4_sep : List (List SepWitness) := [
  [{ nx := ⟨1, 1⟩, ny := ⟨0, 1⟩, b := ⟨-1, 2⟩ }, { nx := ⟨1, 1⟩, ny := ⟨0, 1⟩, b := ⟨-1, 2⟩ }, { nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨-1, 2⟩ }, { nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨-1, 2⟩ }, { nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨-1, 2⟩ }, { nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨-1, 2⟩ }],
  [{ nx := ⟨1, 1⟩, ny := ⟨0, 1⟩, b := ⟨1, 2⟩ }, { nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨-1, 2⟩ }, { nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨-1, 2⟩ }, { nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨-1, 2⟩ }, { nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨-1, 2⟩ }],
  [{ nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨-1, 2⟩ }, { nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨-1, 2⟩ }, { nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨-1, 2⟩ }, { nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨-1, 2⟩ }],
  [{ nx := ⟨1, 1⟩, ny := ⟨0, 1⟩, b := ⟨-1, 2⟩ }, { nx := ⟨1, 1⟩, ny := ⟨0, 1⟩, b := ⟨-1, 2⟩ }, { nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨1, 2⟩ }],
  [{ nx := ⟨1, 1⟩, ny := ⟨0, 1⟩, b := ⟨1, 2⟩ }, { nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨1, 2⟩ }],
  [{ nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨1, 2⟩ }],
  []
]

private def P_7_4_in_4_cut : List SepWitness := []

theorem P_7_4_in_4_proof : ShapePacking.Targets.P_7_4_in_4_Spec :=
  ⟨⟨3, 1⟩, P_7_4_in_4_poses, P_7_4_in_4_sep, P_7_4_in_4_cut, by decide⟩

end ShapePacking.Proofs
