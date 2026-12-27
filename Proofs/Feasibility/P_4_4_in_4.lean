import Spec.Metric
import Spec.Targets.P_4_4_in_4

namespace ShapePacking.Proofs

private def P_4_4_in_4_poses : List Pose := [
  { cx := ⟨-1, 2⟩, cy := ⟨-1, 2⟩, ca := ⟨1, 1⟩, sa := ⟨0, 1⟩ },
  { cx := ⟨1, 2⟩, cy := ⟨-1, 2⟩, ca := ⟨1, 1⟩, sa := ⟨0, 1⟩ },
  { cx := ⟨-1, 2⟩, cy := ⟨1, 2⟩, ca := ⟨1, 1⟩, sa := ⟨0, 1⟩ },
  { cx := ⟨1, 2⟩, cy := ⟨1, 2⟩, ca := ⟨1, 1⟩, sa := ⟨0, 1⟩ }
]

private def P_4_4_in_4_sep : List (List SepWitness) := [
  [{ nx := ⟨1, 1⟩, ny := ⟨0, 1⟩, b := ⟨0, 1⟩ }, { nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨0, 1⟩ }, { nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨0, 1⟩ }],
  [{ nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨0, 1⟩ }, { nx := ⟨0, 1⟩, ny := ⟨1, 1⟩, b := ⟨0, 1⟩ }],
  [{ nx := ⟨1, 1⟩, ny := ⟨0, 1⟩, b := ⟨0, 1⟩ }],
  []
]

private def P_4_4_in_4_cut : List SepWitness := []

theorem P_4_4_in_4_proof : ShapePacking.Targets.P_4_4_in_4_Spec :=
  ⟨⟨2, 1⟩, P_4_4_in_4_poses, P_4_4_in_4_sep, P_4_4_in_4_cut, by decide⟩

end ShapePacking.Proofs
