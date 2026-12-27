import Spec.Metric
import Spec.Targets.P_1_4_in_4

namespace ShapePacking.Proofs

private def P_1_4_in_4_poses : List Pose := [
  { cx := ⟨0, 1⟩, cy := ⟨0, 1⟩, ca := ⟨1, 1⟩, sa := ⟨0, 1⟩ }
]

private def P_1_4_in_4_sep : List (List SepWitness) := [
  []
]

private def P_1_4_in_4_cut : List SepWitness := []

theorem P_1_4_in_4_proof : ShapePacking.Targets.P_1_4_in_4_Spec :=
  ⟨⟨1, 1⟩, P_1_4_in_4_poses, P_1_4_in_4_sep, P_1_4_in_4_cut, by decide⟩

end ShapePacking.Proofs
