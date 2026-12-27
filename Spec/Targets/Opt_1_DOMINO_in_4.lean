import Spec.Metric

namespace ShapePacking.Targets

abbrev Opt_1_DOMINO_in_4_Spec : Prop :=
  ∀ s : Q, AchievesMetric Shape.domino Shape.square4 1 s → Q.ble ⟨2, 1⟩ s = true

end ShapePacking.Targets
