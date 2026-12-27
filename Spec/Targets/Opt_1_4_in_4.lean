import Spec.Metric

namespace ShapePacking.Targets

abbrev Opt_1_4_in_4_Spec : Prop :=
  ∀ s : Q, AchievesMetric Shape.square4 Shape.square4 1 s → Q.ble Q.one s = true

end ShapePacking.Targets
