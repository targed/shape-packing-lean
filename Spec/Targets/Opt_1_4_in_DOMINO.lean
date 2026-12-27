import Spec.Metric

namespace ShapePacking.Targets

abbrev Opt_1_4_in_DOMINO_Spec : Prop :=
  ∀ s : Q, AchievesMetric Shape.square4 Shape.domino 1 s → Q.ble Q.one s = true

end ShapePacking.Targets
