import Spec.Metric

namespace ShapePacking.Targets

abbrev P_6_4_in_4_Spec : Prop :=
  AchievesMetric Shape.square4 Shape.square4 6 ⟨3, 1⟩

end ShapePacking.Targets
