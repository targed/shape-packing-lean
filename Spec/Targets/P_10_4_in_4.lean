import Spec.Metric

namespace ShapePacking.Targets

abbrev P_10_4_in_4_Spec : Prop :=
  AchievesMetric Shape.square4 Shape.square4 10 ⟨4, 1⟩

end ShapePacking.Targets
