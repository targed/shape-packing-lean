import Spec.Metric

namespace ShapePacking.Targets

abbrev P_8_4_in_4_Spec : Prop :=
  AchievesMetric Shape.square4 Shape.square4 8 ⟨3, 1⟩

end ShapePacking.Targets
