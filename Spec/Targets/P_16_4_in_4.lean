import Spec.Metric

namespace ShapePacking.Targets

abbrev P_16_4_in_4_Spec : Prop :=
  AchievesMetric Shape.square4 Shape.square4 16 ⟨4, 1⟩

end ShapePacking.Targets
