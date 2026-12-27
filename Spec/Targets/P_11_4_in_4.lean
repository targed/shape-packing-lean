import Spec.Metric

namespace ShapePacking.Targets

abbrev P_11_4_in_4_Spec : Prop :=
  AchievesMetric Shape.square4 Shape.square4 11 ⟨4, 1⟩

end ShapePacking.Targets
