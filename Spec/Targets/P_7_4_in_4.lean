import Spec.Metric

namespace ShapePacking.Targets

abbrev P_7_4_in_4_Spec : Prop :=
  AchievesMetric Shape.square4 Shape.square4 7 ⟨3, 1⟩

end ShapePacking.Targets
