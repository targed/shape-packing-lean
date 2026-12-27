import Spec.Metric

namespace ShapePacking.Targets

abbrev P_1_4_in_4_Spec : Prop :=
  AchievesMetric Shape.square4 Shape.square4 1 ⟨1, 1⟩

end ShapePacking.Targets
