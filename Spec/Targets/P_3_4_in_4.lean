import Spec.Metric

namespace ShapePacking.Targets

abbrev P_3_4_in_4_Spec : Prop :=
  AchievesMetric Shape.square4 Shape.square4 3 ⟨2, 1⟩

end ShapePacking.Targets
