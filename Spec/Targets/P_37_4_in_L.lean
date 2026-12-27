import Spec.Metric

namespace ShapePacking.Targets

abbrev P_37_4_in_L_Spec : Prop :=
  AchievesMetric Shape.square4 Shape.lTromino 37 ⟨8, 1⟩

end ShapePacking.Targets
