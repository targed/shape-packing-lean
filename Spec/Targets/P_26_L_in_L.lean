import Spec.Metric

namespace ShapePacking.Targets

abbrev P_26_L_in_L_Spec : Prop :=
  AchievesMetric Shape.lTromino Shape.lTromino 26 ⟨8, 1⟩

end ShapePacking.Targets
