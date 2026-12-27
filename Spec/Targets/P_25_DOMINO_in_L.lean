import Spec.Metric

namespace ShapePacking.Targets

abbrev P_25_DOMINO_in_L_Spec : Prop :=
  AchievesMetric Shape.domino Shape.lTromino 25 ⟨5, 1⟩

end ShapePacking.Targets
