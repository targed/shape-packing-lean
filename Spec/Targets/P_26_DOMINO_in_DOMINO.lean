import Spec.Metric

namespace ShapePacking.Targets

abbrev P_26_DOMINO_in_DOMINO_Spec : Prop :=
  AchievesMetric Shape.domino Shape.domino 26 ⟨6, 1⟩

end ShapePacking.Targets
