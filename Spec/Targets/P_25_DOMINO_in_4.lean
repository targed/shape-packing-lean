import Spec.Metric

namespace ShapePacking.Targets

abbrev P_25_DOMINO_in_4_Spec : Prop :=
  AchievesMetric Shape.domino Shape.square4 25 ⟨8, 1⟩

end ShapePacking.Targets
