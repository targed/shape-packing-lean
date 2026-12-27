import Spec.Metric

namespace ShapePacking.Targets

abbrev P_51_4_in_DOMINO_Spec : Prop :=
  AchievesMetric Shape.square4 Shape.domino 51 ⟨11, 2⟩

end ShapePacking.Targets
