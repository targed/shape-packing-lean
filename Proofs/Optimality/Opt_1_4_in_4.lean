import Spec.Metric
import Spec.Targets.Opt_1_4_in_4

namespace ShapePacking.Proofs

private theorem q_ble_iff {a b : Q} :
    Q.ble a b = true ↔ (0 < a.den ∧ 0 < b.den ∧ a.num * (b.den : Int) ≤ b.num * (a.den : Int)) := by
  simp [Q.ble, Q.isValid, Bool.and_eq_true, and_assoc]

private theorem q_blt_iff {a b : Q} :
    Q.blt a b = true ↔ (0 < a.den ∧ 0 < b.den ∧ a.num * (b.den : Int) < b.num * (a.den : Int)) := by
  simp [Q.blt, Q.isValid, Bool.and_eq_true, and_assoc]

private theorem q_beq_iff {a b : Q} :
    Q.beq a b = true ↔ (0 < a.den ∧ 0 < b.den ∧ a.num * (b.den : Int) = b.num * (a.den : Int)) := by
  simp [Q.beq, Q.isValid, Bool.and_eq_true, and_assoc]

private theorem int_sq_le_imp_le {x y : Int} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hlt : y < x := by omega
    have hxpos : 0 < x := by omega
    have h1 : y * y ≤ y * x := Int.mul_le_mul_of_nonneg_left (by omega) hy
    have h2 : y * x < x * x := Int.mul_lt_mul_of_pos_right hlt hxpos
    omega

private theorem le_of_mul_nonneg {k x : Int} (hk : 0 < k) (h : 0 ≤ k * x) : 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · have : k * x < 0 := Int.mul_neg_of_pos_of_neg hk (by omega)
    omega

private theorem int_eq_add_mul {a b c d : Int} (ha : a = b) (hc : c = d) : a + c = b + d := by
  rw [ha, hc]

private theorem unit_circle_scaled (p : Pose) (hp : Pose.valid p = true) :
    0 < p.cx.den ∧ 0 < p.cy.den ∧ 0 < p.ca.den ∧ 0 < p.sa.den ∧
    (p.ca.num * (p.sa.den : Int)) * (p.ca.num * (p.sa.den : Int)) +
    (p.sa.num * (p.ca.den : Int)) * (p.sa.num * (p.ca.den : Int)) =
    ((p.ca.den : Int) * (p.sa.den : Int)) * ((p.ca.den : Int) * (p.sa.den : Int)) := by
  simp [Pose.valid, Q.isValid, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨hcx, hcy⟩, hca⟩, hsa⟩, hbeq⟩ := hp
  rw [q_beq_iff] at hbeq
  refine ⟨hcx, hcy, hca, hsa, ?_⟩
  have hbn := hbeq.2.2
  simp [Q.add, Q.mul, Q.one] at hbn
  grind

private theorem sq_x_upper_lower {S : Q} (hSpos : Q.blt Q.zero S = true) {v : Vec2}
    (h1 : Q.ble Q.zero (cross2 { x := S.mul ⟨1, 2⟩, y := Q.neg (S.mul ⟨1, 2⟩) }
                               { x := S.mul ⟨1, 2⟩, y := S.mul ⟨1, 2⟩ } v) = true)
    (h3 : Q.ble Q.zero (cross2 { x := Q.neg (S.mul ⟨1, 2⟩), y := S.mul ⟨1, 2⟩ }
                               { x := Q.neg (S.mul ⟨1, 2⟩), y := Q.neg (S.mul ⟨1, 2⟩) } v) = true) :
    0 < v.x.den ∧
    v.x.num * (2 * (S.den : Int)) ≤ S.num * (v.x.den : Int) ∧
    -S.num * (v.x.den : Int) ≤ v.x.num * (2 * (S.den : Int)) := by
  rw [q_blt_iff] at hSpos
  have hSnum : 0 < S.num := by simpa [Q.zero] using hSpos.2.2
  have hSden : 0 < S.den := hSpos.2.1
  rw [q_ble_iff] at h1 h3
  have hvx : 0 < v.x.den := by
    have := h1.2.1
    simp [cross2, Q.sub, Q.mul, Q.neg] at this
    grind
  have hvy : 0 < v.y.den := by
    have := h1.2.1
    simp [cross2, Q.sub, Q.mul, Q.neg] at this
    grind
  refine ⟨hvx, ?_, ?_⟩
  · have hh := h1.2.2
    simp [cross2, Q.zero, Q.sub, Q.mul, Q.neg] at hh
    have hfac : 0 ≤ (4 * S.num * (S.den : Int) * (2 * (S.den : Int)) * (2 * (S.den : Int)) * (2 * (S.den : Int)) * (v.y.den : Int)) *
        (S.num * (v.x.den : Int) - v.x.num * (2 * (S.den : Int))) := by
      have heq :
          (4 * S.num * (S.den : Int) * (2 * (S.den : Int)) * (2 * (S.den : Int)) * (2 * (S.den : Int)) * (v.y.den : Int)) *
            (S.num * (v.x.den : Int) - v.x.num * (2 * (S.den : Int))) =
          -(S.num * ((S.den : Int) * 2) - -S.num * ((S.den : Int) * 2)) * (v.x.num * ((S.den : Int) * 2) - S.num * (v.x.den : Int)) *
            ((S.den : Int) * 2 * ((S.den : Int) * 2) * ((v.y.den : Int) * ((S.den : Int) * 2))) := by
        grind
      rw [heq]; grind
    have hk : 0 < 4 * S.num * (S.den : Int) * (2 * (S.den : Int)) * (2 * (S.den : Int)) * (2 * (S.den : Int)) * (v.y.den : Int) := by
      exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hSnum) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    have := le_of_mul_nonneg hk hfac
    omega
  · have hh := h3.2.2
    simp [cross2, Q.zero, Q.sub, Q.mul, Q.neg] at hh
    have hfac : 0 ≤ (4 * S.num * (S.den : Int) * (2 * (S.den : Int)) * (2 * (S.den : Int)) * (2 * (S.den : Int)) * (v.y.den : Int)) *
        (v.x.num * (2 * (S.den : Int)) + S.num * (v.x.den : Int)) := by
      have heq :
          (4 * S.num * (S.den : Int) * (2 * (S.den : Int)) * (2 * (S.den : Int)) * (2 * (S.den : Int)) * (v.y.den : Int)) *
            (v.x.num * (2 * (S.den : Int)) + S.num * (v.x.den : Int)) =
          -(-S.num * ((S.den : Int) * 2) - S.num * ((S.den : Int) * 2)) * (v.x.num * ((S.den : Int) * 2) - -S.num * (v.x.den : Int)) *
            ((S.den : Int) * 2 * ((S.den : Int) * 2) * ((v.y.den : Int) * ((S.den : Int) * 2))) := by
        grind
      rw [heq]; grind
    have hk : 0 < 4 * S.num * (S.den : Int) * (2 * (S.den : Int)) * (2 * (S.den : Int)) * (2 * (S.den : Int)) * (v.y.den : Int) := by
      exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hSnum) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    have := le_of_mul_nonneg hk hfac
    grind

private theorem pair_x_span_le_S {S : Q} {u v : Vec2}
    (hu : 0 < u.x.den ∧ u.x.num * (2 * (S.den : Int)) ≤ S.num * (u.x.den : Int) ∧
          -S.num * (u.x.den : Int) ≤ u.x.num * (2 * (S.den : Int)))
    (hv : 0 < v.x.den ∧ v.x.num * (2 * (S.den : Int)) ≤ S.num * (v.x.den : Int) ∧
          -S.num * (v.x.den : Int) ≤ v.x.num * (2 * (S.den : Int))) :
    (u.x.num * (v.x.den : Int) - v.x.num * (u.x.den : Int)) * (S.den : Int) ≤
    S.num * ((u.x.den : Int) * (v.x.den : Int)) := by
  have m1 := Int.mul_le_mul_of_nonneg_right hu.2.1 (show (0 : Int) ≤ v.x.den by omega)
  have m2 := Int.mul_le_mul_of_nonneg_right hv.2.2 (show (0 : Int) ≤ u.x.den by omega)
  have h2 : 2 * ((u.x.num * (v.x.den : Int) - v.x.num * (u.x.den : Int)) * (S.den : Int)) ≤
            2 * (S.num * ((u.x.den : Int) * (v.x.den : Int))) := by
    grind
  omega

theorem Opt_1_4_in_4_proof : ShapePacking.Targets.Opt_1_4_in_4_Spec := by
  intro s hach
  rcases hach with ⟨S, poses, sep, cut, hcert⟩
  have hlen : poses.length = 1 := by
    simp [verifyCertificate, Bool.and_eq_true] at hcert
    exact hcert.1.1.1.1.2
  cases poses with
  | nil => simp at hlen
  | cons p rest =>
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [verifyCertificate, friedmanMetric, allPiecesContained, containerVerts,
            convexParts, transformPart, ccwEdges, ccwEdges.go, partInConvexContainer,
            Bool.and_eq_true, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
            Bool.and_true, and_assoc] at hcert
      obtain ⟨_, _, _, hSpos, _, hfeq, hpval, _, _, _, _,
              _, hc01, _, hc03, _, hc11, _, hc13, _, hc21, _, hc23, _, hc31, _, hc33⟩ := hcert
      have hS_eq : Q.beq S s = true := hfeq
      rw [q_beq_iff] at hS_eq
      have hSpos' := hSpos
      rw [q_blt_iff] at hSpos'
      have hSden_pos : 0 < S.den := hSpos'.2.1
      have hSnum_pos : 0 < S.num := by simpa [Q.zero] using hSpos'.2.2
      obtain ⟨hcxd, hcyd, hcad, hsad, hunit⟩ := unit_circle_scaled p hpval
      have hb0 := sq_x_upper_lower hSpos hc01 hc03
      have hb1 := sq_x_upper_lower hSpos hc11 hc13
      have hb2 := sq_x_upper_lower hSpos hc21 hc23
      have hb3 := sq_x_upper_lower hSpos hc31 hc33
      let A : Int := p.ca.num * (p.sa.den : Int)
      let B : Int := p.sa.num * (p.ca.den : Int)
      let D : Int := (p.ca.den : Int) * (p.sa.den : Int)
      have hD_pos : 0 < D := Int.mul_pos (by omega) (by omega)
      have h13 : (A + B) * (S.den : Int) ≤ S.num * D := by
        have h := pair_x_span_le_S hb1 hb3
        have hK : 0 < (p.cx.den : Int) * (p.cx.den : Int) * 4 * D := by
          exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) hD_pos
        have hmul : 0 ≤ ((p.cx.den : Int) * (p.cx.den : Int) * 4 * D) *
            (S.num * D - (A + B) * (S.den : Int)) := by
          simp [transformPoint, Q.add, Q.sub, Q.mul] at h
          grind
        have := le_of_mul_nonneg hK hmul
        omega
      have h31 : (-A - B) * (S.den : Int) ≤ S.num * D := by
        have h := pair_x_span_le_S hb3 hb1
        have hK : 0 < (p.cx.den : Int) * (p.cx.den : Int) * 4 * D := by
          exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) hD_pos
        have hmul : 0 ≤ ((p.cx.den : Int) * (p.cx.den : Int) * 4 * D) *
            (S.num * D - (-A - B) * (S.den : Int)) := by
          simp [transformPoint, Q.add, Q.sub, Q.mul] at h
          grind
        have := le_of_mul_nonneg hK hmul
        omega
      have h20 : (A - B) * (S.den : Int) ≤ S.num * D := by
        have h := pair_x_span_le_S hb2 hb0
        have hK : 0 < (p.cx.den : Int) * (p.cx.den : Int) * 4 * D := by
          exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) hD_pos
        have hmul : 0 ≤ ((p.cx.den : Int) * (p.cx.den : Int) * 4 * D) *
            (S.num * D - (A - B) * (S.den : Int)) := by
          simp [transformPoint, Q.add, Q.sub, Q.mul] at h
          grind
        have := le_of_mul_nonneg hK hmul
        omega
      have h02 : (B - A) * (S.den : Int) ≤ S.num * D := by
        have h := pair_x_span_le_S hb0 hb2
        have hK : 0 < (p.cx.den : Int) * (p.cx.den : Int) * 4 * D := by
          exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) hD_pos
        have hmul : 0 ≤ ((p.cx.den : Int) * (p.cx.den : Int) * 4 * D) *
            (S.num * D - (B - A) * (S.den : Int)) := by
          simp [transformPoint, Q.add, Q.sub, Q.mul] at h
          grind
        have := le_of_mul_nonneg hK hmul
        omega
      let absA : Int := A.natAbs
      let absB : Int := B.natAbs
      have habs_le : (absA + absB) * (S.den : Int) ≤ S.num * D := by
        by_cases hA : 0 ≤ A <;> by_cases hB : 0 ≤ B
        · have : absA + absB = A + B := by omega
          rw [this]; exact h13
        · have : absA + absB = A - B := by omega
          rw [this]; exact h20
        · have : absA + absB = B - A := by omega
          rw [this]; exact h02
        · have : absA + absB = -A - B := by omega
          rw [this]; exact h31
      have hsq : D * D ≤ (absA + absB) * (absA + absB) := by
        have hAA : absA * absA = A * A := by simp [absA]
        have hBB : absB * absB = B * B := by simp [absB]
        have hnn : 0 ≤ absA * absB := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        grind
      have hD_le_sum : D ≤ absA + absB := int_sq_le_imp_le (by omega) hsq
      have hSD_le : D * (S.den : Int) ≤ S.num * D :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_right hD_le_sum (by omega)) habs_le
      have hS_ge_1 : (S.den : Int) ≤ S.num := by
        rw [Int.mul_comm D (S.den : Int)] at hSD_le
        exact Int.le_of_mul_le_mul_right hSD_le hD_pos
      rw [q_ble_iff]
      refine ⟨by simp [Q.one], hS_eq.2.1, ?_⟩
      simp [Q.one]
      have h1 := Int.mul_le_mul_of_nonneg_right hS_ge_1 (show (0 : Int) ≤ s.den by omega)
      have h2 := hS_eq.2.2
      have hmul : (S.den : Int) * (s.den : Int) ≤ (S.den : Int) * s.num := by
        grind
      exact Int.le_of_mul_le_mul_left hmul (by omega)

end ShapePacking.Proofs
