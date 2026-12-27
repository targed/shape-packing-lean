import Spec.Metric
import Spec.Targets.Opt_1_DOMINO_in_DOMINO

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

private theorem dom_xy_bounds {S : Q} (hSpos : Q.blt Q.zero S = true) {v : Vec2}
    (h0 : Q.ble Q.zero (cross2 { x := Q.neg S, y := Q.neg (S.mul ⟨1, 2⟩) }
                               { x := S, y := Q.neg (S.mul ⟨1, 2⟩) } v) = true)
    (h1 : Q.ble Q.zero (cross2 { x := S, y := Q.neg (S.mul ⟨1, 2⟩) }
                               { x := S, y := S.mul ⟨1, 2⟩ } v) = true)
    (h2 : Q.ble Q.zero (cross2 { x := S, y := S.mul ⟨1, 2⟩ }
                               { x := Q.neg S, y := S.mul ⟨1, 2⟩ } v) = true)
    (h3 : Q.ble Q.zero (cross2 { x := Q.neg S, y := S.mul ⟨1, 2⟩ }
                               { x := Q.neg S, y := Q.neg (S.mul ⟨1, 2⟩) } v) = true) :
    (0 < v.x.den ∧ v.x.num * (S.den : Int) ≤ S.num * (v.x.den : Int) ∧
      -S.num * (v.x.den : Int) ≤ v.x.num * (S.den : Int)) ∧
    (0 < v.y.den ∧ v.y.num * (2 * (S.den : Int)) ≤ S.num * (v.y.den : Int) ∧
      -S.num * (v.y.den : Int) ≤ v.y.num * (2 * (S.den : Int))) := by
  rw [q_blt_iff] at hSpos
  have hSnum : 0 < S.num := by simpa [Q.zero] using hSpos.2.2
  have hSden : 0 < S.den := hSpos.2.1
  rw [q_ble_iff] at h0 h1 h2 h3
  have hvx : 0 < v.x.den := by
    have := h0.2.1; simp [cross2, Q.sub, Q.mul, Q.neg] at this; grind
  have hvy : 0 < v.y.den := by
    have := h0.2.1; simp [cross2, Q.sub, Q.mul, Q.neg] at this; grind
  have hkx : 0 < 4 * S.num * (S.den : Int) * (2 * (S.den : Int)) * (v.y.den : Int) * (2 * (S.den : Int)) * (2 * (S.den : Int)) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hSnum) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hky : 0 < 2 * S.num * (S.den : Int) * (S.den : Int) * (S.den : Int) * (v.x.den : Int) * (2 * (S.den : Int)) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hSnum) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  refine ⟨⟨hvx, ?_, ?_⟩, ⟨hvy, ?_, ?_⟩⟩
  · have hh := h1.2.2; simp [cross2, Q.zero, Q.sub, Q.mul, Q.neg] at hh
    have hfac : 0 ≤ (4 * S.num * (S.den : Int) * (2 * (S.den : Int)) * (v.y.den : Int) * (2 * (S.den : Int)) * (2 * (S.den : Int))) *
        (S.num * (v.x.den : Int) - v.x.num * (S.den : Int)) := by
      have heq :
          (4 * S.num * (S.den : Int) * (2 * (S.den : Int)) * (v.y.den : Int) * (2 * (S.den : Int)) * (2 * (S.den : Int))) *
            (S.num * (v.x.den : Int) - v.x.num * (S.den : Int)) =
          -((S.num * ((S.den : Int) * 2) - -S.num * ((S.den : Int) * 2)) * (v.x.num * (S.den : Int) - S.num * (v.x.den : Int)) *
            (((S.den : Int) * 2) * ((S.den : Int) * 2) * ((v.y.den : Int) * ((S.den : Int) * 2)))) := by grind
      rw [heq]; grind
    have := le_of_mul_nonneg hkx hfac; omega
  · have hh := h3.2.2; simp [cross2, Q.zero, Q.sub, Q.mul, Q.neg] at hh
    have hfac : 0 ≤ (4 * S.num * (S.den : Int) * (2 * (S.den : Int)) * (v.y.den : Int) * (2 * (S.den : Int)) * (2 * (S.den : Int))) *
        (v.x.num * (S.den : Int) + S.num * (v.x.den : Int)) := by
      have heq :
          (4 * S.num * (S.den : Int) * (2 * (S.den : Int)) * (v.y.den : Int) * (2 * (S.den : Int)) * (2 * (S.den : Int))) *
            (v.x.num * (S.den : Int) + S.num * (v.x.den : Int)) =
          -((-S.num * ((S.den : Int) * 2) - S.num * ((S.den : Int) * 2)) * (v.x.num * (S.den : Int) - -S.num * (v.x.den : Int)) *
            (((S.den : Int) * 2) * ((S.den : Int) * 2) * ((v.y.den : Int) * ((S.den : Int) * 2)))) := by grind
      rw [heq]; grind
    have := le_of_mul_nonneg hkx hfac; grind
  · have hh := h2.2.2; simp [cross2, Q.zero, Q.sub, Q.mul, Q.neg] at hh
    have hfac : 0 ≤ (2 * S.num * (S.den : Int) * (S.den : Int) * (S.den : Int) * (v.x.den : Int) * (2 * (S.den : Int))) *
        (S.num * (v.y.den : Int) - v.y.num * (2 * (S.den : Int))) := by
      have heq :
          (2 * S.num * (S.den : Int) * (S.den : Int) * (S.den : Int) * (v.x.den : Int) * (2 * (S.den : Int))) *
            (S.num * (v.y.den : Int) - v.y.num * (2 * (S.den : Int))) =
          (-S.num * (S.den : Int) - S.num * (S.den : Int)) * (v.y.num * ((S.den : Int) * 2) - S.num * (v.y.den : Int)) *
            ((S.den : Int) * (S.den : Int) * ((v.x.den : Int) * ((S.den : Int) * 2))) := by grind
      rw [heq]; grind
    have := le_of_mul_nonneg hky hfac; omega
  · have hh := h0.2.2; simp [cross2, Q.zero, Q.sub, Q.mul, Q.neg] at hh
    have hfac : 0 ≤ (2 * S.num * (S.den : Int) * (S.den : Int) * (S.den : Int) * (v.x.den : Int) * (2 * (S.den : Int))) *
        (v.y.num * (2 * (S.den : Int)) + S.num * (v.y.den : Int)) := by
      have heq :
          (2 * S.num * (S.den : Int) * (S.den : Int) * (S.den : Int) * (v.x.den : Int) * (2 * (S.den : Int))) *
            (v.y.num * (2 * (S.den : Int)) + S.num * (v.y.den : Int)) =
          (S.num * (S.den : Int) - -S.num * (S.den : Int)) * (v.y.num * ((S.den : Int) * 2) - -S.num * (v.y.den : Int)) *
            ((S.den : Int) * (S.den : Int) * ((v.x.den : Int) * ((S.den : Int) * 2))) := by grind
      rw [heq]; grind
    have := le_of_mul_nonneg hky hfac; grind

private theorem pair_span_le_2S {S : Q} {ux vx : Q}
    (hu : 0 < ux.den ∧ ux.num * (S.den : Int) ≤ S.num * (ux.den : Int) ∧
          -S.num * (ux.den : Int) ≤ ux.num * (S.den : Int))
    (hv : 0 < vx.den ∧ vx.num * (S.den : Int) ≤ S.num * (vx.den : Int) ∧
          -S.num * (vx.den : Int) ≤ vx.num * (S.den : Int)) :
    (ux.num * (vx.den : Int) - vx.num * (ux.den : Int)) * (S.den : Int) ≤
    2 * S.num * ((ux.den : Int) * (vx.den : Int)) := by
  have m1 := Int.mul_le_mul_of_nonneg_right hu.2.1 (show (0 : Int) ≤ vx.den by omega)
  have m2 := Int.mul_le_mul_of_nonneg_right hv.2.2 (show (0 : Int) ≤ ux.den by omega)
  grind

private theorem pair_span_le_S {S : Q} {uy vy : Q}
    (hu : 0 < uy.den ∧ uy.num * (2 * (S.den : Int)) ≤ S.num * (uy.den : Int) ∧
          -S.num * (uy.den : Int) ≤ uy.num * (2 * (S.den : Int)))
    (hv : 0 < vy.den ∧ vy.num * (2 * (S.den : Int)) ≤ S.num * (vy.den : Int) ∧
          -S.num * (vy.den : Int) ≤ vy.num * (2 * (S.den : Int))) :
    (uy.num * (vy.den : Int) - vy.num * (uy.den : Int)) * (S.den : Int) ≤
    S.num * ((uy.den : Int) * (vy.den : Int)) := by
  have m1 := Int.mul_le_mul_of_nonneg_right hu.2.1 (show (0 : Int) ≤ vy.den by omega)
  have m2 := Int.mul_le_mul_of_nonneg_right hv.2.2 (show (0 : Int) ≤ uy.den by omega)
  have h2 : 2 * ((uy.num * (vy.den : Int) - vy.num * (uy.den : Int)) * (S.den : Int)) ≤
            2 * (S.num * ((uy.den : Int) * (vy.den : Int))) := by grind
  omega

theorem Opt_1_DOMINO_in_DOMINO_proof : ShapePacking.Targets.Opt_1_DOMINO_in_DOMINO_Spec := by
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
              hc00, hc01, hc02, hc03, hc10, hc11, hc12, hc13,
              hc20, hc21, hc22, hc23, hc30, hc31, hc32, hc33⟩ := hcert
      have hS_eq : Q.beq S s = true := hfeq
      rw [q_beq_iff] at hS_eq
      have hSpos' := hSpos
      rw [q_blt_iff] at hSpos'
      have hSden_pos : 0 < S.den := hSpos'.2.1
      have hSnum_pos : 0 < S.num := by simpa [Q.zero] using hSpos'.2.2
      obtain ⟨hcxd, hcyd, hcad, hsad, hunit⟩ := unit_circle_scaled p hpval
      have hb0 := dom_xy_bounds hSpos hc00 hc01 hc02 hc03
      have hb1 := dom_xy_bounds hSpos hc10 hc11 hc12 hc13
      have hb2 := dom_xy_bounds hSpos hc20 hc21 hc22 hc23
      have hb3 := dom_xy_bounds hSpos hc30 hc31 hc32 hc33
      let A : Int := p.ca.num * (p.sa.den : Int)
      let B : Int := p.sa.num * (p.ca.den : Int)
      let D : Int := (p.ca.den : Int) * (p.sa.den : Int)
      have hD_pos : 0 < D := Int.mul_pos (by omega) (by omega)
      have hKx : 0 < (p.cx.den : Int) * (p.cx.den : Int) * 4 * D :=
        Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) hD_pos
      have hKy : 0 < (p.cy.den : Int) * (p.cy.den : Int) * 4 * D :=
        Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) hD_pos
      have hx_13 : (2 * A + B) * (S.den : Int) ≤ 2 * S.num * D := by
        have h := pair_span_le_2S hb1.1 hb3.1
        have hmul : 0 ≤ ((p.cx.den : Int) * (p.cx.den : Int) * 4 * D) * (2 * S.num * D - (2 * A + B) * (S.den : Int)) := by
          simp [transformPoint, Q.add, Q.sub, Q.mul] at h; grind
        have := le_of_mul_nonneg hKx hmul; omega
      have hx_31 : (-2 * A - B) * (S.den : Int) ≤ 2 * S.num * D := by
        have h := pair_span_le_2S hb3.1 hb1.1
        have hmul : 0 ≤ ((p.cx.den : Int) * (p.cx.den : Int) * 4 * D) * (2 * S.num * D - (-2 * A - B) * (S.den : Int)) := by
          simp [transformPoint, Q.add, Q.sub, Q.mul] at h; grind
        have := le_of_mul_nonneg hKx hmul; omega
      have hx_20 : (2 * A - B) * (S.den : Int) ≤ 2 * S.num * D := by
        have h := pair_span_le_2S hb2.1 hb0.1
        have hmul : 0 ≤ ((p.cx.den : Int) * (p.cx.den : Int) * 4 * D) * (2 * S.num * D - (2 * A - B) * (S.den : Int)) := by
          simp [transformPoint, Q.add, Q.sub, Q.mul] at h; grind
        have := le_of_mul_nonneg hKx hmul; omega
      have hx_02 : (B - 2 * A) * (S.den : Int) ≤ 2 * S.num * D := by
        have h := pair_span_le_2S hb0.1 hb2.1
        have hmul : 0 ≤ ((p.cx.den : Int) * (p.cx.den : Int) * 4 * D) * (2 * S.num * D - (B - 2 * A) * (S.den : Int)) := by
          simp [transformPoint, Q.add, Q.sub, Q.mul] at h; grind
        have := le_of_mul_nonneg hKx hmul; omega
      have hy_20 : (2 * B + A) * (S.den : Int) ≤ S.num * D := by
        have h := pair_span_le_S hb2.2 hb0.2
        have hmul : 0 ≤ ((p.cy.den : Int) * (p.cy.den : Int) * 4 * D) * (S.num * D - (2 * B + A) * (S.den : Int)) := by
          simp [transformPoint, Q.add, Q.sub, Q.mul] at h; grind
        have := le_of_mul_nonneg hKy hmul; omega
      have hy_02 : (-2 * B - A) * (S.den : Int) ≤ S.num * D := by
        have h := pair_span_le_S hb0.2 hb2.2
        have hmul : 0 ≤ ((p.cy.den : Int) * (p.cy.den : Int) * 4 * D) * (S.num * D - (-2 * B - A) * (S.den : Int)) := by
          simp [transformPoint, Q.add, Q.sub, Q.mul] at h; grind
        have := le_of_mul_nonneg hKy hmul; omega
      have hy_13 : (2 * B - A) * (S.den : Int) ≤ S.num * D := by
        have h := pair_span_le_S hb1.2 hb3.2
        have hmul : 0 ≤ ((p.cy.den : Int) * (p.cy.den : Int) * 4 * D) * (S.num * D - (2 * B - A) * (S.den : Int)) := by
          simp [transformPoint, Q.add, Q.sub, Q.mul] at h; grind
        have := le_of_mul_nonneg hKy hmul; omega
      have hy_31 : (A - 2 * B) * (S.den : Int) ≤ S.num * D := by
        have h := pair_span_le_S hb3.2 hb1.2
        have hmul : 0 ≤ ((p.cy.den : Int) * (p.cy.den : Int) * 4 * D) * (S.num * D - (A - 2 * B) * (S.den : Int)) := by
          simp [transformPoint, Q.add, Q.sub, Q.mul] at h; grind
        have := le_of_mul_nonneg hKy hmul; omega
      let absA : Int := A.natAbs
      let absB : Int := B.natAbs
      have hx_abs : (2 * absA + absB) * (S.den : Int) ≤ 2 * S.num * D := by
        by_cases hA : 0 ≤ A <;> by_cases hB : 0 ≤ B
        · have : 2 * absA + absB = 2 * A + B := by omega
          rw [this]; exact hx_13
        · have : 2 * absA + absB = 2 * A - B := by omega
          rw [this]; exact hx_20
        · have : 2 * absA + absB = B - 2 * A := by omega
          rw [this]; exact hx_02
        · have : 2 * absA + absB = -2 * A - B := by omega
          rw [this]; exact hx_31
      have hy_abs : (2 * absB + absA) * (S.den : Int) ≤ S.num * D := by
        by_cases hA : 0 ≤ A <;> by_cases hB : 0 ≤ B
        · have : 2 * absB + absA = 2 * B + A := by omega
          rw [this]; exact hy_20
        · have : 2 * absB + absA = A - 2 * B := by omega
          rw [this]; exact hy_31
        · have : 2 * absB + absA = 2 * B - A := by omega
          rw [this]; exact hy_13
        · have : 2 * absB + absA = -2 * B - A := by omega
          rw [this]; exact hy_02
      have h2SD_nn : 0 ≤ 2 * S.num * D := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      have hSD_nn : 0 ≤ S.num * D := Int.mul_nonneg (by omega) (by omega)
      have hsq_x : ((2 * absA + absB) * (S.den : Int)) * ((2 * absA + absB) * (S.den : Int)) ≤
                   (2 * S.num * D) * (2 * S.num * D) :=
        Int.mul_le_mul hx_abs hx_abs (Int.mul_nonneg (by omega) (by omega)) h2SD_nn
      have hsq_y : ((2 * absB + absA) * (S.den : Int)) * ((2 * absB + absA) * (S.den : Int)) ≤
                   (S.num * D) * (S.num * D) :=
        Int.mul_le_mul hy_abs hy_abs (Int.mul_nonneg (by omega) (by omega)) hSD_nn
      have hAA : absA * absA = A * A := by simp [absA]
      have hBB : absB * absB = B * B := by simp [absB]
      have hAB_nn : 0 ≤ absA * absB := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      have hsum_sq : (5 * D * D) * ((S.den : Int) * (S.den : Int)) ≤ (5 * D * D) * (S.num * S.num) := by
        have hLHS_ge : 5 * (D * D) * ((S.den : Int) * (S.den : Int)) ≤
                  ((2 * absA + absB) * (S.den : Int)) * ((2 * absA + absB) * (S.den : Int)) +
                  ((2 * absB + absA) * (S.den : Int)) * ((2 * absB + absA) * (S.den : Int)) := by
          have h8 : 0 ≤ 8 * (absA * absB) * ((S.den : Int) * (S.den : Int)) :=
            Int.mul_nonneg (Int.mul_nonneg (by omega) hAB_nn) (Int.mul_nonneg (by omega) (by omega))
          have h5 : (2 * absA + absB) * (2 * absA + absB) + (2 * absB + absA) * (2 * absB + absA) =
                    5 * (D * D) + 8 * (absA * absB) := by
            rw [<- hunit, <- hAA, <- hBB]; grind
          have hexp :
              ((2 * absA + absB) * (S.den : Int)) * ((2 * absA + absB) * (S.den : Int)) +
              ((2 * absB + absA) * (S.den : Int)) * ((2 * absB + absA) * (S.den : Int)) =
              5 * (D * D) * ((S.den : Int) * (S.den : Int)) + 8 * (absA * absB) * ((S.den : Int) * (S.den : Int)) := by
            have := congrArg (fun z => z * ((S.den : Int) * (S.den : Int))) h5
            grind
          rw [hexp]; omega
        have hRHS_eq : (2 * S.num * D) * (2 * S.num * D) + (S.num * D) * (S.num * D) =
                       (5 * D * D) * (S.num * S.num) := by grind
        have hL_eq : (5 * D * D) * ((S.den : Int) * (S.den : Int)) =
                     5 * (D * D) * ((S.den : Int) * (S.den : Int)) := by grind
        rw [hL_eq, <- hRHS_eq]
        exact Int.le_trans hLHS_ge (Int.add_le_add hsq_x hsq_y)
      have h5D2 : 0 < 5 * D * D := Int.mul_pos (Int.mul_pos (by omega) hD_pos) hD_pos
      have hS2 : (S.den : Int) * (S.den : Int) ≤ S.num * S.num :=
        Int.le_of_mul_le_mul_left hsum_sq h5D2
      have hS_ge_1 : (S.den : Int) ≤ S.num := int_sq_le_imp_le (by omega) hS2
      rw [q_ble_iff]
      refine ⟨by simp [Q.one], hS_eq.2.1, ?_⟩
      simp [Q.one]
      have h1 := Int.mul_le_mul_of_nonneg_right hS_ge_1 (show (0 : Int) ≤ s.den by omega)
      have h2 := hS_eq.2.2
      have hmul : (S.den : Int) * (s.den : Int) ≤ (S.den : Int) * s.num := by grind
      exact Int.le_of_mul_le_mul_left hmul (by omega)

end ShapePacking.Proofs
