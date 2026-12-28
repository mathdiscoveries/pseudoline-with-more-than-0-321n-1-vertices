/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Graph
public import PseudolineNOver3LowerBou.Tangent
public import PseudolineNOver3LowerBou.PolyArea
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The radii of the vertices

A vertex `y` of a polyhedron with edges tangent to the unit sphere sees a cap of angular radius
`arccos (1 / ‖y‖)`. For a centrally symmetric polyhedron the radii along half a curve add up to
at least `π / 2`, and the areas belonging to the vertices add up to at most `4 π`.
-/

public section

open Set MeasureTheory Real InnerProductGeometry

namespace PseudolineNOver3LowerBou

/-- The angular radius of the cap of the unit sphere seen from the point `y`. -/
@[expose] noncomputable def capRadius (y : E3) : ℝ := arccos ‖y‖⁻¹

theorem capRadius_neg (y : E3) : capRadius (-y) = capRadius y := by
  rw [capRadius, capRadius, norm_neg]

theorem capRadius_pos {y : E3} (h : 1 < ‖y‖) : 0 < capRadius y :=
  arccos_pos.2 (inv_lt_one_of_one_lt₀ h)

theorem capRadius_lt {y : E3} (h : 1 < ‖y‖) : capRadius y < π / 2 :=
  arccos_lt_pi_div_two.2 (inv_pos.2 (by linarith))

theorem cos_capRadius {y : E3} (h : 1 < ‖y‖) : cos (capRadius y) = ‖y‖⁻¹ :=
  cos_arccos (by linarith [inv_pos.2 (show 0 < ‖y‖ by linarith)]) (inv_lt_one_of_one_lt₀ h).le

theorem angle_eq_capRadius {y t : E3} (ht : ‖t‖ = 1) (h : inner ℝ t y = 1) :
    angle y t = capRadius y := by
  rw [angle, real_inner_comm, h, ht, mul_one, one_div, capRadius]

theorem angle_le_of_tangent {x y t : E3} (h : TangentAt x y t) :
    angle x y ≤ capRadius x + capRadius y := by
  have h1 := angle_le_angle_add_angle x t y
  rwa [angle_eq_capRadius h.1 h.2.1, angle_comm t y, angle_eq_capRadius h.1 h.2.2.1] at h1

/-- An open half-space of points `x` with `⟪x, y'⟫ < ⟪x, y⟫`, for a neighbour `y'` of `y`. The proof
takes for `e` the unit vector perpendicular to `y` in the direction of the component of the tangent
point `t` perpendicular to `y`. -/
theorem exists_direction {y y' t : E3} (hy : 1 < ‖y‖) (h : TangentAt y y' t) :
    ∃ e : E3, ‖e‖ = 1 ∧ inner ℝ e (‖y‖⁻¹ • y) = 0 ∧ ∀ x : E3,
      cos (capRadius y) * inner ℝ e x < sin (capRadius y) * inner ℝ (‖y‖⁻¹ • y) x →
        inner ℝ x y' < inner ℝ x y := by
  obtain ⟨ht, hty, -, a, b, ha, hb, hab, htab⟩ := h
  have hpos : 0 < ‖y‖ := by linarith
  have hc := cos_capRadius hy
  have hs : 0 < sin (capRadius y) :=
    sin_pos_of_pos_of_lt_pi (capRadius_pos hy) (by linarith [capRadius_lt hy, pi_pos])
  have hcs := sin_sq_add_cos_sq (capRadius y)
  have hcp : 0 < cos (capRadius y) := by rw [hc]; positivity
  rw [← hc]
  generalize cos (capRadius y) = c at *
  generalize sin (capRadius y) = s at *
  have hyy : inner ℝ y y = (c ^ 2)⁻¹ := by
    rw [real_inner_self_eq_norm_sq, hc, inv_pow, inv_inv]
  have htt : inner ℝ t t = 1 := by rw [real_inner_self_eq_norm_sq, ht, one_pow]
  have hyt : inner ℝ y t = 1 := by rw [real_inner_comm, hty]
  refine ⟨s⁻¹ • (t - c • c • y), ?_, ?_, fun x hx => ?_⟩
  · have h1 : ‖s⁻¹ • (t - c • c • y)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
        hyy, htt, hyt, hty]
      field_simp
      linear_combination (-1 : ℝ) * hcs
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, hyy, hty]
    field_simp
    ring
  · have h1 : inner ℝ x t = a * inner ℝ x y + b * inner ℝ x y' := by
      rw [htab, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [real_inner_smul_left, inner_sub_left] at hx
    rw [real_inner_comm x t, real_inner_comm x y] at hx
    have h2 : c * (inner ℝ x t - c * (c * inner ℝ x y)) < s ^ 2 * (c * inner ℝ x y) := by
      have := mul_lt_mul_of_pos_left hx hs
      calc _ = s * (c * (s⁻¹ * (inner ℝ x t - c * (c * inner ℝ x y)))) := by field_simp
        _ < _ := this
        _ = _ := by ring
    have h3 : c * inner ℝ x t < c * inner ℝ x y := by
      have h4 : s ^ 2 = 1 - c ^ 2 := by linarith
      rw [h4] at h2
      nlinarith
    have h5 := lt_of_mul_lt_mul_left h3 hcp.le
    rw [h1] at h5
    have h6 : b * inner ℝ x y' < b * inner ℝ x y := by
      have : inner ℝ x y = a * inner ℝ x y + b * inner ℝ x y := by rw [← add_mul, hab, one_mul]
      linarith
    exact lt_of_mul_lt_mul_left h6 hb.le

/-- The area of the unit sphere is `4 π`. -/
theorem toSphere_univ : (volume : Measure E3).toSphere univ = ENNReal.ofReal (4 * π) := by
  rw [Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

namespace CurveSystem

variable {n : ℕ} {V : Type} {S : CurveSystem n V} {p : V → E3}

/-- The radii of the vertices on half a turn along a curve add up to at least `π / 2`. -/
theorem half_turn [Fintype V] (h : TangentGraph S.graph p) (hneg : ∀ v, p (S.neg v) = -p v)
    (i : Fin n) : π / 2 ≤ ∑ j ∈ Finset.range (S.k i), capRadius (p (S.P i j)) := by
  let f : ℕ → ℝ := fun j => capRadius (p (S.P i j))
  have h1 : ∀ m : ℕ, angle (p (S.P i 0)) (p (S.P i m)) ≤
      ∑ j ∈ Finset.range m, (f j + f (j + 1)) := by
    intro m
    have h0 : ∀ v, p v ≠ 0 := fun v hv => by
      have := h.one_lt_norm v
      rw [hv, norm_zero] at this
      linarith
    induction m with
    | zero =>
      rw [Finset.sum_range_zero, Nat.cast_zero, angle_self (h0 _)]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      obtain ⟨t, ht⟩ := h.tangent _ _ (S.adj_succ i m)
      refine (angle_le_angle_add_angle _ (p (S.P i m)) _).trans (add_le_add ih ?_)
      have := angle_le_of_tangent ht
      simpa only [f, Nat.cast_add, Nat.cast_one] using this
  have h2 := h1 (S.k i)
  have h3 : S.P i (S.k i) = S.neg (S.P i 0) := by rw [← S.P_add, zero_add]
  have h4 : p (S.P i 0) ≠ 0 := fun hv => by
    have := h.one_lt_norm (S.P i 0)
    rw [hv, norm_zero] at this
    linarith
  rw [h3, hneg, angle_self_neg_of_nonzero h4, Finset.sum_add_distrib] at h2
  have h5 : ∑ j ∈ Finset.range (S.k i), f (j + 1) = ∑ j ∈ Finset.range (S.k i), f j := by
    have e1 := Finset.sum_range_succ f (S.k i)
    have e2 := Finset.sum_range_succ' f (S.k i)
    have e3 : f (S.k i) = f 0 := by
      simp only [f, Nat.cast_zero]
      rw [h3, hneg, capRadius_neg]
    linarith
  rw [h5] at h2
  change π / 2 ≤ ∑ j ∈ Finset.range (S.k i), f j
  linarith

theorem two_le_deg (S : CurveSystem n V) (v : V) : 2 ≤ S.deg v := by
  classical
  obtain ⟨i, i', hne, hi, hi'⟩ := S.surj v
  exact Finset.one_lt_card.2 ⟨i, by simpa using hi, i', by simpa using hi', hne⟩

/-- The areas belonging to the vertices add up to at most the area of the sphere. -/
theorem sum_area_le [Fintype V] (h : TangentGraph S.graph p) :
    ∑ v, areaFn (S.deg v) (capRadius (p v)) ≤ 4 * π := by
  classical
  let N : V → Set S2 := fun v => {x | ∀ w, w ≠ v → inner ℝ (x : E3) (p w) < inner ℝ (x : E3) (p v)}
  have hN : ∀ v, IsOpen (N v) := fun v => by
    have : N v = ⋂ w, ⋂ (_ : w ≠ v),
        {x : S2 | inner ℝ (x : E3) (p w) < inner ℝ (x : E3) (p v)} := by
      ext x
      simp [N]
    rw [this]
    refine isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hd : Pairwise (Function.onFun Disjoint N) := fun v w hvw => by
    refine Set.disjoint_left.2 fun x hv hw => ?_
    exact lt_asymm (hv w hvw.symm) (hw v hvw)
  have hA : ∀ v, ENNReal.ofReal (areaFn (S.deg v) (capRadius (p v))) ≤
      (volume : Measure E3).toSphere (N v) := by
    intro v
    have hv := h.one_lt_norm v
    have hex : ∀ w, ∃ e : E3, S.graph.Adj v w → ‖e‖ = 1 ∧ inner ℝ e (‖p v‖⁻¹ • p v) = 0 ∧
        ∀ x : E3, cos (capRadius (p v)) * inner ℝ e x <
          sin (capRadius (p v)) * inner ℝ (‖p v‖⁻¹ • p v) x →
            inner ℝ x (p w) < inner ℝ x (p v) := by
      intro w
      by_cases hw : S.graph.Adj v w
      · obtain ⟨t, ht⟩ := h.tangent v w hw
        obtain ⟨e, he⟩ := exists_direction hv ht
        exact ⟨e, fun _ => he⟩
      · exact ⟨0, fun hw' => absurd hw' hw⟩
    choose e he using hex
    refine areaFn_le_toSphere (S.two_le_deg v) (capRadius_pos hv) (capRadius_lt hv).le
      (Finset.univ.filter fun w => S.graph.Adj v w) (S.card_adj v).le (‖p v‖⁻¹ • p v) ?_ e
      (fun w hw => ?_) (N v) fun x hx => ?_
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
    · have := he w (Finset.mem_filter.1 hw).2
      exact ⟨this.1, this.2.1⟩
    · refine fun w hw => h.toConvexGraph.lt_of_adj (fun w hw => ?_) w hw
      exact (he w hw).2.2 x (hx w (Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩))
  have hsum : ∑ v, ENNReal.ofReal (areaFn (S.deg v) (capRadius (p v))) ≤
      ENNReal.ofReal (4 * π) := by
    refine (Finset.sum_le_sum fun v _ => hA v).trans ?_
    rw [← toSphere_univ]
    refine sum_measure_le_measure_univ (fun v _ => (hN v).measurableSet.nullMeasurableSet) ?_
    exact fun v _ w _ hvw => (hd hvw).aedisjoint
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_trans ?_ hsum)
  exact Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) _ _

end CurveSystem

end PseudolineNOver3LowerBou
