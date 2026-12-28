/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.SphereArea
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The area of a right spherical triangle
-/

public section

namespace PseudolineNOver3LowerBou

open Real MeasureTheory Set
open scoped ENNReal

/-- An orthonormal basis with prescribed first and third vectors, in which a given vector has a
nonnegative second coordinate. -/
theorem exists_basis {e₁ e₃ : E3} (h1 : ‖e₁‖ = 1) (h3 : ‖e₃‖ = 1) (h : inner ℝ e₁ e₃ = 0)
    (c : E3) : ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 0 = e₁ ∧ b 2 = e₃ ∧ 0 ≤ inner ℝ (b 1) c := by
  have key : ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 0 = e₁ ∧ b 2 = e₃ := by
    have ho : Orthonormal ℝ (({0, 2} : Set (Fin 3)).domRestrict ![e₁, 0, e₃]) := by
      rw [orthonormal_iff_ite]
      have h31 : inner ℝ e₃ e₁ = 0 := by rw [real_inner_comm]; exact h
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · simp [Set.domRestrict, h1]
      · rw [ite_eq_right fun hh => absurd (congrArg Subtype.val hh) (by decide)]
        simpa [Set.domRestrict] using h
      · rw [ite_eq_right fun hh => absurd (congrArg Subtype.val hh) (by decide)]
        simpa [Set.domRestrict] using h31
      · simp [Set.domRestrict, h3]
    obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
    exact ⟨b, by simpa using hb 0 (by simp), by simpa using hb 2 (by simp)⟩
  obtain ⟨b, hb0, hb2⟩ := key
  rcases le_total 0 (inner ℝ (b 1) c) with hc | hc
  · exact ⟨b, hb0, hb2, hc⟩
  · have ho : Orthonormal ℝ ![b 0, -b 1, b 2] := by
      rw [orthonormal_iff_ite]
      have := orthonormal_iff_ite.1 b.orthonormal
      intro i j
      fin_cases i <;> fin_cases j <;> simp [this]
    let b' := OrthonormalBasis.mk ho (by
      rw [LinearIndependent.span_eq_top_of_card_eq_finrank ho.linearIndependent (by simp)])
    refine ⟨b', by simp [b', hb0], by simp [b', hb2], ?_⟩
    simp only [b', OrthonormalBasis.coe_mk, Matrix.cons_val_one, Matrix.cons_val_zero,
      inner_neg_left]
    linarith

theorem coords_eq (b : OrthonormalBasis (Fin 3) ℝ E3) (v : E3) :
    coords b v = ((inner ℝ (b 0) v, inner ℝ (b 1) v), inner ℝ (b 2) v) := by
  simp only [coords, OrthonormalBasis.repr_apply_apply]

theorem inner_eq_coords (b : OrthonormalBasis (Fin 3) ℝ E3) (v w : E3) :
    inner ℝ v w = inner ℝ (b 0) v * inner ℝ (b 0) w + inner ℝ (b 1) v * inner ℝ (b 1) w +
      inner ℝ (b 2) v * inner ℝ (b 2) w := by
  rw [← b.sum_inner_mul_inner, Fin.sum_univ_three]
  simp only [real_inner_comm]

/-- Integral of the density of a half-space boundary at distance `R` from the pole. -/
theorem hasDerivAt_prim {R : ℝ} (hR : 0 < R) (hR' : R ≤ π / 2) (φ : ℝ) :
    HasDerivAt (fun φ => φ - arcsin (cos R * sin φ)) (capDens (cos R / sin R * cos φ)) φ := by
  have hs : 0 < sin R := sin_pos_of_pos_of_lt_pi hR (by linarith [pi_pos])
  have h2 : (cos R * sin φ) ^ 2 < 1 := by
    have := sin_sq_add_cos_sq R
    have := sin_sq_add_cos_sq φ
    nlinarith [mul_nonneg (sq_nonneg (cos R)) (sq_nonneg (cos φ)), pow_pos hs 2]
  have h3 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h2)
  have h4 := HasDerivAt.const_mul (cos R) (hasDerivAt_sin φ)
  have h5 := (hasDerivAt_arcsin (by linarith : cos R * sin φ ≠ -1) (by linarith)).comp φ h4
  refine (HasDerivAt.sub (hasDerivAt_id φ) h5).congr_deriv ?_
  unfold capDens
  congr 1
  have h6 : √(1 + (cos R / sin R * cos φ) ^ 2) = √(1 - (cos R * sin φ) ^ 2) / sin R := by
    rw [show 1 + (cos R / sin R * cos φ) ^ 2 = (1 - (cos R * sin φ) ^ 2) / sin R ^ 2 by
      field_simp
      linear_combination sin_sq_add_cos_sq R + (cos R) ^ 2 * sin_sq_add_cos_sq φ,
      Real.sqrt_div (by linarith), Real.sqrt_sq hs.le]
  have h7 : 0 < √(1 - (cos R * sin φ) ^ 2) := Real.sqrt_pos.2 (by linarith)
  rw [h6]
  field_simp

theorem continuous_capDens : Continuous capDens := by
  unfold capDens
  refine continuous_const.sub (continuous_id.div (by fun_prop) fun m => ?_)
  positivity

theorem integral_capDens {R : ℝ} (hR : 0 < R) (hR' : R ≤ π / 2) (x y : ℝ) :
    ∫ φ in x..y, capDens (cos R / sin R * cos φ) =
      (y - arcsin (cos R * sin y)) - (x - arcsin (cos R * sin x)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hasDerivAt_prim hR hR' φ)
    ((continuous_capDens.comp (by fun_prop)).intervalIntegrable _ _)

theorem triFn_nonneg {α R : ℝ} (h0 : 0 < α) (hR : 0 < R) (hR' : R ≤ π / 2) :
    0 ≤ triFn α R := by
  have h := integral_capDens hR hR' 0 α
  rw [sin_zero, mul_zero, arcsin_zero, sub_zero, sub_zero] at h
  unfold triFn
  rw [← h]
  exact intervalIntegral.integral_nonneg h0.le fun _ _ => capDens_nonneg _

theorem toSphere_triCone {α R : ℝ} (h0 : 0 < α) (h1 : α < π / 2) (hR : 0 < R) (hR' : R ≤ π / 2)
    (f : OrthonormalBasis (Fin 3) ℝ E3) :
    (volume : Measure E3).toSphere {x : S2 | 0 ≤ inner ℝ (f 1) (x : E3) ∧
      inner ℝ (f 1) (x : E3) * cos α ≤ inner ℝ (f 0) (x : E3) * sin α ∧
      cos R * inner ℝ (f 0) (x : E3) ≤ sin R * inner ℝ (f 2) (x : E3)} =
      ENNReal.ofReal (triFn α R) := by
  have hs : 0 < sin R := sin_pos_of_pos_of_lt_pi hR (by linarith [pi_pos])
  have hcR : 0 ≤ cos R := cos_nonneg_of_mem_Icc ⟨by linarith, hR'⟩
  let C : E3 → Prop := fun v => 0 ≤ inner ℝ (f 1) v ∧
    inner ℝ (f 1) v * cos α ≤ inner ℝ (f 0) v * sin α ∧
    cos R * inner ℝ (f 0) v ≤ sin R * inner ℝ (f 2) v
  have hi : ∀ i, Continuous fun v : E3 => inner ℝ (f i) v := fun i => by fun_prop
  have hCm : MeasurableSet {v | C v} :=
    ((isClosed_le continuous_const (hi 1)).inter
      ((isClosed_le ((hi 1).mul continuous_const) ((hi 0).mul continuous_const)).inter
        (isClosed_le (continuous_const.mul (hi 0)) (continuous_const.mul (hi 2))))).measurableSet
  have hcone := toSphere_cone f C hCm (by
      intro v t ht
      simp only [C, inner_smul_right]
      refine and_congr ?_ (and_congr ?_ ?_)
      · exact mul_nonneg_iff_of_pos_left ht
      · rw [mul_assoc, mul_assoc, mul_le_mul_iff_right₀ ht]
      · rw [mul_left_comm, mul_left_comm (sin R), mul_le_mul_iff_right₀ ht])
    (Icc 0 α) measurableSet_Icc (fun φ hφ => ⟨by linarith [hφ.1, pi_pos], by linarith [hφ.2]⟩)
    (fun φ => cos R / sin R * cos φ) (by fun_prop)
    (fun φ hφ => mul_nonneg (div_nonneg hcR hs.le)
      (cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩))
    (by
      intro v φ ρ hρ hφ hv hC
      rw [coords_eq] at hv ⊢
      obtain ⟨hv0, hv1⟩ := Prod.ext_iff.1 hv
      simp only at hv0 hv1 ⊢
      obtain ⟨c1, c2, c3⟩ := hC
      rw [hv1] at c1 c2
      rw [hv0] at c2 c3
      have s1 : 0 ≤ sin φ := (mul_nonneg_iff_of_pos_left hρ).1 c1
      have s2 : sin (φ - α) ≤ 0 := by
        rw [sin_sub]
        by_contra hcon
        have := mul_pos hρ (not_le.1 hcon)
        linarith
      have p0 : 0 ≤ φ := by
        by_contra hcon
        exact absurd (sin_neg_of_neg_of_neg_pi_lt (not_le.1 hcon) hφ.1) (not_lt.2 s1)
      have p1 : φ ≤ α := by
        by_contra hcon
        exact absurd (sin_pos_of_pos_of_lt_pi (sub_pos.2 (not_le.1 hcon))
          (by linarith [hφ.2])) (not_lt.2 s2)
      refine ⟨⟨p0, p1⟩, ?_⟩
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hs]
      linarith)
    (by
      intro v φ ρ hρ hφ hv hz
      rw [coords_eq] at hv hz
      obtain ⟨hv0, hv1⟩ := Prod.ext_iff.1 hv
      simp only at hv0 hv1 hz
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hs] at hz
      refine ⟨?_, ?_, ?_⟩
      · rw [hv1]
        exact mul_nonneg hρ.le (sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2]))
      · rw [hv0, hv1]
        have s2 : sin (φ - α) ≤ 0 :=
          sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hφ.2]) (by linarith [hφ.1])
        rw [sin_sub] at s2
        have := mul_nonneg hρ.le (neg_nonneg.2 s2)
        linarith
      · rw [hv0]
        linarith)
  have hint := integral_capDens hR hR' 0 α
  have hcont : Continuous fun φ => capDens (cos R / sin R * cos φ) :=
    continuous_capDens.comp (by fun_prop)
  rw [sin_zero, mul_zero, arcsin_zero, sub_zero, sub_zero] at hint
  change (volume : Measure E3).toSphere {x : S2 | C x} = _
  rw [hcone, ← ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc) (Filter.Eventually.of_forall fun _ => capDens_nonneg _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h0.le, hint]
  rfl

/-- The area of the triangle with a right angle at `b`, side `R` from `a` to `b` and angle `α` at
`a`. -/
theorem sphArea_triangle {α R : ℝ} (h0 : 0 < α) (h1 : α < π / 2) (hR : 0 < R) (hR' : R ≤ π / 2)
    {a b c : S2} (hab : InnerProductGeometry.angle (a : E3) (b : E3) = R)
    (ha : sphAngle a b c = α) (hb : sphAngle b a c = π / 2) :
    sphArea (sphTriangle a b c) = triFn α R := by
  have hs : 0 < sin R := sin_pos_of_pos_of_lt_pi hR (by linarith [pi_pos])
  have hcR : 0 ≤ cos R := cos_nonneg_of_mem_Icc ⟨by linarith, hR'⟩
  have hsa : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hca : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have na : ‖(a : E3)‖ = 1 := by simp
  have nb : ‖(b : E3)‖ = 1 := by simp
  have hiab : inner ℝ (a : E3) (b : E3) = cos R := by
    rw [← hab, InnerProductGeometry.cos_angle, na, nb]; simp
  have haa : inner ℝ (a : E3) (a : E3) = 1 := by rw [real_inner_self_eq_norm_sq, na]; norm_num
  have hbb : inner ℝ (b : E3) (b : E3) = 1 := by rw [real_inner_self_eq_norm_sq, nb]; norm_num
  have hba : inner ℝ (b : E3) (a : E3) = cos R := by rw [real_inner_comm]; exact hiab
  have hRsq := sin_sq_add_cos_sq R
  -- the frame
  set e₁ : E3 := (sin R)⁻¹ • ((b : E3) - cos R • (a : E3)) with he1
  have hbe : (b : E3) = sin R • e₁ + cos R • (a : E3) := by
    rw [he1, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, sub_add_cancel]
  have h13 : inner ℝ e₁ (a : E3) = 0 := by
    rw [he1, inner_smul_left, inner_sub_left, inner_smul_left, hba, haa]; simp
  have h11 : ‖e₁‖ = 1 := by
    have : inner ℝ e₁ e₁ = 1 := by
      rw [he1, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hba, haa, hbb, hiab]
      simp only [conj_trivial]
      field_simp
      linear_combination -hRsq
    rw [real_inner_self_eq_norm_sq] at this
    nlinarith [norm_nonneg e₁]
  obtain ⟨f, hf0, hf2, hf1⟩ := exists_basis h11 na h13 (c : E3)
  have o00 : inner ℝ (f 0) (f 0) = 1 := by simp
  have o10 : inner ℝ (f 1) (f 0) = 0 := by simp
  have o20 : inner ℝ (f 2) (f 0) = 0 := by simp
  have o02 : inner ℝ (f 0) (f 2) = 0 := by simp
  have o12 : inner ℝ (f 1) (f 2) = 0 := by simp
  have o22 : inner ℝ (f 2) (f 2) = 1 := by simp
  set X := inner ℝ (f 0) (c : E3) with hX
  set Y := inner ℝ (f 1) (c : E3) with hY
  set Z := inner ℝ (f 2) (c : E3) with hZ
  have hbe' : (b : E3) = sin R • f 0 + cos R • f 2 := by rw [hf0, hf2]; exact hbe
  have hbc : inner ℝ (b : E3) (c : E3) = sin R * X + cos R * Z := by
    rw [hbe', inner_add_left, inner_smul_left, inner_smul_left]; rfl
  -- the right angle at `b`
  have hZX : sin R * Z = cos R * X := by
    have h := InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.2 hb
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hba, hbb, hiab, hbc, ← hf2] at h
    simp only [conj_trivial] at h
    rw [← hZ] at h
    have : sin R * (sin R * Z - cos R * X) = 0 := by linear_combination h + Z * hRsq
    linarith [(mul_eq_zero.1 this).resolve_left hs.ne']
  -- the angle at `a`
  have hw : ((b : E3) - inner ℝ (a : E3) (b : E3) • (a : E3)) = sin R • f 0 := by
    rw [hiab, hbe', ← hf2]; simp
  set w : E3 := (c : E3) - inner ℝ (a : E3) (c : E3) • (a : E3) with hwd
  have hw0 : inner ℝ (f 0) w = X := by
    rw [hwd, inner_sub_right, inner_smul_right, ← hf2, o02]; simp [hX]
  have hw1 : inner ℝ (f 1) w = Y := by
    rw [hwd, inner_sub_right, inner_smul_right, ← hf2, o12]; simp [hY]
  have hw2 : inner ℝ (f 2) w = 0 := by
    rw [hwd, inner_sub_right, inner_smul_right, ← hf2, o22]; simp
  have hwn : ‖w‖ ^ 2 = X ^ 2 + Y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_coords f, hw0, hw1, hw2]; ring
  have hang : InnerProductGeometry.angle (f 0) w = α := by
    rw [← ha]
    unfold sphAngle
    rw [hw, InnerProductGeometry.angle_smul_left_of_pos _ _ hs]
  set k := ‖w‖ with hk
  have hk0 : 0 < k := by
    rw [hk, norm_pos_iff]
    intro h0'
    rw [h0', InnerProductGeometry.angle_zero_right] at hang
    linarith
  have hXk : X = k * cos α := by
    rw [← hang, ← hw0, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm, ← hk]
    have : ‖f 0‖ = 1 := f.orthonormal.1 0
    rw [this]; ring
  have hYk : Y = k * sin α := by
    have h : Y ^ 2 = (k * sin α) ^ 2 := by
      have := sin_sq_add_cos_sq α
      rw [hXk] at hwn
      linear_combination -hwn - k ^ 2 * this
    exact (sq_eq_sq₀ hf1 (by positivity)).1 h
  -- the triangle as a cone
  let C : E3 → Prop := fun v => 0 ≤ inner ℝ (f 1) v ∧
    inner ℝ (f 1) v * cos α ≤ inner ℝ (f 0) v * sin α ∧
    cos R * inner ℝ (f 0) v ≤ sin R * inner ℝ (f 2) v
  have hT : sphTriangle a b c = {x : S2 | C x} := by
    ext x
    simp only [sphTriangle, Set.mem_ofPred_eq, C]
    constructor
    · rintro ⟨s, t, u, hs0, ht0, hu0, hx⟩
      have e0 : inner ℝ (f 0) (x : E3) = t * sin R + u * X := by
        rw [hx, hbe', ← hf2, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, o00, o02]
        ring
      have e1 : inner ℝ (f 1) (x : E3) = u * Y := by
        rw [hx, hbe', ← hf2, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, o10, o12]
        ring
      have e2 : inner ℝ (f 2) (x : E3) = s + t * cos R + u * Z := by
        rw [hx, hbe', ← hf2, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, o20, o22]
        ring
      rw [e0, e1, e2]
      refine ⟨mul_nonneg hu0 hf1, ?_, ?_⟩
      · rw [hXk, hYk]
        have := mul_nonneg ht0 (mul_pos hs hsa).le
        linarith
      · have h5 := mul_nonneg hs0 hs.le
        have h6 : u * (sin R * Z) = u * (cos R * X) := by rw [hZX]
        linarith
    · rintro ⟨c1, c2, c3⟩
      set x0 := inner ℝ (f 0) (x : E3)
      set x1 := inner ℝ (f 1) (x : E3)
      set x2 := inner ℝ (f 2) (x : E3)
      have hks : 0 < k * sin α := by positivity
      refine ⟨(sin R * x2 - cos R * x0) / sin R, (x0 * sin α - x1 * cos α) / (sin α * sin R),
        x1 / (k * sin α), div_nonneg (by linarith) hs.le, div_nonneg (by linarith) (by positivity),
        div_nonneg c1 hks.le, ?_⟩
      have hc : (c : E3) = X • f 0 + Y • f 1 + Z • f 2 := by
        have := f.sum_repr (c : E3)
        rw [Fin.sum_univ_three] at this
        simp only [OrthonormalBasis.repr_apply_apply] at this
        exact this.symm
      have hx : (x : E3) = x0 • f 0 + x1 • f 1 + x2 • f 2 := by
        have := f.sum_repr (x : E3)
        rw [Fin.sum_univ_three] at this
        simp only [OrthonormalBasis.repr_apply_apply] at this
        exact this.symm
      have hZ' : Z = cos R * (k * cos α) / sin R := by
        rw [eq_div_iff hs.ne', ← hXk]; linarith
      rw [hc, hbe', ← hf2, hXk, hYk, hZ']
      conv_lhs => rw [hx]
      match_scalars <;> field_simp <;> ring
  rw [hT, sphArea, Measure.real, toSphere_triCone h0 h1 hR hR' f,
    ENNReal.toReal_ofReal (triFn_nonneg h0 hR hR')]

end PseudolineNOver3LowerBou
