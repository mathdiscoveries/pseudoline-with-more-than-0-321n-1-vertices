/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.AreaFn
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Areas of cone-shaped regions of the unit sphere

Take the coordinates `(x, y, z)` of an orthonormal basis, with `(x, y)` written in polar form
`(ρ, φ)`. Let `J ⊆ (-π, π)` be measurable, and let `m` be a measurable function that is nonnegative
on `J`. Then the part of the unit sphere where `φ ∈ J` and `m φ * ρ < z` has area
`∫ φ in J, (1 - m φ / √(1 + (m φ) ^ 2))`.
-/

public section

namespace PseudolineNOver3LowerBou

open Real MeasureTheory Set
open scoped ENNReal Pointwise

/-- The density `1 - m / √(1 + m²)`. -/
@[expose] noncomputable def capDens (m : ℝ) : ℝ := 1 - m / √(1 + m ^ 2)

theorem capDens_nonneg (m : ℝ) : 0 ≤ capDens m := by
  unfold capDens
  rw [sub_nonneg, div_le_one (by positivity)]
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem measurable_capDens : Measurable capDens := by
  unfold capDens
  fun_prop

theorem lintegral_radial {m : ℝ} (hm : 0 ≤ m) :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * ENNReal.ofReal (√(1 - ρ ^ 2) - m * ρ) =
      ENNReal.ofReal (capDens m / 3) := by
  set c : ℝ := 1 / √(1 + m ^ 2) with hc
  have hpos : 0 < √(1 + m ^ 2) := by positivity
  have hc0 : 0 < c := by positivity
  have hc2 : c ^ 2 * (1 + m ^ 2) = 1 := by
    rw [hc, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hc1 : c ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg m)]
  have hsq : ∀ ρ, 0 < ρ → ρ ≤ c → m * ρ ≤ √(1 - ρ ^ 2) := by
    intro ρ h0 h1
    apply Real.le_sqrt_of_sq_le
    have : ρ ^ 2 ≤ c ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 1 + m ^ 2)]
  have hout : ∀ ρ, c < ρ → √(1 - ρ ^ 2) - m * ρ ≤ 0 := by
    intro ρ h1
    rw [sub_nonpos, Real.sqrt_le_left (by nlinarith [mul_nonneg hm (hc0.le.trans h1.le)])]
    have : c ^ 2 ≤ ρ ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 1 + m ^ 2)]
  rw [← Ioc_union_Ioi_eq_Ioi hc0.le, lintegral_union measurableSet_Ioi
    (Set.disjoint_left.2 fun x hx hx' => not_lt.2 hx.2 hx')]
  have h2 : ∫⁻ ρ in Ioi c, ENNReal.ofReal ρ * ENNReal.ofReal (√(1 - ρ ^ 2) - m * ρ) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0), lintegral_zero]
    intro ρ hρ
    simp only
    rw [ENNReal.ofReal_of_nonpos (hout ρ hρ), mul_zero]
  have h3 : ∫⁻ ρ in Ioc 0 c, ENNReal.ofReal ρ * ENNReal.ofReal (√(1 - ρ ^ 2) - m * ρ) =
      ∫⁻ ρ in Ioc 0 c, ENNReal.ofReal (ρ * (√(1 - ρ ^ 2) - m * ρ)) :=
    setLIntegral_congr_fun measurableSet_Ioc fun ρ hρ => (ENNReal.ofReal_mul hρ.1.le).symm
  have hcont : Continuous fun ρ : ℝ => ρ * (√(1 - ρ ^ 2) - m * ρ) := by fun_prop
  rw [h2, add_zero, h3, ← ofReal_integral_eq_lintegral_ofReal
    ((hcont.intervalIntegrable 0 c).1)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun ρ hρ =>
      mul_nonneg hρ.1.le (sub_nonneg.2 (hsq ρ hρ.1 hρ.2)))),
    ← intervalIntegral.integral_of_le hc0.le]
  congr 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc0.le
    (f := fun ρ => -(√(1 - ρ ^ 2)) ^ 3 / 3 - m * ρ ^ 3 / 3) (by fun_prop) ?_
    (hcont.intervalIntegrable 0 c)]
  · have h4 : √(1 - c ^ 2) = m * c := by
      rw [show 1 - c ^ 2 = (m * c) ^ 2 by linear_combination -hc2]
      exact Real.sqrt_sq (by positivity)
    rw [h4]
    have h5 : m / √(1 + m ^ 2) = m * c := by rw [hc]; ring
    unfold capDens
    rw [h5]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one]
    linear_combination (-(m * c) / 3) * hc2
  · intro ρ hρ
    have h6 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    have h7 : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 h6
    have h8 : HasDerivAt (fun ρ : ℝ => 1 - ρ ^ 2) (-(2 * ρ)) ρ := by
      simpa using (hasDerivAt_pow 2 ρ).const_sub 1
    have h9 := HasDerivAt.div_const
      (HasDerivAt.neg (HasDerivAt.pow (HasDerivAt.sqrt h8 h6.ne') 3)) 3
    have h10 := HasDerivAt.div_const (HasDerivAt.const_mul m (hasDerivAt_pow 3 ρ)) 3
    refine (HasDerivAt.sub h9 h10).congr_deriv ?_
    field_simp
    ring

/-- Coordinates of a vector in an orthonormal basis, grouped as `((x, y), z)`. -/
@[expose] noncomputable def coords (b : OrthonormalBasis (Fin 3) ℝ E3) (v : E3) : (ℝ × ℝ) × ℝ :=
  ((b.repr v 0, b.repr v 1), b.repr v 2)

theorem measurePreserving_coords (b : OrthonormalBasis (Fin 3) ℝ E3) :
    MeasurePreserving (coords b) volume volume := by
  have h1 := (PiLp.volume_preserving_ofLp (Fin 3)).comp b.measurePreserving_repr
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp h1
  have h3 := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))).comp h2
  have h4 := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ)))).comp h3
  convert h4 using 1
  funext v
  rfl

/-- The area of a cone-shaped region of the unit sphere, computed from its slices. -/
theorem toSphere_cone (b : OrthonormalBasis (Fin 3) ℝ E3) (C : E3 → Prop)
    (hC : MeasurableSet {v | C v}) (hom : ∀ (v : E3) (t : ℝ), 0 < t → (C (t • v) ↔ C v))
    (J : Set ℝ) (hJ : MeasurableSet J) (hJ' : J ⊆ Ioo (-π) π) (m : ℝ → ℝ) (hm : Measurable m)
    (hm0 : ∀ φ ∈ J, 0 ≤ m φ)
    (h1 : ∀ v φ ρ, 0 < ρ → φ ∈ Ioo (-π) π → (coords b v).1 = (ρ * cos φ, ρ * sin φ) → C v →
      φ ∈ J ∧ m φ * ρ ≤ (coords b v).2)
    (h2 : ∀ v φ ρ, 0 < ρ → φ ∈ J → (coords b v).1 = (ρ * cos φ, ρ * sin φ) →
      m φ * ρ < (coords b v).2 → C v) :
    (volume : Measure E3).toSphere {x : S2 | C x} = ∫⁻ φ in J, ENNReal.ofReal (capDens (m φ)) := by
  have hms : MeasurableSet {x : S2 | C x} := measurable_subtype_coe hC
  rw [Measure.toSphere_apply' _ hms]
  have hset : Ioo (0 : ℝ) 1 • ((↑) '' {x : S2 | C x} : Set E3) = {v | v ≠ 0 ∧ ‖v‖ < 1 ∧ C v} := by
    ext v
    simp only [Set.mem_smul, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, -, ⟨x, hx, rfl⟩, rfl⟩
      have hx1 : ‖(x : E3)‖ = 1 := by simp
      refine ⟨smul_ne_zero ht.1.ne' fun h => by rw [h, norm_zero] at hx1; exact zero_ne_one hx1,
        ?_, (hom _ _ ht.1).2 hx⟩
      rw [norm_smul, hx1, mul_one, Real.norm_of_nonneg ht.1.le]
      exact ht.2
    · rintro ⟨h0, hn, hv⟩
      have hp : 0 < ‖v‖ := norm_pos_iff.2 h0
      refine ⟨‖v‖, ⟨hp, hn⟩, ‖v‖⁻¹ • v, ⟨⟨‖v‖⁻¹ • v, ?_⟩, ?_, rfl⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
      · exact (hom _ _ (inv_pos.2 hp)).2 hv
      · rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  rw [hset]
  -- transport to coordinates
  let e : E3 ≃ (ℝ × ℝ) × ℝ :=
    { toFun := coords b
      invFun := fun q => b.repr.symm (WithLp.toLp 2 ![q.1.1, q.1.2, q.2])
      left_inv := fun v => by
        apply b.repr.injective
        rw [LinearIsometryEquiv.apply_symm_apply]
        ext i
        fin_cases i <;> rfl
      right_inv := fun q => by
        simp [coords] }
  have hinv : Measurable e.symm := by
    change Measurable fun q : (ℝ × ℝ) × ℝ => b.repr.symm (WithLp.toLp 2 ![q.1.1, q.1.2, q.2])
    apply Continuous.measurable
    refine b.repr.symm.continuous.comp ((PiLp.continuous_toLp 2 _).comp ?_)
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  set B : Set E3 := {v | v ≠ 0 ∧ ‖v‖ < 1 ∧ C v} with hB
  have hBm : MeasurableSet B :=
    (measurableSet_singleton (0 : E3)).compl.inter
      ((measurableSet_lt measurable_norm measurable_const).inter hC)
  set S : Set ((ℝ × ℝ) × ℝ) := e.symm ⁻¹' B with hS
  have hSm : MeasurableSet S := hinv hBm
  have hBS : B = coords b ⁻¹' S := by
    ext v
    change _ ↔ e.symm (e v) ∈ B
    rw [Equiv.symm_apply_apply]
  have hvol : volume B = volume S := by
    rw [hBS]
    exact (measurePreserving_coords b).measure_preimage hSm.nullMeasurableSet
  have hnorm : ∀ q, ‖e.symm q‖ ^ 2 = q.1.1 ^ 2 + q.1.2 ^ 2 + q.2 ^ 2 := by
    intro q
    change ‖b.repr.symm (WithLp.toLp 2 ![q.1.1, q.1.2, q.2])‖ ^ 2 = _
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  rw [hvol]
  change _ * (Measure.prod volume volume) S = _
  rw [Measure.prod_apply hSm, ← lintegral_comp_polarCoord_symm]
  -- slices
  have hslice : ∀ ρ φ : ℝ, 0 < ρ → φ ∈ Ioo (-π) π →
      volume (Prod.mk (polarCoord.symm (ρ, φ)) ⁻¹' S) =
        J.indicator (fun φ => ENNReal.ofReal (√(1 - ρ ^ 2) - m φ * ρ)) φ := by
    intro ρ φ hρ hφ
    have hpc : polarCoord.symm (ρ, φ) = (ρ * cos φ, ρ * sin φ) := rfl
    have hc : ∀ z, coords b (e.symm (polarCoord.symm (ρ, φ), z)) =
        ((ρ * cos φ, ρ * sin φ), z) := fun z => e.apply_symm_apply _
    have hn : ∀ z, ‖e.symm (polarCoord.symm (ρ, φ), z)‖ ^ 2 = ρ ^ 2 + z ^ 2 := by
      intro z
      rw [hnorm, hpc]
      linear_combination ρ ^ 2 * cos_sq_add_sin_sq φ
    have hsub : Prod.mk (polarCoord.symm (ρ, φ)) ⁻¹' S ⊆ {z | φ ∈ J ∧ m φ * ρ ≤ z ∧
        ρ ^ 2 + z ^ 2 < 1} := by
      rintro z ⟨-, hz1, hz2⟩
      have := h1 _ φ ρ hρ hφ (by rw [hc]) hz2
      rw [hc] at this
      refine ⟨this.1, this.2, ?_⟩
      rw [← hn]
      nlinarith [norm_nonneg (e.symm (polarCoord.symm (ρ, φ), z))]
    by_cases hφJ : φ ∈ J
    · rw [Set.indicator_of_mem hφJ]
      refine le_antisymm ?_ ?_
      · calc _ ≤ volume (Ico (m φ * ρ) (√(1 - ρ ^ 2))) := by
              refine measure_mono (hsub.trans ?_)
              rintro z ⟨-, hz1, hz2⟩
              refine ⟨hz1, ?_⟩
              have : 0 ≤ z := (mul_nonneg (hm0 φ hφJ) hρ.le).trans hz1
              exact Real.lt_sqrt_of_sq_lt (by linarith)
          _ = _ := Real.volume_Ico
      · calc _ = volume (Ioo (m φ * ρ) (√(1 - ρ ^ 2))) := Real.volume_Ioo.symm
          _ ≤ _ := by
              refine measure_mono ?_
              rintro z ⟨hz1, hz2⟩
              have hz0 : 0 ≤ z := (mul_nonneg (hm0 φ hφJ) hρ.le).trans hz1.le
              have hz3 : z ^ 2 < 1 - ρ ^ 2 := (Real.lt_sqrt hz0).1 hz2
              have hz4 := hn z
              refine ⟨?_, ?_, h2 _ φ ρ hρ hφJ (by rw [hc]) (by rw [hc]; exact hz1)⟩
              · intro h0
                rw [h0, norm_zero] at hz4
                nlinarith
              · nlinarith [norm_nonneg (e.symm (polarCoord.symm (ρ, φ), z))]
    · rw [Set.indicator_of_notMem hφJ]
      refine measure_mono_null (hsub.trans fun z hz => hφJ hz.1) measure_empty
  have htar : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htar]
  have hcongr : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 •
        volume (Prod.mk (polarCoord.symm p) ⁻¹' S) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 *
        J.indicator (fun φ => ENNReal.ofReal (√(1 - p.1 ^ 2) - m φ * p.1)) p.2 := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨ρ, φ⟩ ⟨hρ, hφ⟩
    simp only [smul_eq_mul]
    rw [hslice ρ φ hρ hφ]
  rw [hcongr]
  have hmeas : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 *
      J.indicator (fun φ => ENNReal.ofReal (√(1 - p.1 ^ 2) - m φ * p.1)) p.2 := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
    have : (fun p : ℝ × ℝ => J.indicator
        (fun φ => ENNReal.ofReal (√(1 - p.1 ^ 2) - m φ * p.1)) p.2) =
        (Prod.snd ⁻¹' J).indicator
          (fun p : ℝ × ℝ => ENNReal.ofReal (√(1 - p.1 ^ 2) - m p.2 * p.1)) := by
      ext p
      simp only [Set.indicator, Set.mem_preimage]
      rfl
    rw [this]
    refine Measurable.indicator ?_ (measurable_snd hJ)
    have : Measurable fun p : ℝ × ℝ => m p.2 := by fun_prop
    refine ENNReal.measurable_ofReal.comp (Measurable.sub (by fun_prop) (this.mul measurable_fst))
  rw [Measure.volume_eq_prod, setLIntegral_prod_symm _ hmeas.aemeasurable]
  have hinner : ∀ φ, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ *
        J.indicator (fun φ => ENNReal.ofReal (√(1 - ρ ^ 2) - m φ * ρ)) φ =
      J.indicator (fun φ => ENNReal.ofReal (capDens (m φ) / 3)) φ := by
    intro φ
    by_cases hφJ : φ ∈ J
    · simp only [Set.indicator_of_mem hφJ]
      exact lintegral_radial (hm0 φ hφJ)
    · simp only [Set.indicator_of_notMem hφJ, mul_zero, lintegral_zero]
  simp only [hinner]
  rw [setLIntegral_indicator hJ, Set.inter_eq_left.2 hJ', finrank_euclideanSpace_fin,
    ← lintegral_const_mul _ (by
      exact ENNReal.measurable_ofReal.comp ((measurable_capDens.comp hm).div_const 3))]
  refine lintegral_congr fun φ => ?_
  rw [show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end PseudolineNOver3LowerBou
