/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.TriArea
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lower bound for the area of a spherical region cut out by few half-spaces

Let `r ≥ 2` and `0 < R ≤ π/2`. Fix a family of at most `2 r` great circles at distance `R` from
the pole `p` on the unit sphere. If a region contains the intersection of all their open pole-side
hemispheres, then its area is at least `A_r(R)`.
-/

public section

namespace PseudolineNOver3LowerBou

open Real MeasureTheory Set
open scoped ENNReal

theorem capDens_antitone : Antitone capDens := by
  intro m m' h
  unfold capDens
  rw [← sin_arctan, ← sin_arctan]
  have := strictMonoOn_sin.monotoneOn
    ⟨(neg_pi_div_two_lt_arctan m).le, (arctan_lt_pi_div_two m).le⟩
    ⟨(neg_pi_div_two_lt_arctan m').le, (arctan_lt_pi_div_two m').le⟩ (arctan_mono h)
  linarith

/-- The area lost by cutting with one great circle, as a function of the direction. -/
noncomputable def cutFn (α R φ : ℝ) : ℝ :=
  max 0 (capDens (cos R / sin R * cos α) - capDens (cos R / sin R * cos φ))

theorem continuous_cutFn (α R : ℝ) : Continuous (cutFn α R) := by
  have : Continuous fun φ => capDens (cos R / sin R * cos φ) :=
    continuous_capDens.comp (by fun_prop)
  exact continuous_const.max (continuous_const.sub this)

theorem integral_cutFn {α R : ℝ} (h0 : 0 < α) (h1 : α < π / 2) (hR : 0 < R) (hR' : R ≤ π / 2) :
    ∫ φ in (-π)..π, cutFn α R φ =
      2 * α * capDens (cos R / sin R * cos α) - 2 * triFn α R := by
  have hs : 0 < sin R := sin_pos_of_pos_of_lt_pi hR (by linarith [pi_pos])
  have hcR : 0 ≤ cos R / sin R :=
    div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith, hR'⟩) hs.le
  have hi := fun x y => (continuous_cutFn α R).intervalIntegrable (μ := volume) x y
  have hcont : Continuous fun φ => capDens (cos R / sin R * cos φ) :=
    continuous_capDens.comp (by fun_prop)
  have zero : ∀ φ, cos φ ≤ cos α → cutFn α R φ = 0 := by
    intro φ hφ
    exact max_eq_left (sub_nonpos.2 (capDens_antitone (mul_le_mul_of_nonneg_left hφ hcR)))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-π) (-α)) (hi (-α) π),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-α) α) (hi α π)]
  have e1 : ∫ φ in (-π)..(-α), cutFn α R φ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro φ hφ
    rw [uIcc_of_le (by linarith)] at hφ
    apply zero
    rw [← cos_neg φ]
    exact cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith [hφ.1]) (by linarith [hφ.2])
  have e3 : ∫ φ in α..π, cutFn α R φ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro φ hφ
    rw [uIcc_of_le (by linarith)] at hφ
    exact zero φ (cos_le_cos_of_nonneg_of_le_pi h0.le hφ.2 hφ.1)
  have e2 : ∫ φ in (-α)..α, cutFn α R φ = ∫ φ in (-α)..α,
      (capDens (cos R / sin R * cos α) - capDens (cos R / sin R * cos φ)) := by
    apply intervalIntegral.integral_congr
    intro φ hφ
    rw [uIcc_of_le (by linarith)] at hφ
    have : cos α ≤ cos φ := by
      rw [← cos_abs φ]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.2 hφ)
    exact max_eq_right (sub_nonneg.2 (capDens_antitone (mul_le_mul_of_nonneg_left this hcR)))
  rw [e1, e2, e3, intervalIntegral.integral_sub (by simp) (hcont.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_capDens hR hR', sin_neg, mul_neg, arcsin_neg,
    smul_eq_mul]
  unfold triFn
  ring

theorem integral_cutFn_sub (α R ψ : ℝ) :
    ∫ φ in (-π)..π, cutFn α R (φ - ψ) = ∫ φ in (-π)..π, cutFn α R φ := by
  have hp : Function.Periodic (cutFn α R) (2 * π) := fun φ => by
    simp only [cutFn, cos_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_right (cutFn α R) ψ]
  have := hp.intervalIntegral_add_eq (-π - ψ) (-π)
  rw [show -π - ψ + 2 * π = π - ψ by ring, show -π + 2 * π = π by ring] at this
  exact this

/-- **Area of a region cut out by few great circles.** -/
theorem areaFn_le_toSphere {r : ℕ} (hr : 2 ≤ r) {R : ℝ} (hR : 0 < R) (hR' : R ≤ π / 2)
    {ι : Type*} (s : Finset ι) (hs : s.card ≤ 2 * r) (p : E3) (hp : ‖p‖ = 1) (e : ι → E3)
    (he : ∀ j ∈ s, ‖e j‖ = 1 ∧ inner ℝ (e j) p = 0) (U : Set S2)
    (hU : ∀ x : S2, (∀ j ∈ s, cos R * inner ℝ (e j) (x : E3) < sin R * inner ℝ p (x : E3)) →
      x ∈ U) :
    ENNReal.ofReal (areaFn r R) ≤ (volume : Measure E3).toSphere U := by
  classical
  obtain ⟨h0, h1⟩ := angle_bounds hr
  set α := π / (2 * r) with hα
  have h1' : α < π / 2 := by linarith [pi_pos]
  have hsR : 0 < sin R := sin_pos_of_pos_of_lt_pi hR (by linarith [pi_pos])
  have hcR : 0 ≤ cos R / sin R :=
    div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith, hR'⟩) hsR.le
  have hca : 0 ≤ cos α := cos_nonneg_of_mem_Icc ⟨by linarith, h1'.le⟩
  obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 2 = p := by
    have ho : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict ![0, 0, p]) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, rfl⟩ ⟨j, rfl⟩
      simp [Set.domRestrict, hp]
    obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
    exact ⟨b, by simpa using hb 2 (by simp)⟩
  have hψ : ∀ j, ∃ ψ : ℝ, j ∈ s → inner ℝ (b 0) (e j) = cos ψ ∧ inner ℝ (b 1) (e j) = sin ψ := by
    intro j
    by_cases hj : j ∈ s
    · have h2 : inner ℝ (b 0) (e j) ^ 2 + inner ℝ (b 1) (e j) ^ 2 = 1 := by
        have := inner_eq_coords b (e j) (e j)
        have hpj : inner ℝ p (e j) = 0 := by rw [real_inner_comm]; exact (he j hj).2
        rw [real_inner_self_eq_norm_sq, (he j hj).1, hb, hpj] at this
        linarith
      set z : ℂ := ⟨inner ℝ (b 0) (e j), inner ℝ (b 1) (e j)⟩ with hz
      have hz1 : ‖z‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, hz]
        simp only
        rw [h2, Real.sqrt_one]
      have hz0 : z ≠ 0 := by
        intro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
      refine ⟨z.arg, fun _ => ⟨?_, ?_⟩⟩
      · rw [Complex.cos_arg hz0, hz1, div_one]
      · rw [Complex.sin_arg, hz1, div_one]
    · exact ⟨0, fun h => absurd h hj⟩
  choose ψ hψ using hψ
  -- the slices
  let g : Option ι → ℝ → ℝ := fun o φ =>
    o.elim (cos R / sin R * cos α) fun j => cos R / sin R * cos (φ - ψ j)
  have ht : (Finset.insertNone s).Nonempty := ⟨none, Finset.none_mem_insertNone⟩
  let m : ℝ → ℝ := fun φ => (Finset.insertNone s).sup' ht fun o => g o φ
  have hle : ∀ φ, ∀ o ∈ Finset.insertNone s, g o φ ≤ m φ := fun φ o ho =>
    Finset.le_sup' (fun o => g o φ) ho
  have hex : ∀ φ, ∃ o ∈ Finset.insertNone s, m φ = g o φ := fun φ =>
    Finset.exists_mem_eq_sup' ht fun o => g o φ
  have hgm : ∀ o, Measurable (g o) := by
    intro o
    cases o with
    | none => exact measurable_const
    | some j =>
      change Measurable fun φ => cos R / sin R * cos (φ - ψ j)
      fun_prop
  have hm : Measurable m := by
    have h := Finset.measurable_sup' ht (f := g) fun o _ => hgm o
    convert h using 1
    ext φ
    rw [Finset.sup'_apply]
  have hm0 : ∀ φ, 0 ≤ m φ := fun φ =>
    (mul_nonneg hcR hca).trans (hle φ none Finset.none_mem_insertNone)
  let C : E3 → Prop := fun v =>
    cos R / sin R * cos α * √(inner ℝ (b 0) v ^ 2 + inner ℝ (b 1) v ^ 2) < inner ℝ (b 2) v ∧
      ∀ j ∈ s, cos R * inner ℝ (e j) v < sin R * inner ℝ (b 2) v
  have hi : ∀ w : E3, Continuous fun v : E3 => inner ℝ w v := fun w => by fun_prop
  have hCo : IsOpen {v | C v} := by
    refine (isOpen_lt (continuous_const.mul (((hi _).pow 2).add ((hi _).pow 2)).sqrt)
      (hi _)).inter ?_
    have : {v : E3 | ∀ j ∈ s, cos R * inner ℝ (e j) v < sin R * inner ℝ (b 2) v} =
        ⋂ j ∈ s, {v : E3 | cos R * inner ℝ (e j) v < sin R * inner ℝ (b 2) v} := by
      ext v; simp
    change IsOpen {v : E3 | ∀ j ∈ s, cos R * inner ℝ (e j) v < sin R * inner ℝ (b 2) v}
    rw [this]
    exact isOpen_biInter_finset fun j _ =>
      isOpen_lt (continuous_const.mul (hi _)) (continuous_const.mul (hi _))
  have hpol : ∀ v φ ρ, 0 < ρ → (coords b v).1 = (ρ * cos φ, ρ * sin φ) →
      √(inner ℝ (b 0) v ^ 2 + inner ℝ (b 1) v ^ 2) = ρ ∧
        ∀ j ∈ s, inner ℝ (e j) v = ρ * cos (φ - ψ j) := by
    intro v φ ρ hρ hv
    rw [coords_eq] at hv
    obtain ⟨hv0, hv1⟩ := Prod.ext_iff.1 hv
    simp only at hv0 hv1
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hv0, hv1, show (ρ * cos φ) ^ 2 + (ρ * sin φ) ^ 2 = ρ ^ 2 by
        linear_combination ρ ^ 2 * sin_sq_add_cos_sq φ, Real.sqrt_sq hρ.le]
    · rw [inner_eq_coords b, hv0, hv1, (hψ j hj).1, (hψ j hj).2, hb, real_inner_comm,
        (he j hj).2, cos_sub]
      ring
  have hcone := toSphere_cone b C hCo.measurableSet (by
      intro v t ht
      simp only [C, inner_smul_right]
      refine and_congr ?_ (forall₂_congr fun j _ => ?_)
      · rw [show (t * inner ℝ (b 0) v) ^ 2 + (t * inner ℝ (b 1) v) ^ 2 =
          t ^ 2 * (inner ℝ (b 0) v ^ 2 + inner ℝ (b 1) v ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le, mul_left_comm, mul_lt_mul_iff_right₀ ht]
      · rw [mul_left_comm, mul_left_comm (sin R), mul_lt_mul_iff_right₀ ht])
    (Ioo (-π) π) measurableSet_Ioo subset_rfl m hm (fun φ _ => hm0 φ)
    (by
      intro v φ ρ hρ hφ hv hC
      refine ⟨hφ, ?_⟩
      obtain ⟨q1, q2⟩ := hpol v φ ρ hρ hv
      obtain ⟨o, ho, hmo⟩ := hex φ
      rw [hmo]
      have hz : (coords b v).2 = inner ℝ (b 2) v := by rw [coords_eq]
      rw [hz]
      cases o with
      | none => have := hC.1; rw [q1] at this; exact this.le
      | some j =>
        have hj : j ∈ s := by simpa using ho
        have := hC.2 j hj
        rw [q2 j hj] at this
        change cos R / sin R * cos (φ - ψ j) * ρ ≤ _
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hsR]
        linarith)
    (by
      intro v φ ρ hρ hφ hv hz
      obtain ⟨q1, q2⟩ := hpol v φ ρ hρ hv
      have hz' : (coords b v).2 = inner ℝ (b 2) v := by rw [coords_eq]
      rw [hz'] at hz
      have hz2 : ∀ o ∈ Finset.insertNone s, g o φ * ρ < inner ℝ (b 2) v := fun o ho =>
        (mul_le_mul_of_nonneg_right (hle φ o ho) hρ.le).trans_lt hz
      refine ⟨?_, fun j hj => ?_⟩
      · rw [q1]; exact hz2 none Finset.none_mem_insertNone
      · have := hz2 (some j) (by simpa using hj)
        change cos R / sin R * cos (φ - ψ j) * ρ < _ at this
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hsR] at this
        rw [q2 j hj]
        linarith)
  have hsub : {x : S2 | C x} ⊆ U := fun x hx => hU x fun j hj => by
    have := hx.2 j hj
    rwa [hb] at this
  refine le_trans ?_ (measure_mono hsub)
  rw [hcone]
  -- lower bound for the density
  set F := capDens (cos R / sin R * cos α) with hF
  let H : ℝ → ℝ := fun φ => F - ∑ j ∈ s, cutFn α R (φ - ψ j)
  have hcut : ∀ j, Continuous fun φ => cutFn α R (φ - ψ j) := fun j =>
    (continuous_cutFn α R).comp (by fun_prop)
  have hHc : Continuous H := continuous_const.sub (continuous_finsetSum _ fun j _ => hcut j)
  have hHle : ∀ φ, H φ ≤ capDens (m φ) := by
    intro φ
    obtain ⟨o, ho, hmo⟩ := hex φ
    rw [hmo]
    have hnn : ∀ j ∈ s, 0 ≤ cutFn α R (φ - ψ j) := fun j _ => le_max_left _ _
    cases o with
    | none =>
      change F - _ ≤ F
      linarith [Finset.sum_nonneg hnn]
    | some j =>
      have hj : j ∈ s := by simpa using ho
      have h2 := Finset.single_le_sum hnn hj
      have h3 : F - capDens (cos R / sin R * cos (φ - ψ j)) ≤ cutFn α R (φ - ψ j) :=
        le_max_right _ _
      change F - _ ≤ capDens (cos R / sin R * cos (φ - ψ j))
      linarith
  have hHint : ∫ φ in (-π)..π, H φ = 2 * π * F - s.card * (2 * α * F - 2 * triFn α R) := by
    rw [intervalIntegral.integral_sub (by simp)
      ((continuous_finsetSum _ fun j _ => hcut j).intervalIntegrable _ _),
      intervalIntegral.integral_const,
      intervalIntegral.integral_finsetSum fun j _ => (hcut j).intervalIntegrable _ _]
    simp only [integral_cutFn_sub, integral_cutFn h0 h1' hR hR', Finset.sum_const, nsmul_eq_mul,
      smul_eq_mul]
    ring
  have hK : 0 ≤ 2 * α * F - 2 * triFn α R := by
    rw [← integral_cutFn h0 h1' hR hR']
    exact intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun _ _ => le_max_left _ _
  have hfin : areaFn r R ≤ ∫ φ in (-π)..π, H φ := by
    rw [hHint, areaFn_eq_triFn, ← hα]
    have hc : (s.card : ℝ) ≤ 2 * r := by exact_mod_cast hs
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have h2 : 2 * (r : ℝ) * (2 * α) = 2 * π := by rw [hα]; field_simp
    have := mul_le_mul_of_nonneg_right hc hK
    have h4 : 2 * (r : ℝ) * (2 * α * F - 2 * triFn α R) = 2 * π * F - 4 * r * triFn α R := by
      linear_combination F * h2
    linarith
  calc ENNReal.ofReal (areaFn r R) ≤ ENNReal.ofReal (∫ φ in Ioo (-π) π, max (H φ) 0) := by
        apply ENNReal.ofReal_le_ofReal
        refine hfin.trans ?_
        rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]
        exact integral_mono (hHc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          ((hHc.max continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          fun φ => le_max_left _ _
    _ = ∫⁻ φ in Ioo (-π) π, ENNReal.ofReal (max (H φ) 0) :=
        ofReal_integral_eq_lintegral_ofReal
          ((hHc.max continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (Filter.Eventually.of_forall fun _ => le_max_right _ _)
    _ ≤ _ := by
        refine lintegral_mono fun φ => ENNReal.ofReal_le_ofReal ?_
        exact max_le (hHle φ) (capDens_nonneg _)

end PseudolineNOver3LowerBou
