/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.AreaFn
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimates for the long pseudoline

* `gain_le`: for real `n ≥ 20` and natural `r` with `2 ≤ r ≤ 0.249 n + 1/2`, an upper bound for
  `r R - (n / 8) A_r(R)` that is the same for all `R` in `[0, π/2]`.
* `cot_add_pow_le`: for natural `r` with `2 ≤ r ≤ M` and for `θ ≥ 0`, the bound of
  `r cot (π / (2 r)) + θ r ^ 4` by a quadratic polynomial in `r` with a correction at `r = 2`.
* `final_lt`: the polynomial inequality that ends the proof.
-/

public section

namespace PseudolineNOver3LowerBou

open Real

/-! ### The derivative of the area function -/

theorem hasDerivAt_triFn {α : ℝ} (h0 : 0 < α) (h1 : α ≤ π / 4) (R : ℝ) :
    HasDerivAt (triFn α) (sin R * sin α / √(1 - (cos R * sin α) ^ 2)) R := by
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hs1 : sin α < 1 := by
    have h2 := sin_lt_sin_of_lt_of_le_pi_div_two (x := α) (y := π / 2) (by linarith [pi_pos])
      le_rfl (by linarith [pi_pos])
    rwa [sin_pi_div_two] at h2
  have hlt : |cos R * sin α| < 1 := by
    rw [abs_mul, abs_of_pos hs]
    calc |cos R| * sin α ≤ 1 * sin α := mul_le_mul_of_nonneg_right (abs_cos_le_one R) hs.le
      _ < 1 := by rwa [one_mul]
  rw [abs_lt] at hlt
  have h2 : HasDerivAt (fun R => cos R * sin α) (-sin R * sin α) R :=
    (hasDerivAt_cos R).mul_const _
  have h3 := (hasDerivAt_arcsin (x := cos R * sin α) (by linarith [hlt.1]) (by linarith [hlt.2]))
  have h4 := (h3.comp R h2).const_sub α
  have h5 : sin R * sin α / √(1 - (cos R * sin α) ^ 2) =
      -(1 / √(1 - (cos R * sin α) ^ 2) * (-sin R * sin α)) := by ring
  rw [h5]
  exact h4

/-- A function with nonnegative derivative on an interval increases from one end to the other. -/
theorem le_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : ∀ x, a ≤ x → x ≤ b → 0 ≤ f' x) : f a ≤ f b := by
  have := monotoneOn_of_deriv_nonneg (convex_Icc a b) (f := f)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hf x).deriv]
      exact h0 x hx.1.le hx.2.le)
  exact this (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab

/-- Young's inequality for the area function of one triangle. -/
theorem young_triFn {α Q y ρ R : ℝ} (h0 : 0 < α) (h1 : α ≤ π / 4) (hQ : 0 < Q) (hy : 0 ≤ y)
    (hy1 : y < 1) (hQy : Q ^ 2 * (1 - y ^ 2) * sin α ^ 2 = cos α ^ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ π / 2) (hρ : sin ρ = Q * y) (hR0 : 0 ≤ R) (hR1 : R ≤ π / 2) :
    y * R - triFn α R ≤ (ρ * sin ρ - 1 + cos ρ) / Q := by
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hsq := sin_sq_add_cos_sq α
  have hD : ∀ x, 0 < 1 - (cos x * sin α) ^ 2 := by
    intro x
    have h2 : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have h3 := sin_sq_add_cos_sq x
    have h4 : 1 - (cos x * sin α) ^ 2 = cos α ^ 2 + sin x ^ 2 * sin α ^ 2 := by
      linear_combination (-1 : ℝ) * hsq - sin α ^ 2 * h3
    rw [h4]
    positivity
  have hDe : ∀ x, 1 - (cos x * sin α) ^ 2 = cos α ^ 2 + sin x ^ 2 * sin α ^ 2 := by
    intro x
    linear_combination (-1 : ℝ) * hsq - sin α ^ 2 * sin_sq_add_cos_sq x
  have hmono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ π / 2 → sin u ≤ sin v := fun h2 h3 h4 =>
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h4 h3
  have hnn : ∀ {u : ℝ}, 0 ≤ u → u ≤ π / 2 → 0 ≤ sin u := fun h2 h3 =>
    sin_nonneg_of_nonneg_of_le_pi h2 (by linarith [pi_pos])
  have hval : (1 - cos ρ) / Q - y * ρ = -((ρ * sin ρ - 1 + cos ρ) / Q) := by
    rw [hρ]
    field_simp
    ring
  have ht0 : triFn α 0 = 0 := by
    simp only [triFn]
    rw [cos_zero, one_mul, arcsin_sin (by linarith) (by linarith [pi_pos]), sub_self]
  -- the first range
  have key1 : ∀ x, 0 ≤ x → x ≤ ρ → (1 - cos x) / Q ≤ triFn α x := by
    intro x hx0 hx1
    have := le_of_deriv_nonneg (f := fun x => triFn α x - (1 - cos x) / Q)
      (f' := fun x => sin x * sin α / √(1 - (cos x * sin α) ^ 2) - (0 - -sin x) / Q) hx0
      (fun x => (hasDerivAt_triFn h0 h1 x).sub
        (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_cos x)).div_const Q)) (fun z hz0 hz1 => ?_)
    · simp only [ht0, cos_zero, sub_self, zero_div] at this
      linarith
    · have hz2 : 0 ≤ sin z := hnn hz0 (by linarith)
      have hz3 : sin z ≤ Q * y := hρ ▸ hmono hz0 (by linarith) hρ1
      have h5 : √(1 - (cos z * sin α) ^ 2) ≤ Q * sin α := by
        rw [sqrt_le_left (by positivity), hDe]
        have h6 : sin z ^ 2 ≤ (Q * y) ^ 2 := pow_le_pow_left₀ hz2 hz3 2
        have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg (sin α))
        linarith
      rw [sub_nonneg, zero_sub, neg_neg, div_le_div_iff₀ hQ (sqrt_pos.2 (hD z)), mul_assoc,
        mul_comm (sin α) Q]
      exact mul_le_mul_of_nonneg_left h5 hz2
  rcases le_total R ρ with hRρ | hRρ
  · have h2 := key1 R hR0 hRρ
    have := le_of_deriv_nonneg (f := fun x => y * x - (1 - cos x) / Q)
      (f' := fun x => y * 1 - (0 - -sin x) / Q) hRρ
      (fun x => ((hasDerivAt_id' x).const_mul y).sub
        (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_cos x)).div_const Q)) (fun z hz0 hz1 => ?_)
    · linarith
    · have hz3 : sin z ≤ Q * y := hρ ▸ hmono (by linarith) (by linarith) hρ1
      rw [mul_one, zero_sub, neg_neg, sub_nonneg, div_le_iff₀ hQ]
      linarith
  · have h2 := key1 ρ hρ0 le_rfl
    have := le_of_deriv_nonneg (f := fun x => triFn α x - y * x)
      (f' := fun x => sin x * sin α / √(1 - (cos x * sin α) ^ 2) - y * 1) hRρ
      (fun x => (hasDerivAt_triFn h0 h1 x).sub ((hasDerivAt_id' x).const_mul y))
      (fun z hz0 hz1 => ?_)
    · linarith
    · have hz2 : 0 ≤ sin z := hnn (by linarith) (by linarith)
      have hz3 : Q * y ≤ sin z := hρ ▸ hmono hρ0 hz0 (by linarith)
      rw [mul_one, sub_nonneg, le_div_iff₀ (sqrt_pos.2 (hD z))]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, sq_sqrt (hD z).le, hDe]
      have h6 : (Q * y) ^ 2 ≤ sin z ^ 2 := pow_le_pow_left₀ (by positivity) hz3 2
      have h8 : 0 ≤ (1 - y ^ 2) * sin α ^ 2 := by
        have : y ^ 2 ≤ 1 := pow_le_one₀ hy hy1.le
        exact mul_nonneg (by linarith) (sq_nonneg _)
      have h7 := mul_le_mul_of_nonneg_right h6 h8
      have h9 : (Q * y) ^ 2 * ((1 - y ^ 2) * sin α ^ 2) = y ^ 2 * cos α ^ 2 := by
        rw [← hQy]; ring
      rw [h9] at h7
      linarith

/-! ### A bound for `ρ sin ρ - 1 + cos ρ` -/

theorem angle_le_poly {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ π / 2) (h2 : sin ρ ^ 2 ≤ 0.1231) :
    ρ ≤ sin ρ + sin ρ ^ 3 / 6 + 0.084 * sin ρ ^ 5 := by
  have := le_of_deriv_nonneg (f := fun x => sin x + sin x ^ 3 / 6 + 0.084 * sin x ^ 5 - x)
    (f' := fun x => cos x + (3 : ℕ) * sin x ^ 2 * cos x / 6 +
      0.084 * ((5 : ℕ) * sin x ^ 4 * cos x) - 1) h0
    (fun x => (((hasDerivAt_sin x).add ((HasDerivAt.fun_pow (hasDerivAt_sin x) 3).div_const 6)).add
      ((HasDerivAt.fun_pow (hasDerivAt_sin x) 5).const_mul 0.084)).sub (hasDerivAt_id' x))
    (fun z hz0 hz1 => ?_)
  · simp only [sin_zero] at this
    norm_num at this ⊢
    linarith
  · have hz2 : 0 ≤ sin z := sin_nonneg_of_nonneg_of_le_pi hz0 (by linarith [pi_pos])
    have hz3 : sin z ≤ sin ρ :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1 hz1
    have hz4 : sin z ^ 2 ≤ 0.1231 := (pow_le_pow_left₀ hz2 hz3 2).trans h2
    have hc : 0 ≤ cos z := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
    have hsc := sin_sq_add_cos_sq z
    set u := sin z ^ 2 with hu
    have hu0 : 0 ≤ u := sq_nonneg _
    have h3 : 1 ≤ cos z * (1 + u / 2 + 0.42 * u ^ 2) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, show cos z ^ 2 = 1 - u by linarith]
      have h4 : (1 - u) * (1 + u / 2 + 0.42 * u ^ 2) ^ 2 - 1 =
          u ^ 2 * (0.09 - 0.67 * u - 0.2436 * u ^ 2 - 0.1764 * u ^ 3) := by ring
      have h5 : u ^ 2 ≤ 0.1231 ^ 2 := pow_le_pow_left₀ hu0 hz4 2
      have h6 : u ^ 3 ≤ 0.1231 ^ 3 := pow_le_pow_left₀ hu0 hz4 3
      have h7 : 0 ≤ 0.09 - 0.67 * u - 0.2436 * u ^ 2 - 0.1764 * u ^ 3 := by
        norm_num at h5 h6 ⊢
        linarith
      have h8 := mul_nonneg (sq_nonneg u) h7
      linarith
    have h4 : sin z ^ 4 = u ^ 2 := by rw [hu]; ring
    rw [h4]
    push_cast
    linarith

theorem psi_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ π / 2) (h2 : sin ρ ^ 2 ≤ 0.1231) :
    ρ * sin ρ - 1 + cos ρ ≤ sin ρ ^ 2 / 2 + 0.0434 * sin ρ ^ 4 := by
  have := le_of_deriv_nonneg
    (f := fun x => sin x ^ 2 / 2 + sin x ^ 4 / 24 + 0.014 * sin x ^ 6 - x * sin x - cos x)
    (f' := fun x => (2 : ℕ) * sin x ^ 1 * cos x / 2 + (4 : ℕ) * sin x ^ 3 * cos x / 24 +
      0.014 * ((6 : ℕ) * sin x ^ 5 * cos x) - (1 * sin x + x * cos x) - -sin x) h0
    (fun x => (((((HasDerivAt.fun_pow (hasDerivAt_sin x) 2).div_const 2).add
      ((HasDerivAt.fun_pow (hasDerivAt_sin x) 4).div_const 24)).add
      ((HasDerivAt.fun_pow (hasDerivAt_sin x) 6).const_mul 0.014)).sub
      ((hasDerivAt_id' x).mul (hasDerivAt_sin x))).sub (hasDerivAt_cos x)) (fun z hz0 hz1 => ?_)
  · simp only [sin_zero, cos_zero] at this
    have h3 : sin ρ ^ 6 ≤ 0.1231 * sin ρ ^ 4 := by
      have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ sin ρ ^ 4 by positivity)
      calc sin ρ ^ 6 = sin ρ ^ 2 * sin ρ ^ 4 := by ring
        _ ≤ _ := h4
    have h4 : 0 ≤ sin ρ ^ 4 := by positivity
    norm_num at this h3 ⊢
    linarith
  · have hz2 : 0 ≤ sin z := sin_nonneg_of_nonneg_of_le_pi hz0 (by linarith [pi_pos])
    have hz3 : sin z ≤ sin ρ :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1 hz1
    have hz4 : sin z ^ 2 ≤ 0.1231 := (pow_le_pow_left₀ hz2 hz3 2).trans h2
    have hc : 0 ≤ cos z := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
    have h3 := mul_le_mul_of_nonneg_right (angle_le_poly hz0 (by linarith) hz4) hc
    push_cast
    linarith

/-! ### The gain of one vertex -/

theorem cot_le {x : ℝ} (h0 : 0 < x) (h1 : x < π / 2) : cos x / sin x ≤ 1 / x := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have h2 := le_tan h0.le h1
  rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at h2
  rw [div_le_div_iff₀ hs h0]
  linarith

theorem cot_le' {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : cos x / sin x ≤ 1 / x - x / 3 := by
  have hpi := pi_gt_three
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have := le_of_deriv_nonneg (f := fun x => (1 - x ^ 2 / 3) * sin x - x * cos x)
    (f' := fun x => (0 - (2 : ℕ) * x ^ 1 * 1 / 3) * sin x + (1 - x ^ 2 / 3) * cos x -
      (1 * cos x + x * -sin x)) h0.le
    (fun x => (((hasDerivAt_const x (1 : ℝ)).sub
      ((HasDerivAt.fun_pow (hasDerivAt_id' x) 2).div_const 3)).mul
      (hasDerivAt_sin x)).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x))) (fun z hz0 hz1 => ?_)
  · simp only [sin_zero, mul_zero, zero_mul, sub_zero] at this
    rw [div_le_iff₀ hs]
    have h3 : (1 / x - x / 3) * sin x = (1 - x ^ 2 / 3) * sin x / x := by field_simp
    rw [h3, le_div_iff₀ h0]
    linarith
  · have hc : 0 < cos z := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h2 := le_tan hz0 (by linarith)
    rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at h2
    have h3 : 0 ≤ z / 3 * (sin z - z * cos z) := mul_nonneg (by linarith) (by linarith)
    push_cast
    linarith

/-- The number `r cot (π / (2 r))`. -/
@[expose] noncomputable def cotFn (r : ℕ) : ℝ := r * (cos (π / (2 * r)) / sin (π / (2 * r)))

/-- An upper bound for `r R - (n / 8) A_r(R)` that does not depend on `R`. -/
theorem gain_le {n : ℝ} (hn : 20 ≤ n) {l : ℝ} (hl : 0 < l) (hl2 : l ^ 2 * (1 - (2 / n) ^ 2) = 1)
    {r : ℕ} (hr : 2 ≤ r) (hrn : (r : ℝ) ≤ 0.249 * n + 1 / 2) {R : ℝ} (hR0 : 0 ≤ R)
    (hR1 : R ≤ π / 2) :
    r * R - n / 8 * areaFn r R ≤ l / n * (cotFn r + 0.0906 / n ^ 2 * (r : ℝ) ^ 4) := by
  obtain ⟨ha0, ha1⟩ := angle_bounds hr
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hpi := pi_gt_d4
  set α := π / (2 * r) with hα
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set k := cos α / sin α with hk
  have hk0 : 0 < k := div_pos hc hs
  have hk1 : k ≤ 2 * r / π := by
    have := cot_le ha0 (by linarith)
    rwa [show 1 / α = 2 * r / π by rw [hα]; field_simp] at this
  set y := 2 / n with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 / 10 := by rw [hy, div_le_iff₀ hn0]; linarith
  have hl3 : l ^ 2 ≤ 1 / 0.99 := by
    rw [le_div_iff₀ (by norm_num)]
    have h2 : y ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ hy0.le hy1 2
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg l)
    norm_num at h3 ⊢
    linarith
  set Q := l * k with hQ
  have hQ0 : 0 < Q := mul_pos hl hk0
  have hky : k * y ≤ 4 * 0.274 / π := by
    have h2 : k * y ≤ 2 * r / π * y := mul_le_mul_of_nonneg_right hk1 hy0.le
    refine h2.trans ?_
    rw [hy, div_mul_div_comm, div_le_div_iff₀ (by positivity) pi_pos]
    have h3 : (r : ℝ) ≤ 0.274 * n := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 pi_pos.le
    linarith
  have hQy2 : (Q * y) ^ 2 ≤ 0.1231 := by
    have h2 : (k * y) ^ 2 ≤ (4 * 0.274 / π) ^ 2 := pow_le_pow_left₀ (by positivity) hky 2
    have h3 : (4 * 0.274 / π) ^ 2 ≤ 0.12172 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (by norm_num) hpi.le 2
      norm_num at this ⊢
      linarith
    have h4 : l ^ 2 * (k * y) ^ 2 ≤ 1 / 0.99 * 0.12172 :=
      mul_le_mul hl3 (h2.trans h3) (sq_nonneg _) (by norm_num)
    calc (Q * y) ^ 2 = l ^ 2 * (k * y) ^ 2 := by rw [hQ]; ring
      _ ≤ _ := h4
      _ ≤ _ := by norm_num
  have hQy0 : 0 ≤ Q * y := by positivity
  have hQy1 : Q * y ≤ 1 := by
    by_contra! h
    have := one_lt_pow₀ h (n := 2) (by norm_num)
    linarith
  have hρs : sin (arcsin (Q * y)) = Q * y := sin_arcsin (by linarith) hQy1
  have hρ0 : 0 ≤ arcsin (Q * y) := arcsin_nonneg.2 hQy0
  have hρ1 : arcsin (Q * y) ≤ π / 2 := arcsin_le_pi_div_two _
  have key := young_triFn (y := y) (Q := Q) ha0 ha1 hQ0 hy0.le (by linarith) (by
    have h2 : k * sin α = cos α := by rw [hk]; field_simp
    calc Q ^ 2 * (1 - y ^ 2) * sin α ^ 2 = l ^ 2 * (1 - y ^ 2) * (k * sin α) ^ 2 := by
          rw [hQ]; ring
      _ = _ := by rw [hl2, h2, one_mul]) hρ0 hρ1 hρs hR0 hR1
  have h5 := div_le_div_of_nonneg_right (psi_le hρ0 hρ1 (by rwa [hρs])) hQ0.le
  rw [hρs] at key h5
  have h6 : ((Q * y) ^ 2 / 2 + 0.0434 * (Q * y) ^ 4) / Q =
      Q * y ^ 2 / 2 + 0.0434 * Q ^ 3 * y ^ 4 := by
    field_simp
  rw [h6] at h5
  have h7 := mul_le_mul_of_nonneg_left (key.trans h5) (show 0 ≤ n * r / 2 by positivity)
  have h8 : n * r / 2 * (y * R - triFn α R) = r * R - n / 8 * areaFn r R := by
    rw [areaFn_eq_triFn, ← hα, hy]
    field_simp
    ring
  rw [h8] at h7
  refine h7.trans ?_
  have h9 : n * r / 2 * (Q * y ^ 2 / 2 + 0.0434 * Q ^ 3 * y ^ 4) =
      l / n * (cotFn r + 0.3472 * l ^ 2 * k ^ 3 * r / n ^ 2) := by
    rw [cotFn, ← hα, ← hk, hy, hQ]
    field_simp
    ring
  rw [h9]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h10 : k ^ 3 ≤ (2 * r / π) ^ 3 := pow_le_pow_left₀ hk0.le hk1 3
  have h11 : l ^ 2 * k ^ 3 ≤ 1 / 0.99 * (2 * r / π) ^ 3 :=
    mul_le_mul hl3 h10 (by positivity) (by norm_num)
  have h12 : 1 / 0.99 * (2 * r / π) ^ 3 * (0.3472 * r) ≤ 0.0906 * (r : ℝ) ^ 4 := by
    have h13 : 1 / 0.99 * (2 * r / π) ^ 3 * (0.3472 * r) =
        (1 / 0.99 * 8 * 0.3472) * (r : ℝ) ^ 4 / π ^ 3 := by
      rw [div_pow, mul_pow]
      ring
    rw [h13, div_le_iff₀ (by positivity)]
    have h14 := pow_le_pow_left₀ (by norm_num) hpi.le 3
    have h15 : 1 / 0.99 * 8 * 0.3472 ≤ 0.0906 * π ^ 3 := by
      norm_num at h14 ⊢
      linarith
    have h16 := mul_le_mul_of_nonneg_right h15 (show 0 ≤ (r : ℝ) ^ 4 by positivity)
    linarith
  have h17 := mul_le_mul_of_nonneg_right h11 (show 0 ≤ 0.3472 * (r : ℝ) by positivity)
  linarith

/-! ### The pointwise bound -/

theorem cotFn_le {r : ℕ} (hr : 2 ≤ r) :
    cotFn r ≤ 0.6366198 * (r * (r - 1)) + 0.4588114 * r + 0.1822 * (r - 3) -
      if r = 2 then 0.0086 else 0 := by
  have hp1 := pi_gt_d6
  have hp2 := pi_lt_d6
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h20 := sqrt_nonneg 2
  have h30 := sqrt_nonneg 3
  have h2' : √2 ≤ 1.4142136 := by
    rw [sqrt_le_left (by norm_num)]; norm_num
  have h3' : √3 ≤ 1.7320509 := by
    rw [sqrt_le_left (by norm_num)]; norm_num
  rcases Nat.lt_or_ge r 6 with h6 | h6
  · interval_cases r
    · have : cotFn 2 = 2 := by
        rw [cotFn, show π / (2 * ((2 : ℕ) : ℝ)) = π / 4 by push_cast; ring, cos_pi_div_four,
          sin_pi_div_four, div_self (by positivity)]
        norm_num
      rw [this]
      norm_num
    · have : cotFn 3 = 3 * √3 := by
        rw [cotFn, show π / (2 * ((3 : ℕ) : ℝ)) = π / 6 by push_cast; ring, cos_pi_div_six,
          sin_pi_div_six]
        push_cast
        ring
      rw [this]
      norm_num at h3' ⊢
      linarith
    · have h4 : cos (π / 8) / sin (π / 8) = 1 + √2 := by
        have hs : 0 < sin (π / 8) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
        rw [div_eq_iff hs.ne']
        have e1 : cos (π / 4) = 1 - 2 * sin (π / 8) ^ 2 := by
          have e3 := cos_two_mul (π / 8)
          have e4 := sin_sq_add_cos_sq (π / 8)
          rw [show π / 4 = 2 * (π / 8) by ring]
          linarith
        have e2 : sin (π / 4) = 2 * sin (π / 8) * cos (π / 8) := by
          rw [← sin_two_mul]; congr 1; ring
        rw [cos_pi_div_four] at e1
        rw [sin_pi_div_four] at e2
        have h5 : 0 < 2 * sin (π / 8) := by linarith
        refine mul_left_cancel₀ h5.ne' ?_
        linear_combination -e2 - (1 + √2) * e1 + h2 / 2
      have : cotFn 4 = 4 * (1 + √2) := by
        rw [cotFn, show π / (2 * ((4 : ℕ) : ℝ)) = π / 8 by push_cast; ring, h4]
        norm_num
      rw [this]
      norm_num at h2' ⊢
      linarith
    · have hs : 0 < sin (π / 10) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
      have hc : 0 < cos (π / 10) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have h4 : cos (π / 10) / sin (π / 10) ≤ 3.0777 := by
        rw [div_le_iff₀ hs]
        refine le_of_sq_le_sq ?_ (by positivity)
        have e1 : cos (π / 5) = 2 * cos (π / 10) ^ 2 - 1 := by
          rw [← cos_two_mul]; congr 1; ring
        rw [cos_pi_div_five] at e1
        have e2 := sin_sq_add_cos_sq (π / 10)
        have h5 : √5 ≤ 2.23606798 := by
          rw [sqrt_le_left (by norm_num)]; norm_num
        rw [mul_pow, show sin (π / 10) ^ 2 = 1 - cos (π / 10) ^ 2 by linarith]
        norm_num at h5 ⊢
        linarith
      rw [cotFn, show π / (2 * ((5 : ℕ) : ℝ)) = π / 10 by push_cast; ring]
      norm_num at h4 ⊢
      linarith
  · have hr6 : (6 : ℝ) ≤ r := by exact_mod_cast h6
    have hr0 : (0 : ℝ) < r := by linarith
    have hx0 : 0 < π / (2 * r) := by positivity
    have hx1 : π / (2 * r) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h4 := mul_le_mul_of_nonneg_left (cot_le' hx0 hx1) hr0.le
    have h5 : (r : ℝ) * (1 / (π / (2 * r)) - π / (2 * r) / 3) = 2 / π * r ^ 2 - π / 6 := by
      field_simp
      ring
    rw [h5] at h4
    have h7 : 2 / π ≤ 0.6366198 := by
      have hp3 := pi_gt_d20
      rw [div_le_iff₀ pi_pos]; norm_num at hp3 ⊢; linarith
    have h8 := mul_le_mul_of_nonneg_right h7 (sq_nonneg (r : ℝ))
    rw [ite_eq_right (by omega)]
    rw [cotFn]
    norm_num at hp1 h8 ⊢
    linarith

/-- The pointwise bound (11) of the written proof, with decimal constants: a quadratic polynomial in
`r` with a correction at `r = 2`. The correction brings in the number of double points. -/
theorem cot_add_pow_le {r : ℕ} (hr : 2 ≤ r) {M θ ε : ℝ} (hM : (r : ℝ) ≤ M) (hθ : 0 ≤ θ)
    (hε : ε = θ * (M ^ 2 + 7 * M + 37)) :
    cotFn r + θ * (r : ℝ) ^ 4 ≤ (0.6366198 + ε) * (r * (r - 1)) +
      (0.4588114 - 2 * ε + 27 * θ) * r + (0.1822 - 4 * ε + 148 * θ) * (r - 3) -
      (0.0086 + 2 * ε - 110 * θ) * if r = 2 then 1 else 0 := by
  have h1 := cotFn_le hr
  by_cases h2 : r = 2
  · subst h2
    norm_num at h1 ⊢
    linarith
  · rw [ite_eq_right h2] at h1 ⊢
    have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast (by omega : 3 ≤ r)
    have h3 : (0 : ℝ) ≤ (r - 3) * (r - 4) := by
      rcases Nat.lt_or_ge r 4 with h | h
      · have : r = 3 := by omega
        subst this; norm_num
      · have h4 : (4 : ℝ) ≤ r := by exact_mod_cast h
        exact mul_nonneg (by linarith) (by linarith)
    have h4 : (r : ℝ) ^ 2 + 7 * r + 37 ≤ M ^ 2 + 7 * M + 37 := by
      have := pow_le_pow_left₀ (by linarith) hM 2
      linarith
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hθ) h3
    rw [← hε] at h5
    have h6 : θ * (r : ℝ) ^ 4 = θ * (r ^ 2 + 7 * r + 37) * ((r - 3) * (r - 4)) + 27 * θ * r +
        148 * θ * (r - 3) := by ring
    rw [h6]
    linarith

/-! ### The final inequality -/

/-- The polynomial inequality behind the constant `0.321`. -/
theorem final_lt {m h ε : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 20) (hm0 : 0 ≤ m)
    (hm1 : m ≤ 0.249 + h / 2) (hε : ε = 0.0906 * (m ^ 2 + 7 * m * h + 37 * h ^ 2)) :
    0.6366198 * (1 - h) + 0.4588114 * (0.321 + h) + ε * (0.358 - 3 * h + 12 * h ^ 2) +
      27 * 0.0906 * h ^ 2 * (0.321 + h) - 3 * 0.1822 * h ^ 2 - 444 * 0.0906 * h ^ 4 -
      (0.0086 + 2 * ε - 110 * 0.0906 * h ^ 2) * (m * (0.358 + h - m)) <
      0.785398 * (1 - 2 * h ^ 2 - 3 * h ^ 4) := by
  let f : ℝ → ℝ := fun m => 0.6366198 * (1 - h) + 0.4588114 * (0.321 + h) +
    27 * 0.0906 * h ^ 2 * (0.321 + h) + 27.5 * 0.0906 * h ^ 2 * (0.358 + h) ^ 2 -
    444 * 0.0906 * h ^ 4 - 3 * 0.1822 * h ^ 2 - 0.0086 * (m * (0.358 + h - m)) +
    0.0906 * (m ^ 2 + 7 * m * h + 37 * h ^ 2) *
      (0.358 - 3 * h + 12 * h ^ 2 - 2 * (m * (0.358 + h - m))) -
    0.785398 * (1 - 2 * h ^ 2 - 3 * h ^ 4)
  have hfm : f m < 0 := by
    have h2 : h ^ 2 ≤ h / 20 := by nlinarith
    have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
    have hh3 : 0 ≤ h ^ 3 := by positivity
    have hh4 : 0 ≤ h ^ 4 := by positivity
    have hh5 : 0 ≤ h ^ 5 := by positivity
    have h3 : h ^ 3 ≤ h ^ 2 / 20 := by nlinarith
    have h4 : h ^ 4 ≤ h ^ 3 / 20 := by nlinarith
    have f0 : f 0 < 0 := by
      simp only [f]
      norm_num
      ring_nf
      linarith
    have f1 : f (0.249 + h / 2) < 0 := by
      simp only [f]
      norm_num
      ring_nf
      linarith
    set m₁ := 0.249 + h / 2 with hm₁
    have hm₁0 : 0 < m₁ := by rw [hm₁]; linarith
    have hq : 0 ≤ 0.0906 * (2 * (m ^ 2 + m * m₁ + m₁ ^ 2) + (-0.716 + 12 * h) * (m + m₁) +
        (0.358 - 8.012 * h + 72 * h ^ 2)) + 0.0086 := by
      rw [hm₁]
      nlinarith [sq_nonneg (m - 0.05), sq_nonneg (m - 0.05 + 3 * h), sq_nonneg (h - 1 / 20),
        mul_nonneg h0 hm0]
    have hid : m₁ * f m = (m₁ - m) * f 0 + m * f m₁ + m₁ * (m * (m - m₁)) *
        (0.0906 * (2 * (m ^ 2 + m * m₁ + m₁ ^ 2) + (-0.716 + 12 * h) * (m + m₁) +
        (0.358 - 8.012 * h + 72 * h ^ 2)) + 0.0086) := by
      simp only [f]
      ring
    have h4 : m₁ * (m * (m - m₁)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hm₁0.le
        (mul_nonpos_of_nonneg_of_nonpos hm0 (by linarith))
    have h5 := mul_nonpos_of_nonpos_of_nonneg h4 hq
    have h6 : (m₁ - m) * f 0 + m * f m₁ < 0 := by
      rcases hm0.eq_or_lt with h7 | h7
      · rw [← h7]
        have := mul_neg_of_pos_of_neg hm₁0 f0
        linarith
      · have h8 := mul_neg_of_pos_of_neg h7 f1
        have h9 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m₁ - m by linarith) f0.le
        linarith
    by_contra! h7
    have := mul_nonneg hm₁0.le h7
    linarith
  have h5 : m * (0.358 + h - m) ≤ (0.358 + h) ^ 2 / 4 := by
    linarith [sq_nonneg (m - (0.358 + h) / 2)]
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 110 * 0.0906 * h ^ 2 by positivity)
  simp only [f] at hfm
  rw [hε]
  linarith

end PseudolineNOver3LowerBou
