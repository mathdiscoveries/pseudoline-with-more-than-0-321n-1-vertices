/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The area function `A_r` is strictly increasing on `[0, π/2]` for `r ≥ 2`
-/

public section

namespace PseudolineNOver3LowerBou

open Real

/-- `a_α(R) = α - arcsin (cos R sin α)`. For `0 < α < π/2` and `0 < R ≤ π/2` it is the area of a
right spherical triangle with a leg of length `R` and the angle `α` between that leg and the
hypotenuse. -/
@[expose] noncomputable def triFn (α R : ℝ) : ℝ := α - arcsin (cos R * sin α)

theorem areaFn_eq_triFn (r : ℕ) (R : ℝ) : areaFn r R = 4 * r * triFn (π / (2 * r)) R := rfl

theorem angle_bounds {r : ℕ} (hr : 2 ≤ r) : 0 < π / (2 * r) ∧ π / (2 * r) ≤ π / 4 := by
  have h : (2 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨by positivity, ?_⟩
  exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)

theorem triFn_strictMonoOn {α : ℝ} (h0 : 0 < α) (h1 : α < π) :
    StrictMonoOn (triFn α) (Set.Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 h1
  have hc : cos y < cos x :=
    strictAntiOn_cos ⟨hx.1, by linarith [hx.2, pi_pos]⟩ ⟨hy.1, by linarith [hy.2, pi_pos]⟩ hxy
  have hy0 : 0 ≤ cos y := cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, pi_pos], hy.2⟩
  have hx0 : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩
  have hm : cos y * sin α < cos x * sin α := mul_lt_mul_of_pos_right hc hs
  have hx1 : cos x * sin α ≤ 1 := by
    nlinarith [cos_le_one x, sin_le_one α]
  have := strictMonoOn_arcsin
    ⟨by linarith [mul_nonneg hy0 hs.le], by linarith⟩
    ⟨by linarith [mul_nonneg hx0 hs.le], hx1⟩ hm
  simp only [triFn]
  linarith

/-- For an integer `r ≥ 2` the function `A_r` is strictly increasing on `[0, π/2]`, with
`A_r(0) = 0` and `A_r(π/2) = 2π`. -/
theorem areaFn_increasing (r : ℕ) (hr : 2 ≤ r) :
    areaFn r 0 = 0 ∧ areaFn r (π / 2) = 2 * π ∧ StrictMonoOn (areaFn r) (Set.Icc 0 (π / 2)) := by
  obtain ⟨h0, h1⟩ := angle_bounds hr
  have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  refine ⟨?_, ?_, ?_⟩
  · unfold areaFn
    rw [cos_zero, one_mul, arcsin_sin (by linarith) (by linarith [pi_pos]), sub_self, mul_zero]
  · unfold areaFn
    rw [cos_pi_div_two, zero_mul, arcsin_zero, sub_zero]
    field_simp
    ring
  · intro x hx y hy hxy
    rw [areaFn_eq_triFn, areaFn_eq_triFn]
    exact mul_lt_mul_of_pos_left
      (triFn_strictMonoOn h0 (by linarith [pi_pos]) hx hy hxy) (by positivity)

end PseudolineNOver3LowerBou
