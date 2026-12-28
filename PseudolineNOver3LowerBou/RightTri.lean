/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.TriArea
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `A_r(R)` as an area of right spherical triangles, for `r ≥ 2` and `0 < R ≤ π/2`
-/

public section

namespace PseudolineNOver3LowerBou

open Real MeasureTheory Set
open InnerProductGeometry (angle)

theorem exists_right_triangle {α R : ℝ} (h0 : 0 < α) (h1 : α < π / 2) (hR : 0 < R)
    (hR' : R ≤ π / 2) : ∃ a b c : S2, angle (a : E3) (b : E3) = R ∧ sphAngle a b c = α ∧
      sphAngle b a c = π / 2 := by
  have hs : 0 < sin R := sin_pos_of_pos_of_lt_pi hR (by linarith [pi_pos])
  have hsa : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hRsq := sin_sq_add_cos_sq R
  have hαsq := sin_sq_add_cos_sq α
  let f := EuclideanSpace.basisFun (Fin 3) ℝ
  have o00 : inner ℝ (f 0) (f 0) = (1 : ℝ) := by simp
  have o01 : inner ℝ (f 0) (f 1) = (0 : ℝ) := f.inner_eq_zero (by decide)
  have o02 : inner ℝ (f 0) (f 2) = (0 : ℝ) := f.inner_eq_zero (by decide)
  have o10 : inner ℝ (f 1) (f 0) = (0 : ℝ) := f.inner_eq_zero (by decide)
  have o11 : inner ℝ (f 1) (f 1) = (1 : ℝ) := by simp
  have o12 : inner ℝ (f 1) (f 2) = (0 : ℝ) := f.inner_eq_zero (by decide)
  have o20 : inner ℝ (f 2) (f 0) = (0 : ℝ) := f.inner_eq_zero (by decide)
  have o21 : inner ℝ (f 2) (f 1) = (0 : ℝ) := f.inner_eq_zero (by decide)
  have o22 : inner ℝ (f 2) (f 2) = (1 : ℝ) := by simp
  have key : ∀ x y z x' y' z' : ℝ, inner ℝ (x • f 0 + y • f 1 + z • f 2)
      (x' • f 0 + y' • f 1 + z' • f 2) = x * x' + y * y' + z * z' := by
    intro x y z x' y' z'
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      o00, o01, o02, o10, o11, o12, o20, o21, o22]
    ring
  have nrm : ∀ x y z : ℝ, x * x + y * y + z * z = 1 → ‖x • f 0 + y • f 1 + z • f 2‖ = 1 := by
    intro x y z h
    have := key x y z x y z
    rw [h, real_inner_self_eq_norm_sq] at this
    nlinarith [norm_nonneg (x • f 0 + y • f 1 + z • f 2)]
  set N := √(sin R ^ 2 + (cos α * cos R) ^ 2) with hN
  have hN0 : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hN2 : N ^ 2 = sin R ^ 2 + (cos α * cos R) ^ 2 := Real.sq_sqrt (by positivity)
  let a : S2 := ⟨(0 : ℝ) • f 0 + (0 : ℝ) • f 1 + (1 : ℝ) • f 2, by
    rw [mem_sphere_zero_iff_norm]; exact nrm _ _ _ (by norm_num)⟩
  let b : S2 := ⟨sin R • f 0 + (0 : ℝ) • f 1 + cos R • f 2, by
    rw [mem_sphere_zero_iff_norm]; exact nrm _ _ _ (by linarith)⟩
  let c : S2 := ⟨(cos α * sin R / N) • f 0 + (sin α * sin R / N) • f 1 +
    (cos α * cos R / N) • f 2, by
    rw [mem_sphere_zero_iff_norm]
    refine nrm _ _ _ ?_
    field_simp
    rw [hN2]
    linear_combination (sin R) ^ 2 * hαsq⟩
  have ha : (a : E3) = (0 : ℝ) • f 0 + (0 : ℝ) • f 1 + (1 : ℝ) • f 2 := rfl
  have hb : (b : E3) = sin R • f 0 + (0 : ℝ) • f 1 + cos R • f 2 := rfl
  have hc : (c : E3) = (cos α * sin R / N) • f 0 + (sin α * sin R / N) • f 1 +
    (cos α * cos R / N) • f 2 := rfl
  have hab : inner ℝ (a : E3) (b : E3) = cos R := by rw [ha, hb, key]; ring
  have hba : inner ℝ (b : E3) (a : E3) = cos R := by rw [ha, hb, key]; ring
  have hac : inner ℝ (a : E3) (c : E3) = cos α * cos R / N := by rw [ha, hc, key]; ring
  have hbc : inner ℝ (b : E3) (c : E3) = cos α / N := by
    rw [hb, hc, key]; field_simp; linear_combination cos α * hRsq
  refine ⟨a, b, c, ?_, ?_, ?_⟩
  · rw [InnerProductGeometry.angle, hab]
    simp only [norm_eq_of_mem_sphere, mul_one, div_one]
    exact arccos_cos hR.le (by linarith [pi_pos])
  · unfold sphAngle
    have e1 : (b : E3) - inner ℝ (a : E3) (b : E3) • (a : E3) = sin R • f 0 := by
      rw [hab, ha, hb]; module
    have e2 : (c : E3) - inner ℝ (a : E3) (c : E3) • (a : E3) =
        (sin R / N) • (cos α • f 0 + sin α • f 1 + (0 : ℝ) • f 2) := by
      rw [hac, ha, hc]
      match_scalars <;> ring
    rw [e1, e2, InnerProductGeometry.angle_smul_left_of_pos _ _ hs,
      InnerProductGeometry.angle_smul_right_of_pos _ _ (by positivity),
      InnerProductGeometry.angle, nrm _ _ _ (by linarith), f.orthonormal.1 0]
    have : inner ℝ (f 0) (cos α • f 0 + sin α • f 1 + (0 : ℝ) • f 2) = cos α := by
      simp only [inner_add_right, real_inner_smul_right, o00, o01, o02]; ring
    rw [this, mul_one, div_one]
    exact arccos_cos h0.le (by linarith [pi_pos])
  · unfold sphAngle
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, hba, hbc]
    have hbb : inner ℝ (b : E3) (b : E3) = 1 := by rw [real_inner_self_eq_norm_sq]; simp
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hab,
      hac, hbb, hbc]
    field_simp
    ring

/-- For `r ≥ 2` and `0 < R ≤ π/2` there are right spherical triangles with a leg `ab` of length
`R`, the angle `π/(2r)` at `a` between that leg and the hypotenuse `ac`, and the right angle at
`b`. The number `A_r(R)` is `4r` times the area of any such triangle. -/
theorem areaFn_eq_right_triangles (r : ℕ) (hr : 2 ≤ r) (R : ℝ) (hR : 0 < R) (hR' : R ≤ π / 2) :
    (∃ a b c : S2, InnerProductGeometry.angle (a : E3) (b : E3) = R ∧
      sphAngle a b c = π / (2 * r) ∧ sphAngle b a c = π / 2) ∧
    ∀ a b c : S2, InnerProductGeometry.angle (a : E3) (b : E3) = R →
      sphAngle a b c = π / (2 * r) → sphAngle b a c = π / 2 →
        areaFn r R = 4 * r * sphArea (sphTriangle a b c) := by
  obtain ⟨h0, h1⟩ := angle_bounds hr
  have h1' : π / (2 * r) < π / 2 := by linarith [pi_pos]
  refine ⟨exists_right_triangle h0 h1' hR hR', fun a b c hab ha hb => ?_⟩
  rw [sphArea_triangle h0 h1' hR hR' hab ha hb, areaFn_eq_triFn]

end PseudolineNOver3LowerBou
