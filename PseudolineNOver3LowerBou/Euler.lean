/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Polytope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The number of edges of a convex polyhedron

`ConvexGraph.card_adj_le`: a convex polyhedron with `V` vertices has at most `3V - 6` edges. The
faces are found through their supporting planes, and a generic linear function counts them.
-/

public section

namespace PseudolineNOver3LowerBou

open Set Filter Topology

/-! ## Cross products -/

theorem inner_E3 (a b : E3) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The cross product. -/
@[expose] noncomputable def crs (u v : E3) : E3 :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- The determinant of three vectors. -/
@[expose] def dt (u v w : E3) : ℝ :=
  (u 1 * v 2 - u 2 * v 1) * w 0 + (u 2 * v 0 - u 0 * v 2) * w 1 + (u 0 * v 1 - u 1 * v 0) * w 2

theorem inner_crs (u v w : E3) : inner ℝ (crs u v) w = dt u v w := by
  rw [inner_E3]
  simp [crs, dt]

theorem crs_crs (a b c : E3) : crs a (crs b c) = inner ℝ a c • b - inner ℝ a b • c := by
  ext i
  simp only [inner_E3]
  fin_cases i <;> simp [crs] <;> ring

theorem crs_zero (a : E3) : crs a 0 = 0 := by
  ext i
  fin_cases i <;> simp [crs]

theorem dt_self_left (u v : E3) : dt u v u = 0 := by unfold dt; ring

theorem dt_self_right (u v : E3) : dt u v v = 0 := by unfold dt; ring

theorem dt_swap (u v w : E3) : dt u v w = - dt u w v := by unfold dt; ring

theorem dt_cycle (u v w : E3) : dt u v w = dt v w u := by unfold dt; ring

/-- Cramer's rule. -/
theorem cramer (u v w e z : E3) : dt u v w * inner ℝ e z =
    dt z v w * inner ℝ e u + dt u z w * inner ℝ e v + dt u v z * inner ℝ e w := by
  simp only [inner_E3, dt]
  ring

theorem exists_orthogonal (d : E3) : ∃ b : E3, b ≠ 0 ∧ inner ℝ b d = 0 := by
  by_cases h : d 0 = 0
  · refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
    rw [inner_E3]
    simp [h]
  · refine ⟨!₂[d 1, - d 0, 0], fun hb => h ?_, ?_⟩
    · have := congrArg (fun z : E3 => z 1) hb
      simpa using this
    · rw [inner_E3]
      simp
      ring

/-! ## Faces -/

section

variable {V : Type} {G : SimpleGraph V} {p : V → E3}

/-- The supporting plane `c · x = 1` contains `p v` and `p w`, where `v ≠ w`, and at least one more
vertex. All vertices in this plane other than these two lie strictly to the left of the directed line
from `p v` to `p w`. -/
structure IsLeft (p : V → E3) (v w : V) (c : E3) : Prop where
  ne : v ≠ w
  left : inner ℝ c (p v) = 1
  right : inner ℝ c (p w) = 1
  le : ∀ x, inner ℝ c (p x) ≤ 1
  pos : ∀ x, inner ℝ c (p x) = 1 → x ≠ v → x ≠ w → 0 < dt (p v) (p w) (p x)
  third : ∃ x, inner ℝ c (p x) = 1 ∧ x ≠ v ∧ x ≠ w

theorem ConvexGraph.exists_third (h : ConvexGraph G p) (v w : V) : ∃ x, x ≠ v ∧ x ≠ w := by
  by_contra! hx
  obtain ⟨b, hb, hb'⟩ := exists_orthogonal (p v - p w)
  rw [inner_sub_right] at hb'
  refine hb (h.solid b (inner ℝ b (p v)) fun x => ?_)
  by_cases hxv : x = v
  · rw [hxv]
  · rw [hx x hxv]
    linarith

theorem IsLeft.face_unique {v w : V} {c c' : E3} (h : IsLeft p v w c) (h' : IsLeft p v w c') :
    c = c' := by
  obtain ⟨x, hx, hxv, hxw⟩ := h.third
  obtain ⟨y, hy, hyv, hyw⟩ := h'.third
  have dx := h.pos x hx hxv hxw
  have dy := h'.pos y hy hyv hyw
  have e1 : inner ℝ (c' - c) (p v) = 0 := by rw [inner_sub_left, h.left, h'.left, sub_self]
  have e2 : inner ℝ (c' - c) (p w) = 0 := by rw [inner_sub_left, h.right, h'.right, sub_self]
  have e3 : inner ℝ (c' - c) (p x) ≤ 0 := by
    rw [inner_sub_left, hx]
    linarith [h'.le x]
  have e4 : 0 ≤ inner ℝ (c' - c) (p y) := by
    rw [inner_sub_left, hy]
    linarith [h.le y]
  have key : ∀ z, dt (p v) (p w) (p x) * inner ℝ (c' - c) z =
      dt (p v) (p w) z * inner ℝ (c' - c) (p x) := by
    intro z
    rw [cramer, e1, e2]
    ring
  have k1 := key (p y)
  have k2 := mul_nonneg dx.le e4
  have k3 := mul_nonneg dy.le (neg_nonneg.2 e3)
  have k4 : inner ℝ (c' - c) (p x) = 0 := by
    have : dt (p v) (p w) (p y) * inner ℝ (c' - c) (p x) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left dy.ne'
  have k5 := key (c' - c)
  rw [k4, mul_zero] at k5
  have k6 := (mul_eq_zero.1 k5).resolve_left dx.ne'
  exact (sub_eq_zero.1 (inner_self_eq_zero.1 k6)).symm

theorem IsLeft.next_unique {v w w' : V} {c : E3} (h : IsLeft p v w c) (h' : IsLeft p v w' c) :
    w = w' := by
  by_contra hne
  have h1 := h.pos w' h'.right h'.ne.symm (Ne.symm hne)
  have h2 := h'.pos w h.right h.ne.symm hne
  rw [dt_swap] at h1
  linarith

variable [Fintype V]

theorem IsLeft.adj (hG : ConvexGraph G p) {v w : V} {c : E3} (h : IsLeft p v w c) :
    G.Adj v w := by
  rw [hG.adj v w h.ne]
  have hval : ∀ (s : ℝ) x, inner ℝ (c - s • crs (p v) (p w)) (p x) =
      inner ℝ c (p x) - s * dt (p v) (p w) (p x) := by
    intro s x
    rw [inner_sub_left, inner_smul_left, inner_crs]
    simp
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ x, x ≠ v → x ≠ w →
      inner ℝ c (p x) - s * dt (p v) (p w) (p x) < 1 := by
    rw [eventually_all]
    intro x
    rcases (h.le x).eq_or_lt with hx | hx
    · filter_upwards [self_mem_nhdsWithin] with s hs hxv hxw
      have := mul_pos (show (0 : ℝ) < s from hs) (h.pos x hx hxv hxw)
      linarith
    · have hc : Continuous fun s : ℝ => inner ℝ c (p x) - s * dt (p v) (p w) (p x) := by fun_prop
      have h0 := hc.tendsto 0
      simp only [zero_mul, sub_zero] at h0
      filter_upwards [(h0.eventually (gt_mem_nhds hx)).filter_mono nhdsWithin_le_nhds] with s hs _ _
      exact hs
  obtain ⟨s, hs⟩ := hev.exists
  refine ⟨c - s • crs (p v) (p w), ?_, fun x hxv hxw => ?_⟩
  · rw [hval, hval, dt_self_left, dt_self_right, h.left, h.right]
  · rw [hval, hval, dt_self_left, h.left, mul_zero, sub_zero]
    exact hs x hxv hxw

/-- Every directed edge has a face on its left. -/
theorem ConvexGraph.exists_left (h : ConvexGraph G p)
    (h0 : ∀ a : E3, a ≠ 0 → ∃ x, 0 < inner ℝ a (p x)) {v w : V} (hvw : G.Adj v w) :
    ∃ c, IsLeft p v w c := by
  classical
  obtain ⟨a, ha, hlt⟩ := (h.adj v w hvw.ne).1 hvw
  have hm : 0 < inner ℝ a (p v) := by
    obtain ⟨x, hxv, hxw⟩ := h.exists_third v w
    have ha0 : a ≠ 0 := by
      rintro rfl
      have := hlt x hxv hxw
      simp at this
    obtain ⟨y, hy⟩ := h0 a ha0
    by_cases hyv : y = v
    · rwa [← hyv]
    by_cases hyw : y = w
    · rwa [ha, ← hyw]
    · exact hy.trans (hlt y hyv hyw)
  set m := inner ℝ a (p v) with hmdef
  have hc0 : ∀ x, inner ℝ (m⁻¹ • a) (p x) = m⁻¹ * inner ℝ a (p x) := by
    intro x
    rw [inner_smul_left]
    simp
  have hv1 : inner ℝ (m⁻¹ • a) (p v) = 1 := by rw [hc0, ← hmdef, inv_mul_cancel₀ hm.ne']
  have hw1 : inner ℝ (m⁻¹ • a) (p w) = 1 := by rw [hc0, ← ha, inv_mul_cancel₀ hm.ne']
  have hlt1 : ∀ x, x ≠ v → x ≠ w → inner ℝ (m⁻¹ • a) (p x) < 1 := by
    intro x hxv hxw
    rw [hc0, ← inv_mul_cancel₀ hm.ne']
    exact mul_lt_mul_of_pos_left (hlt x hxv hxw) (inv_pos.2 hm)
  generalize m⁻¹ • a = c0 at hv1 hw1 hlt1
  have hN : crs (p v) (p w) ≠ 0 := by
    intro hN
    have := crs_crs c0 (p v) (p w)
    rw [hN, crs_zero, hv1, hw1, one_smul, one_smul] at this
    exact hvw.ne (h.injective (sub_eq_zero.1 this.symm))
  obtain ⟨x0, hx0⟩ := h0 _ hN
  rw [inner_crs] at hx0
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun x => 0 < dt (p v) (p w) (p x))
    (fun x => (1 - inner ℝ c0 (p x)) / dt (p v) (p w) (p x)) ⟨x0, by simpa using hx0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hmin
  have hyv : y ≠ v := by
    rintro rfl
    rw [dt_self_left] at hy
    exact lt_irrefl _ hy
  have hyw : y ≠ w := by
    rintro rfl
    rw [dt_self_right] at hy
    exact lt_irrefl _ hy
  set s := (1 - inner ℝ c0 (p y)) / dt (p v) (p w) (p y) with hs
  have hs0 : 0 < s := div_pos (sub_pos.2 (hlt1 y hyv hyw)) hy
  have hval : ∀ x, inner ℝ (c0 + s • crs (p v) (p w)) (p x) =
      inner ℝ c0 (p x) + s * dt (p v) (p w) (p x) := by
    intro x
    rw [inner_add_left, inner_smul_left, inner_crs]
    simp
  have hle0 : ∀ x, inner ℝ c0 (p x) ≤ 1 := by
    intro x
    by_cases hxv : x = v
    · rw [hxv, hv1]
    by_cases hxw : x = w
    · rw [hxw, hw1]
    · exact (hlt1 x hxv hxw).le
  refine ⟨c0 + s • crs (p v) (p w), hvw.ne, ?_, ?_, fun x => ?_, fun x hx hxv hxw => ?_,
    y, ?_, hyv, hyw⟩
  · rw [hval, dt_self_left, hv1, mul_zero, add_zero]
  · rw [hval, dt_self_right, hw1, mul_zero, add_zero]
  · rw [hval]
    by_cases hx : 0 < dt (p v) (p w) (p x)
    · have := (le_div_iff₀ hx).1 (hmin x hx)
      linarith
    · have := mul_nonneg hs0.le (neg_nonneg.2 (not_lt.1 hx))
      linarith [hle0 x]
  · rw [hval] at hx
    have h1 := hlt1 x hxv hxw
    have h2 : 0 < s * dt (p v) (p w) (p x) := by linarith
    exact (mul_pos_iff_of_pos_left hs0).1 h2
  · rw [hval, hs, div_mul_cancel₀ _ hy.ne']
    ring

/-- The vertices in a supporting plane. -/
noncomputable def onFace (p : V → E3) (c : E3) : Finset V := by
  classical exact Finset.univ.filter fun x => inner ℝ c (p x) = 1

theorem mem_onFace {c : E3} {x : V} : x ∈ onFace p c ↔ inner ℝ c (p x) = 1 := by
  simp [onFace]

theorem IsLeft.three_le {v w : V} {c : E3} (h : IsLeft p v w c) : 3 ≤ (onFace p c).card := by
  classical
  obtain ⟨x, hx, hxv, hxw⟩ := h.third
  have : ({v, w, x} : Finset V) ⊆ onFace p c := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_onFace]
    rcases hy with rfl | rfl | rfl
    exacts [h.left, h.right, hx]
  calc 3 = ({v, w, x} : Finset V).card := (Finset.card_eq_three.2
        ⟨v, w, x, h.ne, hxv.symm, hxw.symm, rfl⟩).symm
    _ ≤ _ := Finset.card_le_card this

/-- Every vertex of a face starts a directed edge with that face on its left. -/
theorem ConvexGraph.exists_next (h : ConvexGraph G p) {c : E3} (hc : ∀ x, inner ℝ c (p x) ≤ 1)
    (h3 : 3 ≤ (onFace p c).card) {v : V} (hv : inner ℝ c (p v) = 1) : ∃ w, IsLeft p v w c := by
  classical
  obtain ⟨g, hg⟩ := h.sep v
  have h2 : 2 ≤ ((onFace p c).erase v).card := by
    rw [Finset.card_erase_of_mem (mem_onFace.2 hv)]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < ((onFace p c).erase v).card)
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image ((onFace p c).erase v)
    (fun x => dt (p v) (p z) (p x) / (inner ℝ g (p v) - inner ℝ g (p x))) ⟨z, hz⟩
  rw [Finset.mem_erase, mem_onFace] at hz hw
  have hA : ∀ x, x ≠ v → 0 < inner ℝ g (p v) - inner ℝ g (p x) := fun x hx => sub_pos.2 (hg x hx)
  have key : ∀ x, inner ℝ c (p x) = 1 → dt (p v) (p w) (p x) * (inner ℝ g (p v) - inner ℝ g (p z))
      = dt (p v) (p z) (p x) * (inner ℝ g (p v) - inner ℝ g (p w))
        - dt (p v) (p z) (p w) * (inner ℝ g (p v) - inner ℝ g (p x)) := by
    intro x hx
    have k1 := cramer (p z) (p w) (p x) g (p v)
    have k2 := cramer (p z) (p w) (p x) c (p v)
    rw [hv, hz.2, hw.2, hx] at k2
    have k3 : dt (p z) (p v) (p x) = - dt (p v) (p z) (p x) := by unfold dt; ring
    have k4 : dt (p z) (p w) (p v) = dt (p v) (p z) (p w) := by unfold dt; ring
    rw [k3, k4] at k1 k2
    linear_combination k1 - (inner ℝ g (p v)) * k2
  obtain ⟨x0, hx0⟩ := Finset.card_pos.1 (show 0 < (((onFace p c).erase v).erase w).card by
    rw [Finset.card_erase_of_mem (by rw [Finset.mem_erase, mem_onFace]; exact hw)]
    omega)
  rw [Finset.mem_erase, Finset.mem_erase, mem_onFace] at hx0
  refine ⟨w, hw.1.symm, hv, hw.2, hc, fun x hx hxv hxw => ?_, x0, hx0.2.2, hx0.2.1, hx0.1⟩
  have hx' := hmin x (by rw [Finset.mem_erase, mem_onFace]; exact ⟨hxv, hx⟩)
  rw [div_le_div_iff₀ (hA w hw.1) (hA x hxv)] at hx'
  have hge : 0 ≤ dt (p v) (p w) (p x) := by
    have k := key x hx
    have : 0 ≤ dt (p v) (p w) (p x) * (inner ℝ g (p v) - inner ℝ g (p z)) := by linarith
    exact nonneg_of_mul_nonneg_left this (hA z hz.1)
  refine lt_of_le_of_ne hge fun h0 => ?_
  have d1 : inner ℝ c (p w - p v) = 0 := by rw [inner_sub_right, hv, hw.2, sub_self]
  have d2 : inner ℝ c (p x - p v) = 0 := by rw [inner_sub_right, hv, hx, sub_self]
  have hN : crs (p w - p v) (p x - p v) = 0 := by
    have e1 := crs_crs c (p w - p v) (p x - p v)
    rw [d1, d2, zero_smul, zero_smul, sub_zero] at e1
    have e2 := crs_crs (p v) c (crs (p w - p v) (p x - p v))
    rw [e1, crs_zero, real_inner_comm, inner_crs, real_inner_comm, hv, one_smul] at e2
    have e3 : dt (p w - p v) (p x - p v) (p v) = dt (p v) (p w) (p x) := by
      simp only [dt, PiLp.sub_apply]
      ring
    rw [e3, ← h0, zero_smul, zero_sub] at e2
    exact neg_eq_zero.1 e2.symm
  have e4 := crs_crs g (p w - p v) (p x - p v)
  rw [hN, crs_zero, inner_sub_right, inner_sub_right] at e4
  refine h.not_parallel hw.1 hxv (Ne.symm hxw) (hA x hxv) (hA w hw.1) ?_
  rw [← sub_eq_zero, ← neg_eq_zero, e4]
  module

omit [Fintype V] in
/-- Two upward edges at one vertex cannot both have a face on their left that goes below the
vertex. -/
theorem IsLeft.bad_unique {v w₁ w₂ x₁ x₂ : V} {c₁ c₂ f : E3}
    (h₁ : IsLeft p v w₁ c₁) (h₂ : IsLeft p v w₂ c₂)
    (hx₁ : inner ℝ c₁ (p x₁) = 1) (hx₂ : inner ℝ c₂ (p x₂) = 1)
    (hw₁ : inner ℝ f (p v) < inner ℝ f (p w₁)) (hw₂ : inner ℝ f (p v) < inner ℝ f (p w₂))
    (hl₁ : inner ℝ f (p x₁) < inner ℝ f (p v)) (hl₂ : inner ℝ f (p x₂) < inner ℝ f (p v)) :
    w₁ = w₂ := by
  have n1 : x₁ ≠ v := by rintro rfl; exact lt_irrefl _ hl₁
  have n2 : x₂ ≠ v := by rintro rfl; exact lt_irrefl _ hl₂
  have n3 : x₁ ≠ w₁ := by rintro rfl; exact lt_asymm hl₁ hw₁
  have n4 : x₂ ≠ w₂ := by rintro rfl; exact lt_asymm hl₂ hw₂
  have k1 := h₁.pos x₁ hx₁ n1 n3
  have k2 := h₂.pos x₂ hx₂ n2 n4
  -- for `z` in space, `dt a b z` is a positive multiple of `c · z`
  have key : ∀ {c : E3} {w x : V}, inner ℝ c (p v) = 1 → inner ℝ c (p w) = 1 →
      inner ℝ c (p x) = 1 → ∀ z, dt (p w - p v) (p x - p v) z
        = dt (p v) (p w) (p x) * inner ℝ c z := by
    intro c w x e1 e2 e3 z
    rw [cramer, e1, e2, e3]
    simp only [dt, PiLp.sub_apply]
    ring
  have K1 := key h₁.left h₁.right hx₁
  have K2 := key h₂.left h₂.right hx₂
  set a₁ := p w₁ - p v with ha₁
  set b₁ := p x₁ - p v with hb₁
  set a₂ := p w₂ - p v with ha₂
  set b₂ := p x₂ - p v with hb₂
  have s1 : 0 < inner ℝ f a₁ := by rw [ha₁, inner_sub_right]; linarith
  have s2 : 0 < inner ℝ f a₂ := by rw [ha₂, inner_sub_right]; linarith
  have t1 : 0 < - inner ℝ f b₁ := by rw [hb₁, inner_sub_right]; linarith
  have t2 : 0 < - inner ℝ f b₂ := by rw [hb₂, inner_sub_right]; linarith
  have c1a : inner ℝ c₁ a₂ ≤ 0 := by rw [ha₂, inner_sub_right, h₁.left]; linarith [h₁.le w₂]
  have c1b : inner ℝ c₁ b₂ ≤ 0 := by rw [hb₂, inner_sub_right, h₁.left]; linarith [h₁.le x₂]
  have c2a : inner ℝ c₂ a₁ ≤ 0 := by rw [ha₁, inner_sub_right, h₂.left]; linarith [h₂.le w₁]
  have c2b : inner ℝ c₂ b₁ ≤ 0 := by rw [hb₁, inner_sub_right, h₂.left]; linarith [h₂.le x₁]
  -- the identity behind the uniqueness
  have id : ((- inner ℝ f b₂) * dt a₁ b₁ a₂ + inner ℝ f a₂ * dt a₁ b₁ b₂)
      + ((- inner ℝ f b₁) * dt a₂ b₂ a₁ + inner ℝ f a₁ * dt a₂ b₂ b₁) = 0 := by
    simp only [inner_E3, dt]
    ring
  rw [K1, K1, K2, K2] at id
  have u1 := mul_nonneg t2.le (mul_nonneg k1.le (neg_nonneg.2 c1a))
  have u2 := mul_nonneg s2.le (mul_nonneg k1.le (neg_nonneg.2 c1b))
  have u3 := mul_nonneg t1.le (mul_nonneg k2.le (neg_nonneg.2 c2a))
  have u4 := mul_nonneg s1.le (mul_nonneg k2.le (neg_nonneg.2 c2b))
  have z3 : (- inner ℝ f b₂) * (dt (p v) (p w₁) (p x₁) * -inner ℝ c₁ a₂) = 0 := by linarith
  have z4 : inner ℝ f a₂ * (dt (p v) (p w₁) (p x₁) * -inner ℝ c₁ b₂) = 0 := by linarith
  have z5 := (mul_eq_zero.1 ((mul_eq_zero.1 z3).resolve_left t2.ne')).resolve_left k1.ne'
  have z6 := (mul_eq_zero.1 ((mul_eq_zero.1 z4).resolve_left s2.ne')).resolve_left k1.ne'
  rw [ha₂, inner_sub_right, h₁.left] at z5
  rw [hb₂, inner_sub_right, h₁.left] at z6
  have w1 : inner ℝ c₁ (p w₂) = 1 := by linarith
  have w2 : inner ℝ c₁ (p x₂) = 1 := by linarith
  have hcc : c₁ = c₂ := by
    have e : ∀ z, dt (p v) (p w₂) (p x₂) * inner ℝ (c₁ - c₂) z = 0 := by
      intro z
      rw [cramer]
      simp only [inner_sub_left, h₁.left, h₂.left, w1, w2, h₂.right, hx₂]
      ring
    have := (mul_eq_zero.1 (e (c₁ - c₂))).resolve_left k2.ne'
    exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
  subst hcc
  exact h₁.next_unique h₂

/-- **Euler's bound.** The number of ordered pairs of adjacent vertices, which is twice the number
of edges, is at most `6V - 12`. Here the origin is inside the polyhedron. -/
theorem ConvexGraph.card_adj_le_of_origin [DecidableRel G.Adj] (h : ConvexGraph G p)
    (h0 : ∀ a : E3, a ≠ 0 → ∃ x, 0 < inner ℝ a (p x)) :
    (Finset.univ.filter fun e : V × V => G.Adj e.1 e.2).card + 12 ≤ 6 * Fintype.card V := by
  classical
  -- a linear function taking different values at the vertices
  obtain ⟨f, hf⟩ : ∃ f : E3, ∀ x y : V, x ≠ y → inner ℝ f (p x) ≠ inner ℝ f (p y) := by
    obtain ⟨f, hf⟩ := exists_generic
      ((Finset.univ.filter fun e : V × V => e.1 ≠ e.2).image fun e => p e.1 - p e.2) (by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_and]
        intro e he h1
        exact he (h.injective (sub_eq_zero.1 h1)))
    refine ⟨f, fun x y hxy heq => hf (p x - p y) ?_ ?_⟩
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(x, y), hxy, rfl⟩
    · rw [inner_sub_right, heq, sub_self]
  -- the face on the left of a directed edge
  have hex : ∀ e : V × V, ∃ c : E3, G.Adj e.1 e.2 → IsLeft p e.1 e.2 c := by
    intro e
    by_cases he : G.Adj e.1 e.2
    · obtain ⟨c, hc⟩ := h.exists_left h0 he
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose F hF using hex
  set D := Finset.univ.filter fun e : V × V => G.Adj e.1 e.2 with hD
  have mD : ∀ e, e ∈ D ↔ G.Adj e.1 e.2 := fun e => by simp [hD]
  have hF' : ∀ {v w c}, IsLeft p v w c → F (v, w) = c := fun {v w c} hl =>
    (hF (v, w) (hl.adj h)).face_unique hl
  -- every face has at least three directed edges
  have hfaces : (D.image F).card * 3 ≤ D.card := by
    rw [Finset.card_eq_sum_card_image F D]
    refine (smul_eq_mul _ _).symm.le.trans (Finset.card_nsmul_le_sum (D.image F)
      (fun c => (D.filter fun e => F e = c).card) 3 fun c hc => ?_)
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hc
    have hl := hF e ((mD e).1 he)
    refine hl.three_le.trans ?_
    have hn : ∀ v, ∃ w, inner ℝ (F e) (p v) = 1 → IsLeft p v w (F e) := by
      intro v
      by_cases hv : inner ℝ (F e) (p v) = 1
      · obtain ⟨w, hw⟩ := h.exists_next hl.le hl.three_le hv
        exact ⟨w, fun _ => hw⟩
      · exact ⟨v, fun h => absurd h hv⟩
    choose nx hnx using hn
    refine Finset.card_le_card_of_injOn (fun v => (v, nx v)) (fun v hv => ?_)
      (fun v _ w _ hvw => congrArg Prod.fst hvw)
    have hv' := hnx v (mem_onFace.1 hv)
    simp only [Finset.coe_filter, mem_ofPred_eq, mD]
    exact ⟨hv'.adj h, hF' hv'⟩
  -- upward edges
  set U := D.filter fun e => inner ℝ f (p e.1) < inner ℝ f (p e.2) with hU
  have hDU : D.card = 2 * U.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := D)
      (fun e => inner ℝ f (p e.1) < inner ℝ f (p e.2))
    have h2 : (D.filter fun e => ¬ inner ℝ f (p e.1) < inner ℝ f (p e.2)).card = U.card := by
      refine Finset.card_bij' (fun e _ => (e.2, e.1)) (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter, mD] at he
        rw [hU, Finset.mem_filter, mD]
        exact ⟨he.1.symm, lt_of_le_of_ne (not_lt.1 he.2) (hf _ _ he.1.ne.symm)⟩
      · intro e he
        rw [hU, Finset.mem_filter, mD] at he
        rw [Finset.mem_filter, mD]
        exact ⟨he.1.symm, not_lt.2 he.2.le⟩
      · intro e _; rfl
      · intro e _; rfl
    rw [h2, ← hU] at h1
    omega
  obtain ⟨e0⟩ := h.nonempty
  obtain ⟨bot, -, hbot⟩ := Finset.exists_min_image (Finset.univ : Finset V)
    (fun x => inner ℝ f (p x)) ⟨e0, Finset.mem_univ _⟩
  obtain ⟨top, -, htop⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun x => inner ℝ f (p x)) ⟨e0, Finset.mem_univ _⟩
  have hbt : bot ≠ top := by
    intro hbt
    obtain ⟨x, hx, -⟩ := h.exists_third bot bot
    refine hf x bot hx (le_antisymm ?_ (hbot x (Finset.mem_univ _)))
    rw [hbt]
    exact htop x (Finset.mem_univ _)
  have hgood : (U.filter fun e => ∀ x, inner ℝ (F e) (p x) = 1 →
      inner ℝ f (p e.1) ≤ inner ℝ f (p x)).card ≤ (D.image F).card := by
    refine Finset.card_le_card_of_injOn F (fun e he => ?_) (fun e he e' he' hee => ?_)
    · simp only [Finset.coe_filter, mem_ofPred_eq, hU, Finset.mem_filter] at he
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem F he.1.1)
    · simp only [Finset.coe_filter, mem_ofPred_eq, hU, Finset.mem_filter, mD] at he he'
      have l1 := hF e he.1.1
      have l2 := hF e' he'.1.1
      rw [← hee] at l2
      have hv : e.1 = e'.1 := by
        by_contra hne
        refine hf _ _ hne (le_antisymm (he.2 _ l2.left) (he'.2 _ ?_))
        rw [← hee]
        exact l1.left
      rw [← hv] at l2
      exact Prod.ext hv (l1.next_unique l2)
  have hbad : (U.filter fun e => ¬ ∀ x, inner ℝ (F e) (p x) = 1 →
      inner ℝ f (p e.1) ≤ inner ℝ f (p x)).card ≤ Fintype.card V - 2 := by
    have hc : ((Finset.univ.erase bot).erase top).card = Fintype.card V - 2 := by
      rw [Finset.card_erase_of_mem (by simp [hbt.symm]), Finset.card_erase_of_mem (by simp),
        Finset.card_univ]
      omega
    rw [← hc]
    refine Finset.card_le_card_of_injOn Prod.fst (fun e he => ?_) (fun e he e' he' hee => ?_)
    · simp only [Finset.coe_filter, mem_ofPred_eq, hU, Finset.mem_filter, mD] at he
      push Not at he
      obtain ⟨⟨h1, h2⟩, x, hx, hlt⟩ := he
      simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, mem_singleton_iff, mem_univ,
        true_and]
      constructor
      · intro hb
        rw [hb] at hlt
        exact absurd (hbot x (Finset.mem_univ _)) (not_le.2 hlt)
      · intro hb
        rw [hb] at h2
        exact absurd (htop e.2 (Finset.mem_univ _)) (not_le.2 h2)
    · simp only [Finset.coe_filter, mem_ofPred_eq, hU, Finset.mem_filter, mD] at he he'
      push Not at he he'
      obtain ⟨⟨h1, h2⟩, x, hx, hlt⟩ := he
      obtain ⟨⟨h1', h2'⟩, x', hx', hlt'⟩ := he'
      have l1 := hF e h1
      have l2 := hF e' h1'
      rw [← hee] at l2 h2' hlt'
      exact Prod.ext hee (l1.bad_unique l2 hx hx' h2 h2' hlt hlt')
  have hUs := Finset.card_filter_add_card_filter_not (s := U) (fun e => ∀ x,
    inner ℝ (F e) (p x) = 1 → inner ℝ f (p e.1) ≤ inner ℝ f (p x))
  have hV : 2 ≤ Fintype.card V := by
    have := Finset.card_le_univ ({bot, top} : Finset V)
    rwa [Finset.card_pair hbt] at this
  omega

/-- **Euler's bound** for a convex polyhedron in any position. -/
theorem ConvexGraph.card_adj_le [DecidableRel G.Adj] (h : ConvexGraph G p) :
    (Finset.univ.filter fun e : V × V => G.Adj e.1 e.2).card + 12 ≤ 6 * Fintype.card V := by
  obtain ⟨v0⟩ := h.nonempty
  -- move the centroid of the vertices to the origin
  have hpos : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨v0⟩
  set o : E3 := (Fintype.card V : ℝ)⁻¹ • ∑ x, p x with ho
  have hval : ∀ (a : E3) x, inner ℝ a (p x - o) = inner ℝ a (p x) - inner ℝ a o :=
    fun a x => inner_sub_right _ _ _
  have h' : ConvexGraph G fun x => p x - o := by
    refine ⟨fun v => ?_, fun v w hvw => ?_, fun a c hac => ?_⟩
    · obtain ⟨g, hg⟩ := h.sep v
      exact ⟨g, fun x hx => by rw [hval, hval]; linarith [hg x hx]⟩
    · rw [h.adj v w hvw]
      simp only [hval, sub_left_inj, sub_lt_sub_iff_right]
    · exact h.solid a (c + inner ℝ a o) fun x => by linarith [hac x, hval a x]
  refine h'.card_adj_le_of_origin fun a ha => ?_
  by_contra! hle
  have hsum : ∑ x, inner ℝ a (p x - o) = 0 := by
    simp only [hval, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [ho, inner_smul_right, mul_inv_cancel_left₀ hpos.ne', inner_sum, sub_self]
  have hz := (Finset.sum_eq_zero_iff_of_nonpos fun x _ => hle x).1 hsum
  exact ha (h'.solid a 0 fun x => hz x (Finset.mem_univ _))

end

end PseudolineNOver3LowerBou
