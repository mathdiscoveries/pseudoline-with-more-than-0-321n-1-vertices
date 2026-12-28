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
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Caps of an edge-tangent polyhedron

For an edge-tangent polyhedron with vertices `p v`, the cap of `v` is the set of unit vectors `x`
with `1 < ⟪x, p v⟫`. Different vertices have disjoint caps, the radial projection of an edge is
covered by the two caps of its ends and the point of tangency, and the projections of two different
edges meet only at the projection of a common end.
-/

public section

namespace PseudolineNOver3LowerBou

open Set Filter Topology

/-- The segment from `x` to `y` touches the unit sphere at its inner point `t`. -/
@[expose] def TangentAt (x y t : E3) : Prop :=
  ‖t‖ = 1 ∧ inner ℝ t x = 1 ∧ inner ℝ t y = 1 ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ t = a • x + b • y

theorem TangentAt.symm {x y t : E3} (h : TangentAt x y t) : TangentAt y x t := by
  obtain ⟨h1, h2, h3, a, b, ha, hb, hab, ht⟩ := h
  exact ⟨h1, h3, h2, b, a, hb, ha, by linarith, by rw [ht, add_comm]⟩

/-- A `ConvexGraph` each of whose edges touches the unit sphere at an inner point. For a finite `V`
this is a convex polyhedron with graph `G` and vertices `p v` whose edges touch the unit sphere. -/
structure TangentGraph {V : Type} (G : SimpleGraph V) (p : V → E3) : Prop extends
    ConvexGraph G p where
  /-- Every edge touches the unit sphere at an inner point. -/
  tangent : ∀ v w, G.Adj v w → ∃ t, TangentAt (p v) (p w) t

theorem inner_le_norm_of_unit {x y : E3} (hx : ‖x‖ = 1) : inner ℝ x y ≤ ‖y‖ := by
  simpa [hx] using real_inner_le_norm x y

theorem inner_le_one {x y : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : inner ℝ x y ≤ 1 := by
  simpa [hy] using inner_le_norm_of_unit (y := y) hx

theorem inner_unit_self {x : E3} (hx : ‖x‖ = 1) : inner ℝ x x = 1 := by
  rw [real_inner_self_eq_norm_sq, hx, one_pow]

section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → E3}

/-- The vertices lie outside the unit sphere. -/
theorem ConvexGraph.one_lt_norm (h : ConvexGraph G p)
    (ht : ∀ v w, G.Adj v w → ∃ t : E3, ‖t‖ = 1 ∧ inner ℝ t (p v) = 1 ∧ inner ℝ t (p w) = 1)
    (v : V) : 1 < ‖p v‖ := by
  by_contra! hv
  have key : ∀ w, G.Adj v w → inner ℝ (p v) (p w) = 1 := by
    intro w hw
    obtain ⟨t, h1, h2, h3⟩ := ht v w hw
    have h4 : ‖p v - t‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_comm, h2, h1]
      have := pow_le_one₀ (n := 2) (norm_nonneg (p v)) hv
      linarith
    have h5 : p v - t = 0 := by
      rw [← norm_eq_zero]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 (sq_nonneg _))
    rw [sub_eq_zero.1 h5, h3]
  obtain ⟨w, hw⟩ := h.exists_adj v
  obtain ⟨t, h1, h2, h3⟩ := ht v w hw
  have hvv : inner ℝ (p v) (p v) = 1 := by
    have h4 := inner_le_norm_of_unit (y := p v) h1
    rw [h2] at h4
    exact inner_unit_self (le_antisymm hv h4)
  have h6 := h.solid (p v) 1 fun x => by
    refine le_antisymm ?_ ?_
    · have := h.le_of_adj (v := v) (u := p v) (fun w hw => by rw [key w hw, hvv]) x
      rwa [hvv] at this
    · have := h.le_of_adj (v := v) (u := -p v)
        (fun w hw => by rw [inner_neg_left, inner_neg_left, key w hw, hvv]) x
      rw [inner_neg_left, inner_neg_left, hvv] at this
      linarith
  rw [h6, inner_zero_left] at hvv
  exact zero_ne_one hvv

theorem IsEdgeTangentPolyhedron.tangentGraph (h : IsEdgeTangentPolyhedron G p) :
    TangentGraph G p := by
  have hc := h.convexGraph
  have h0 : ∀ v w, G.Adj v w → ∃ t ∈ segment ℝ (p v) (p w), ‖t‖ = 1 ∧ inner ℝ t (p v) = 1 ∧
      inner ℝ t (p w) = 1 := by
    intro v w hvw
    obtain ⟨t, ht, h1, h2⟩ := h.tangent v w hvw
    refine ⟨t, ht, h1, ?_⟩
    obtain ⟨a, b, -, -, hab, hx⟩ := ht
    rw [inner_sub_right] at h2
    have h3 := inner_unit_self h1
    nth_rw 2 [← hx] at h3
    rw [inner_add_right, inner_smul_right, inner_smul_right] at h3
    constructor
    · linear_combination h3 - b * h2 - (inner ℝ t (p v)) * hab
    · linear_combination h3 + a * h2 - (inner ℝ t (p w)) * hab
  have hn := hc.one_lt_norm fun v w hvw => (h0 v w hvw).imp fun t ht => ht.2
  refine ⟨hc, fun v w hvw => ?_⟩
  obtain ⟨t, ⟨a, b, ha, hb, hab, hx⟩, h1, h2, h3⟩ := h0 v w hvw
  refine ⟨t, h1, h2, h3, a, b, ha.lt_of_ne ?_, hb.lt_of_ne ?_, hab, hx.symm⟩
  · rintro rfl
    have hb1 : b = 1 := by linarith
    have := hn w
    rw [hb1, zero_smul, zero_add, one_smul] at hx
    rw [hx, h1] at this
    exact lt_irrefl _ this
  · rintro rfl
    have hb1 : a = 1 := by linarith
    have := hn v
    rw [hb1, zero_smul, add_zero, one_smul] at hx
    rw [hx, h1] at this
    exact lt_irrefl _ this

namespace TangentGraph

theorem one_lt_norm (h : TangentGraph G p) (v : V) : 1 < ‖p v‖ :=
  h.toConvexGraph.one_lt_norm (fun v w hvw => (h.tangent v w hvw).imp fun _ ht =>
    ⟨ht.1, ht.2.1, ht.2.2.1⟩) v

omit [Fintype V] in
theorem adj_cap (h : TangentGraph G p) {v w : V} (hvw : G.Adj v w) {x : E3} (hx : ‖x‖ = 1)
    (hv : 1 < inner ℝ x (p v)) : inner ℝ x (p w) < 1 := by
  obtain ⟨t, h1, h2, h3, a, b, ha, hb, hab, ht⟩ := h.tangent v w hvw
  have h4 := inner_le_one hx h1
  rw [ht, inner_add_right, inner_smul_right, inner_smul_right] at h4
  by_contra! h5
  have h6 := mul_lt_mul_of_pos_left hv ha
  have h7 := mul_le_mul_of_nonneg_left h5 hb.le
  linarith

/-- Different vertices have disjoint caps. -/
theorem cap_unique (h : TangentGraph G p) {v w : V} {x : E3} (hx : ‖x‖ = 1)
    (hv : 1 < inner ℝ x (p v)) (hw : 1 < inner ℝ x (p w)) : v = w := by
  by_contra hne
  have h1 := h.lt_of_adj (v := v) (u := x) (fun y hy => (h.adj_cap hy hx hv).trans hv) w
    (Ne.symm hne)
  have h2 := h.lt_of_adj (v := w) (u := x) (fun y hy => (h.adj_cap hy hx hw).trans hw) v hne
  exact lt_asymm h1 h2

/-- A point of tangency lies in no cap. -/
theorem tangent_le (h : TangentGraph G p) {v w : V} (_ : G.Adj v w) {t : E3}
    (ht : TangentAt (p v) (p w) t) (x : V) : inner ℝ t (p x) ≤ 1 := by
  have := h.le_of_adj (v := v) (u := t) (fun y hy => ?_) x
  · rwa [ht.2.1] at this
  · obtain ⟨t', h1, h2, h3, a, b, ha, hb, hab, ht'⟩ := h.tangent v y hy
    have h4 := inner_le_one ht.1 h1
    rw [ht', inner_add_right, inner_smul_right, inner_smul_right, ht.2.1] at h4
    rw [ht.2.1]
    by_contra! h5
    have h7 := mul_lt_mul_of_pos_left h5 hb
    linarith

/-- Moving a unit vector `t` slightly towards `η` enters the cap of `y`. -/
theorem _root_.PseudolineNOver3LowerBou.eventually_cap {t y η : E3} (ht : ‖t‖ = 1)
    (hy : inner ℝ t y = 1) (h0 : inner ℝ t η = 0) (h1 : 0 < inner ℝ η y) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ‖t + s • η‖ < inner ℝ (t + s • η) y := by
  have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, s * ‖η‖ ^ 2 < inner ℝ η y := by
    have : Tendsto (fun s : ℝ => s * ‖η‖ ^ 2) (𝓝[>] 0) (𝓝 (0 * ‖η‖ ^ 2)) :=
      ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at this
    exact this.eventually_lt_const h1
  filter_upwards [h2, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
  have e1 : inner ℝ (t + s • η) y = 1 + s * inner ℝ η y := by
    rw [inner_add_left, inner_smul_left, hy]; simp
  have e2 : ‖t + s • η‖ ^ 2 = 1 + s ^ 2 * ‖η‖ ^ 2 := by
    rw [norm_add_sq_real, ht, inner_smul_right, h0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [e1]
  have e3 := mul_lt_mul_of_pos_left hs hs0
  have e4 : 0 < s * inner ℝ η y := by positivity
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [e2]
  have e5 := sq_nonneg (s * inner ℝ η y)
  linarith

/-- The point of tangency of an edge is strictly outside the caps of all other vertices. -/
theorem tangent_lt (h : TangentGraph G p) {v w : V} (hvw : G.Adj v w) {t : E3}
    (ht : TangentAt (p v) (p w) t) {x : V} (hv : x ≠ v) (hw : x ≠ w) : inner ℝ t (p x) < 1 := by
  refine lt_of_le_of_ne (h.tangent_le hvw ht x) fun hx => ?_
  have hlift : ∀ {y}, y ≠ x → inner ℝ t (p y) = 1 → 0 ≤ inner ℝ (p x - t) (p y - t) → False := by
    intro y hyx hy h0
    have htt := inner_unit_self ht.1
    have hq : ∀ z, inner ℝ t (p z) = 1 → 0 < ‖p z - t‖ ^ 2 := by
      intro z hz
      have : p z - t ≠ 0 := by
        intro h1
        have := h.one_lt_norm z
        rw [sub_eq_zero.1 h1, ht.1] at this
        exact lt_irrefl _ this
      positivity
    have hin : ∀ z z', inner ℝ t (p z) = 1 → inner ℝ t (p z') = 1 →
        inner ℝ (p z - t) (p z') = inner ℝ (p z - t) (p z' - t) := by
      intro z z' h1 h2
      rw [inner_sub_right, inner_sub_left (p z) t t, real_inner_comm t (p z), h1, htt]
      ring
    have horth : inner ℝ t ((p x - t) + (p y - t)) = 0 := by
      rw [inner_add_right, inner_sub_right, inner_sub_right, hx, hy, htt]; ring
    have e1 := eventually_cap (y := p x) ht.1 hx horth (by
      rw [inner_add_left, hin x x hx hx, hin y x hy hx, real_inner_self_eq_norm_sq,
        real_inner_comm]
      linarith [hq x hx])
    have e2 := eventually_cap (y := p y) ht.1 hy horth (by
      rw [inner_add_left, hin x y hx hy, hin y y hy hy, real_inner_self_eq_norm_sq]
      linarith [hq y hy])
    obtain ⟨s, h1, h2⟩ := (e1.and e2).exists
    set z := t + s • ((p x - t) + (p y - t)) with hz
    have hz0 : 0 < ‖z‖ := by
      have h3 : inner ℝ t z = 1 := by
        rw [hz, inner_add_right, inner_smul_right, horth, htt]; ring
      have h4 := inner_le_norm_of_unit (y := z) ht.1
      rw [h3] at h4
      linarith
    have hu : ∀ c : V, ‖z‖ < inner ℝ z (p c) → 1 < inner ℝ (‖z‖⁻¹ • z) (p c) := by
      intro c hc
      rw [inner_smul_left]
      simp only [conj_trivial]
      rwa [inv_mul_eq_div, one_lt_div hz0]
    refine hyx (h.cap_unique (x := ‖z‖⁻¹ • z) ?_ (hu y h2) (hu x h1))
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne']
  rcases le_total 0 (inner ℝ (p x - t) (p v - t)) with h0 | h0
  · exact hlift hv.symm ht.2.1 h0
  · refine hlift hw.symm ht.2.2.1 ?_
    obtain ⟨a, b, ha, hb, hab, ht'⟩ := ht.2.2.2
    have h1 : b • (p w - t) = (-a) • (p v - t) := by
      have h2 : t = (a + b) • t := by rw [hab, one_smul]
      have h3 : a • p v + b • p w = (a + b) • t := by rw [← h2, ← ht']
      linear_combination (norm := module) h3
    have h2 : b * inner ℝ (p x - t) (p w - t) = -a * inner ℝ (p x - t) (p v - t) := by
      rw [← inner_smul_right, h1, inner_smul_right]
    have h3 : 0 ≤ b * inner ℝ (p x - t) (p w - t) := by
      rw [h2]
      have := mul_nonneg ha.le (neg_nonneg.2 h0)
      linarith
    exact nonneg_of_mul_nonneg_right h3 hb

end TangentGraph

end

/-- A point between a point of tangency and a vertex lies over the cap of the vertex. -/
theorem norm_lt_inner {x t : E3} (ht : ‖t‖ = 1) (hx : inner ℝ t x = 1) (h1 : 1 < ‖x‖) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) :
    ‖(1 - s) • t + s • x‖ < inner ℝ ((1 - s) • t + s • x) x := by
  have e1 : inner ℝ ((1 - s) • t + s • x) x = 1 + s * (‖x‖ ^ 2 - 1) := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, hx, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    ring
  have e2 : ‖(1 - s) • t + s • x‖ ^ 2 = 1 + s ^ 2 * (‖x‖ ^ 2 - 1) := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hx, norm_smul, norm_smul, mul_pow,
      mul_pow, ht, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [conj_trivial]
    ring
  have e3 : 0 < ‖x‖ ^ 2 - 1 := by
    have := one_lt_pow₀ h1 two_ne_zero
    linarith
  have e4 : 0 < s * (‖x‖ ^ 2 - 1) := by positivity
  rw [e1]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [e2]
  have e5 : s ^ 2 * (‖x‖ ^ 2 - 1) ≤ s * (‖x‖ ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right (by nlinarith) e3.le
  have e6 := pow_pos e4 2
  linarith

/-- The point of tangency is determined by the vertex and the side on which it lies. -/
theorem tangent_unique {x t t' : E3} (ht : ‖t‖ = 1) (hx : inner ℝ t x = 1) (ht' : ‖t'‖ = 1)
    (hx' : inner ℝ t' x = 1) (h1 : 1 < ‖x‖) {a b : ℝ} (ha : 0 < a) (h : t' = a • t + b • x) :
    t' = t := by
  have e3 : 0 < ‖x‖ ^ 2 - 1 := by
    have := one_lt_pow₀ h1 two_ne_zero
    linarith
  have e1 : a + b * ‖x‖ ^ 2 = 1 := by
    rw [h, inner_add_left, inner_smul_left, inner_smul_left, hx, real_inner_self_eq_norm_sq] at hx'
    simpa using hx'
  have e2 : a ^ 2 + 2 * a * b + b ^ 2 * ‖x‖ ^ 2 = 1 := by
    have : ‖t'‖ ^ 2 = 1 := by rw [ht', one_pow]
    rw [h, norm_add_sq_real, inner_smul_left, inner_smul_right, hx, norm_smul, norm_smul, mul_pow,
      mul_pow, ht, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at this
    simp only [conj_trivial] at this
    linear_combination this
  have e4 : b * ((1 + a) * (‖x‖ ^ 2 - 1)) = 0 := by
    linear_combination (a + b + 1) * e1 - e2
  have e5 : b = 0 := by
    rcases mul_eq_zero.1 e4 with h5 | h5
    · exact h5
    · exact absurd h5 (by positivity)
  have e6 : a = 1 := by rw [e5] at e1; linarith
  rw [h, e5, e6]; simp

/-- Position of a point of an edge relative to the point of tangency. -/
theorem TangentAt.split {x y t : E3} (h : TangentAt x y t) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    (∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ (s = 1 → l = 0) ∧ (1 - l) • x + l • y = (1 - s) • t + s • x) ∨
      (1 - l) • x + l • y = t ∨
      ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ (s = 1 → l = 1) ∧ (1 - l) • x + l • y = (1 - s) • t + s • y := by
  obtain ⟨-, -, -, a, b, ha, hb, hab, ht⟩ := h
  rcases lt_trichotomy l b with h2 | h2 | h2
  · refine Or.inl ⟨1 - l / b, ?_, ?_, ?_, ?_⟩
    · rw [sub_pos, div_lt_one hb]; exact h2
    · have : 0 ≤ l / b := by positivity
      linarith
    · intro h3
      have : l / b = 0 := by linarith
      simpa [hb.ne'] using this
    · have e1 : a = 1 - b := by linarith
      rw [ht, e1]
      match_scalars <;> field_simp <;> ring
  · refine Or.inr (Or.inl ?_)
    rw [ht, h2, show a = 1 - b by linarith]
  · refine Or.inr (Or.inr ⟨1 - (1 - l) / a, ?_, ?_, ?_, ?_⟩)
    · rw [sub_pos, div_lt_one ha]; linarith
    · have : 0 ≤ (1 - l) / a := div_nonneg (by linarith) ha.le
      linarith
    · intro h3
      have : (1 - l) / a = 0 := by linarith
      rw [div_eq_zero_iff] at this
      rcases this with h4 | h4
      · linarith
      · exact absurd h4 ha.ne'
    · have e1 : b = 1 - a := by linarith
      rw [ht, e1]
      match_scalars <;> field_simp <;> ring

section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → E3}

namespace TangentGraph

/-- The part of two edges next to a common end. -/
theorem same_side (h : TangentGraph G p) {v w y : V} (hvw : G.Adj v w) (hvy : G.Adj v y)
    {t t' : E3} (ht : TangentAt (p v) (p w) t) (ht' : TangentAt (p v) (p y) t') {s s' c c' : ℝ}
    (hs1 : s < 1) (hs' : 0 < s') (hs1' : s' ≤ 1) (hc : 0 < c) (hc' : 0 < c')
    (he : c • ((1 - s) • t + s • p v) = c' • ((1 - s') • t' + s' • p v)) : w = y := by
  have hn := h.one_lt_norm v
  rcases hs1'.eq_or_lt with rfl | hs2'
  · exfalso
    have h1 : (c * (1 - s)) • t = (c' - c * s) • p v := by
      linear_combination (norm := module) he
    have hcs : 0 < c * (1 - s) := mul_pos hc (by linarith)
    have h2 := congrArg (fun z => inner ℝ t z) h1
    have h3 := congrArg (fun z => ‖z‖) h1
    simp only [inner_smul_right, inner_unit_self ht.1, ht.2.1, mul_one] at h2
    rw [← h2, norm_smul, norm_smul, ht.1] at h3
    have h4 : 0 < ‖c * (1 - s)‖ := norm_pos_iff.2 hcs.ne'
    have h5 := mul_lt_mul_of_pos_left hn h4
    linarith
  · have hcs : 0 < c' * (1 - s') := mul_pos hc' (by linarith)
    have h1 : (c' * (1 - s')) • t' = (c * (1 - s)) • t + (c * s - c' * s') • p v := by
      linear_combination (norm := module) -he
    have h2 : t' = (c * (1 - s) / (c' * (1 - s'))) • t +
        ((c * s - c' * s') / (c' * (1 - s'))) • p v := by
      have h3 := congrArg (fun z => (c' * (1 - s'))⁻¹ • z) h1
      simp only [smul_smul, smul_add, inv_mul_cancel₀ hcs.ne', one_smul] at h3
      rw [h3, div_eq_inv_mul, div_eq_inv_mul]
    have h4 := tangent_unique ht.1 ht.2.1 ht'.1 ht'.2.1 hn
      (div_pos (mul_pos hc (by linarith)) hcs) h2
    subst h4
    by_contra hne
    exact (h.tangent_lt hvw ht hvy.ne' (Ne.symm hne)).ne ht'.2.2.1

/-- A positive multiple of a point between a point of tangency and a vertex. -/
theorem over_cap (h : TangentGraph G p) {u : V} {k r : ℝ} {t z : E3} (h1 : ‖t‖ = 1)
    (h2 : inner ℝ t (p u) = 1) (hr : 0 < r) (hk : 0 < k) (hk1 : k ≤ 1)
    (h3 : z = r • ((1 - k) • t + k • p u)) : ‖z‖ < inner ℝ z (p u) := by
  rw [h3, norm_smul, real_inner_smul_left, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_lt_mul_of_pos_left (norm_lt_inner h1 h2 (h.one_lt_norm u) hk hk1) hr

/-- The direction of a point over a cap determines the vertex. -/
theorem over_cap_unique (h : TangentGraph G p) {z : E3} {u q : V} (h1 : ‖z‖ < inner ℝ z (p u))
    (h2 : ‖z‖ < inner ℝ z (p q)) : u = q := by
  have hz0 : 0 < ‖z‖ := by
    rw [norm_pos_iff]
    intro h0
    rw [h0] at h1
    simp at h1
  have hu : ∀ c : V, ‖z‖ < inner ℝ z (p c) → 1 < inner ℝ (‖z‖⁻¹ • z) (p c) := by
    intro c hc
    rw [real_inner_smul_left]
    rwa [inv_mul_eq_div, one_lt_div hz0]
  refine h.cap_unique (x := ‖z‖⁻¹ • z) ?_ (hu u h1) (hu q h2)
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne']

theorem not_over_cap (h : TangentGraph G p) {a b u : V} {r : ℝ} {k z : E3} (hab : G.Adj a b)
    (hk : TangentAt (p a) (p b) k) (hr : 0 < r) (h1 : z = r • k) : ¬ ‖z‖ < inner ℝ z (p u) := by
  rw [h1, norm_smul, real_inner_smul_left, Real.norm_eq_abs, abs_of_pos hr, hk.1, not_lt]
  exact mul_le_mul_of_nonneg_left (h.tangent_le hab hk u) hr.le

/-- Radial projections of edges meet only at common ends. -/
theorem edge_meet (h : TangentGraph G p) {v w x y : V} (hvw : G.Adj v w) (hxy : G.Adj x y)
    {l m c c' : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (hm : 0 ≤ m) (hm1 : m ≤ 1) (hc : 0 < c)
    (hc' : 0 < c')
    (he : c • ((1 - l) • p v + l • p w) = c' • ((1 - m) • p x + m • p y)) :
    (l = 0 ∧ (v = x ∨ v = y)) ∨ (l = 1 ∧ (w = x ∨ w = y)) ∨ (v = x ∧ w = y) ∨ (v = y ∧ w = x) := by
  obtain ⟨t, ht⟩ := h.tangent v w hvw
  obtain ⟨t', ht'⟩ := h.tangent x y hxy
  set z := c • ((1 - l) • p v + l • p w) with hz
  rcases ht.split hl hl1 with ⟨s, hs, hs1, hsl, e⟩ | e | ⟨s, hs, hs1, hsl, e⟩ <;>
  rcases ht'.split hm hm1 with ⟨s', hs', hs1', hsl', e'⟩ | e' | ⟨s', hs', hs1', hsl', e'⟩ <;>
  rw [e] at hz <;> rw [e'] at he
  · obtain rfl := h.over_cap_unique (h.over_cap ht.1 ht.2.1 hc hs hs1 hz)
      (h.over_cap ht'.1 ht'.2.1 hc' hs' hs1' he)
    rcases hs1.eq_or_lt with h1 | h1
    · exact Or.inl ⟨hsl h1, Or.inl rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h.same_side hvw hxy ht ht' h1 hs' hs1' hc hc'
        (hz.symm.trans he)⟩))
  · exact absurd (h.over_cap ht.1 ht.2.1 hc hs hs1 hz) (h.not_over_cap hxy ht' hc' he)
  · obtain rfl := h.over_cap_unique (h.over_cap ht.1 ht.2.1 hc hs hs1 hz)
      (h.over_cap ht'.1 ht'.2.2.1 hc' hs' hs1' he)
    rcases hs1.eq_or_lt with h1 | h1
    · exact Or.inl ⟨hsl h1, Or.inr rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, h.same_side hvw hxy.symm ht ht'.symm h1 hs' hs1' hc hc'
        (hz.symm.trans he)⟩))
  · exact absurd (h.over_cap ht'.1 ht'.2.1 hc' hs' hs1' he) (h.not_over_cap hvw ht hc hz)
  · have h1 : c = c' := by
      have := congrArg norm (hz.symm.trans he)
      rwa [norm_smul, norm_smul, ht.1, ht'.1, mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hc, abs_of_pos hc'] at this
    have h2 : t = t' := by
      have := hz.symm.trans he
      rw [← h1] at this
      exact smul_right_injective _ hc.ne' this
    subst h2
    have h3 : v = x ∨ v = y := by
      by_contra! h3
      exact (h.tangent_lt hxy ht' h3.1 h3.2).ne ht.2.1
    have h4 : w = x ∨ w = y := by
      by_contra! h3
      exact (h.tangent_lt hxy ht' h3.1 h3.2).ne ht.2.2.1
    have h5 := hvw.ne
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> simp_all
  · exact absurd (h.over_cap ht'.1 ht'.2.2.1 hc' hs' hs1' he) (h.not_over_cap hvw ht hc hz)
  · obtain rfl := h.over_cap_unique (h.over_cap ht.1 ht.2.2.1 hc hs hs1 hz)
      (h.over_cap ht'.1 ht'.2.1 hc' hs' hs1' he)
    rcases hs1.eq_or_lt with h1 | h1
    · exact Or.inr (Or.inl ⟨hsl h1, Or.inl rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h.same_side hvw.symm hxy ht.symm ht' h1 hs' hs1' hc hc'
        (hz.symm.trans he), rfl⟩))
  · exact absurd (h.over_cap ht.1 ht.2.2.1 hc hs hs1 hz) (h.not_over_cap hxy ht' hc' he)
  · obtain rfl := h.over_cap_unique (h.over_cap ht.1 ht.2.2.1 hc hs hs1 hz)
      (h.over_cap ht'.1 ht'.2.2.1 hc' hs' hs1' he)
    rcases hs1.eq_or_lt with h1 | h1
    · exact Or.inr (Or.inl ⟨hsl h1, Or.inr rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.same_side hvw.symm hxy.symm ht.symm ht'.symm h1 hs' hs1' hc
        hc' (hz.symm.trans he), rfl⟩))

end TangentGraph

end

end PseudolineNOver3LowerBou
