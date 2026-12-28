/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex polyhedra seen from their vertices

`ConvexGraph G p` records what is used about a convex polyhedron with vertices `p v` and graph `G`:
every vertex, and every edge, is cut out by a supporting plane, and the points are not coplanar.
An edge-tangent polyhedron has these properties. The main result is `ConvexGraph.le_of_adj`: a
linear function which is largest at `p v` among the neighbours of `v` is largest there among all
vertices.
-/

public section

namespace PseudolineNOver3LowerBou

open Set Filter Topology

/-- Conditions on supporting planes for the points `p v` and the graph `G`, and the condition that
the points are not coplanar. For a finite `V` they say that the points are the vertices of a
three-dimensional convex polyhedron with graph `G`. -/
structure ConvexGraph {V : Type} (G : SimpleGraph V) (p : V → E3) : Prop where
  /-- Each vertex is cut out by a supporting plane. -/
  sep : ∀ v, ∃ g : E3, ∀ x, x ≠ v → inner ℝ g (p x) < inner ℝ g (p v)
  /-- The edges are the pairs of vertices cut out by a supporting plane. -/
  adj : ∀ v w, v ≠ w → (G.Adj v w ↔ ∃ a : E3, inner ℝ a (p v) = inner ℝ a (p w) ∧
    ∀ x, x ≠ v → x ≠ w → inner ℝ a (p x) < inner ℝ a (p v))
  /-- The vertices are not coplanar. -/
  solid : ∀ (a : E3) (c : ℝ), (∀ x, inner ℝ a (p x) = c) → a = 0

section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → E3}

omit [Fintype V] in
theorem ConvexGraph.injective (h : ConvexGraph G p) : Function.Injective p := by
  intro x y hxy
  by_contra hne
  obtain ⟨g, hg⟩ := h.sep y
  have := hg x hne
  rw [hxy] at this
  exact lt_irrefl _ this

omit [Fintype V] in
/-- No vertex lies in the segment between two others. -/
theorem ConvexGraph.notMem_segment (h : ConvexGraph G p) {x v w : V} (hv : v ≠ x) (hw : w ≠ x) :
    p x ∉ segment ℝ (p v) (p w) := by
  rintro ⟨s, t, hs, ht, hst, hx⟩
  obtain ⟨g, hg⟩ := h.sep x
  have h1 := hg v hv
  have h2 := hg w hw
  have h3 : inner ℝ g (p x) = s * inner ℝ g (p v) + t * inner ℝ g (p w) := by
    rw [← hx, inner_add_right, inner_smul_right, inner_smul_right]
  have h4 : s * (inner ℝ g (p x) - inner ℝ g (p v))
      + t * (inner ℝ g (p x) - inner ℝ g (p w)) = 0 := by
    linear_combination (inner ℝ g (p x)) * hst + h3
  rcases hs.eq_or_lt with rfl | hs'
  · have : t = 1 := by linarith
    subst this
    linarith
  · have a1 := mul_pos hs' (sub_pos.2 h1)
    have a2 := mul_nonneg ht (sub_pos.2 h2).le
    linarith

omit [Fintype V] in
/-- A linear function bounded on the vertices is bounded on their hull, and a hull point where the
bound is reached at two vertices only lies in the segment between them. -/
theorem hull_face {a : E3} {v w : V} (hvw : inner ℝ a (p v) = inner ℝ a (p w))
    (hlt : ∀ x, x ≠ v → x ≠ w → inner ℝ a (p x) < inner ℝ a (p v)) {z : E3}
    (hz : z ∈ convexHull ℝ (range p)) :
    inner ℝ a z ≤ inner ℝ a (p v) ∧
      (inner ℝ a z = inner ℝ a (p v) → z ∈ segment ℝ (p v) (p w)) := by
  have hc : Convex ℝ {z : E3 | inner ℝ a z ≤ inner ℝ a (p v) ∧
      (inner ℝ a z = inner ℝ a (p v) → z ∈ segment ℝ (p v) (p w))} := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ s t hs ht hst
    have h3 : inner ℝ a (s • x + t • y) = s * inner ℝ a x + t * inner ℝ a y := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    have b1 := mul_nonneg hs (sub_nonneg.2 hx)
    have b2 := mul_nonneg ht (sub_nonneg.2 hy)
    have h4 : inner ℝ a (p v) - inner ℝ a (s • x + t • y) =
        s * (inner ℝ a (p v) - inner ℝ a x) + t * (inner ℝ a (p v) - inner ℝ a y) := by
      rw [h3]
      linear_combination (- inner ℝ a (p v)) * hst
    refine ⟨by linarith, fun he => ?_⟩
    rcases hs.eq_or_lt with rfl | hs'
    · obtain rfl : t = 1 := by linarith
      simp only [zero_smul, one_smul, zero_add] at he ⊢
      exact hy' he
    rcases ht.eq_or_lt with rfl | ht'
    · obtain rfl : s = 1 := by linarith
      simp only [zero_smul, one_smul, add_zero] at he ⊢
      exact hx' he
    have c1 : s * (inner ℝ a (p v) - inner ℝ a x) = 0 := by linarith
    have c2 : t * (inner ℝ a (p v) - inner ℝ a y) = 0 := by linarith
    have d1 := (mul_eq_zero.1 c1).resolve_left hs'.ne'
    have d2 := (mul_eq_zero.1 c2).resolve_left ht'.ne'
    exact convex_segment _ _ (hx' (by linarith)) (hy' (by linarith)) hs ht hst
  refine convexHull_min ?_ hc hz
  rintro _ ⟨x, rfl⟩
  by_cases h1 : x = v
  · subst h1
    exact ⟨le_rfl, fun _ => left_mem_segment _ _ _⟩
  by_cases h2 : x = w
  · subst h2
    exact ⟨hvw.ge, fun _ => right_mem_segment _ _ _⟩
  · exact ⟨(hlt x h1 h2).le, fun h => absurd h (hlt x h1 h2).ne⟩

/-- An edge-tangent polyhedron is a convex polyhedron. -/
theorem IsEdgeTangentPolyhedron.convexGraph (h : IsEdgeTangentPolyhedron G p) :
    ConvexGraph G p := by
  have hsep : ∀ v, ∃ g : E3, ∀ x, x ≠ v → inner ℝ g (p x) < inner ℝ g (p v) := by
    intro v
    have hv : p v ∈ (convexHull ℝ (range p)).extremePoints ℝ := by
      rw [h.extremePoints_eq]
      exact mem_range_self v
    rw [Convex.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff (𝕜 := ℝ)
      (convex_convexHull ℝ (range p))] at hv
    have hfin : (p '' {x | x ≠ v}).Finite := Set.toFinite _
    have hnot : p v ∉ convexHull ℝ (p '' {x | x ≠ v}) := by
      intro hm
      refine hv.2 (convexHull_mono ?_ hm)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨subset_convexHull ℝ _ (mem_range_self x), fun he => hx (h.injective he)⟩
    obtain ⟨l, u, hl, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      (hfin.isClosed_convexHull ℝ) hnot
    refine ⟨(InnerProductSpace.toDual ℝ E3).symm l, fun x hx => ?_⟩
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    exact (hl _ (subset_convexHull ℝ _ ⟨x, hx, rfl⟩)).trans hu
  refine ⟨hsep, fun v w hvw => ?_, ?_⟩
  · rw [h.adj_iff v w hvw]
    constructor
    · intro he
      obtain ⟨l, hl⟩ := he ⟨_, left_mem_segment ℝ (p v) (p w)⟩
      have h1 : ∀ z ∈ segment ℝ (p v) (p w), ∀ x, l (p x) ≤ l z := by
        intro z hz x
        rw [hl] at hz
        exact hz.2 _ (subset_convexHull ℝ _ (mem_range_self x))
      have hv := h1 _ (left_mem_segment ℝ (p v) (p w))
      have hw := h1 _ (right_mem_segment ℝ (p v) (p w))
      refine ⟨(InnerProductSpace.toDual ℝ E3).symm l, ?_, fun x hxv hxw => ?_⟩
      · rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
        exact le_antisymm (hw v) (hv w)
      · rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
        refine lt_of_le_of_ne (hv x) fun heq => ?_
        have hmem : p x ∈ segment ℝ (p v) (p w) := by
          rw [hl]
          refine ⟨subset_convexHull ℝ _ (mem_range_self x), ?_⟩
          have hvm := left_mem_segment ℝ (p v) (p w)
          rw [hl] at hvm
          rw [heq]
          exact hvm.2
        obtain ⟨g, hg⟩ := hsep x
        obtain ⟨s, t, hs, ht, hst, hx⟩ := hmem
        have a1 := hg v (Ne.symm hxv)
        have a2 := hg w (Ne.symm hxw)
        have h3 : inner ℝ g (p x) = s * inner ℝ g (p v) + t * inner ℝ g (p w) := by
          rw [← hx, inner_add_right, inner_smul_right, inner_smul_right]
        have h4 : s * (inner ℝ g (p x) - inner ℝ g (p v))
            + t * (inner ℝ g (p x) - inner ℝ g (p w)) = 0 := by
          linear_combination (inner ℝ g (p x)) * hst + h3
        rcases hs.eq_or_lt with rfl | hs'
        · obtain rfl : t = 1 := by linarith
          linarith
        · have b1 := mul_pos hs' (sub_pos.2 a1)
          have b2 := mul_nonneg ht (sub_pos.2 a2).le
          linarith
    · rintro ⟨a, hvw', hlt⟩ -
      refine ⟨InnerProductSpace.toDual ℝ E3 a, ?_⟩
      have hvm : p v ∈ convexHull ℝ (range p) := subset_convexHull ℝ _ (mem_range_self v)
      have hwm : p w ∈ convexHull ℝ (range p) := subset_convexHull ℝ _ (mem_range_self w)
      ext z
      simp only [InnerProductSpace.toDual_apply_apply, mem_sep_iff]
      constructor
      · intro hz
        refine ⟨(convex_convexHull ℝ _).segment_subset hvm hwm hz, fun y hy => ?_⟩
        refine (hull_face hvw' hlt hy).1.trans (le_of_eq ?_)
        obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
        rw [inner_add_right, inner_smul_right, inner_smul_right, ← hvw', ← add_mul, hst, one_mul]
      · rintro ⟨hz, hmax⟩
        have hf := hull_face hvw' hlt hz
        exact hf.2 (le_antisymm hf.1 (hmax _ hvm))
  · intro a c hac
    by_contra ha
    obtain ⟨o, ho⟩ := h.solid
    have hle : ∀ z ∈ convexHull ℝ (range p), inner ℝ a z = c := by
      intro z hz
      have hconv : Convex ℝ {z : E3 | inner ℝ a z = c} := by
        intro x hx y hy s t _ _ hst
        simp only [mem_ofPred_eq] at hx hy ⊢
        rw [inner_add_right, inner_smul_right, inner_smul_right, hx, hy, ← add_mul, hst, one_mul]
      exact convexHull_min (by rintro _ ⟨x, rfl⟩; exact hac x) hconv hz
    have hcont : Tendsto (fun s : ℝ => o + s • a) (𝓝 0) (𝓝 o) := by
      have : Continuous fun s : ℝ => o + s • a := by fun_prop
      simpa using this.tendsto 0
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, o + s • a ∈ convexHull ℝ (range p) :=
      (hcont.eventually (mem_interior_iff_mem_nhds.1 ho)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := (hev.and self_mem_nhdsWithin).exists
    have h1 := hle _ hs
    have h2 := hle _ (interior_subset ho)
    rw [inner_add_right, inner_smul_right, h2, real_inner_self_eq_norm_sq] at h1
    have h3 : 0 < s * ‖a‖ ^ 2 := mul_pos hs0 (by positivity)
    linarith

/-- Among finitely many different points, some point where `u` is largest is cut out by a
supporting plane. -/
theorem exists_max_exposed {ι : Type} [Fintype ι] [Nonempty ι] {e : ι → E3}
    (he : Function.Injective e) (u : E3) :
    ∃ x, (∀ y, inner ℝ u (e y) ≤ inner ℝ u (e x)) ∧
      ∃ h : E3, ∀ y, y ≠ x → inner ℝ h (e y) < inner ℝ h (e x) := by
  classical
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun y => inner ℝ u (e y)) Finset.univ_nonempty
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun y => inner ℝ u (e y) = inner ℝ u (e x0)) (fun y => ‖e y‖)
    ⟨x0, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hmax hx0
  have hev : ∀ᶠ N : ℝ in atTop, ∀ y, y ≠ x →
      inner ℝ (N • u + e x) (e y) < inner ℝ (N • u + e x) (e x) := by
    rw [eventually_all]
    intro y
    by_cases hyx : y = x
    · exact Eventually.of_forall fun N h => absurd hyx h
    rcases (hx0 y trivial).eq_or_lt with hy | hy
    · refine Eventually.of_forall fun N _ => ?_
      have h1 := hmax y hy
      have h2 : 0 < ‖e x - e y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hyx (he h).symm)
      have h3 := norm_sub_sq_real (e x) (e y)
      have h4 : ‖e y‖ ^ 2 ≤ ‖e x‖ ^ 2 := by gcongr
      have h5 : 0 < ‖e x - e y‖ ^ 2 := by positivity
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, hx, hy,
        real_inner_self_eq_norm_sq]
      linarith
    · have h1 : 0 < inner ℝ u (e x) - inner ℝ u (e y) := by rw [hx]; linarith
      filter_upwards [(tendsto_id.atTop_mul_const h1).eventually_gt_atTop
        (inner ℝ (e x) (e y) - inner ℝ (e x) (e x))] with N hN _
      simp only [id] at hN
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      linarith
  obtain ⟨N, hN⟩ := hev.exists
  exact ⟨x, fun y => by rw [hx]; exact hx0 y trivial, _, hN⟩

omit [Fintype V] in
/-- Two vertices are not seen in the same direction from a third one. -/
theorem ConvexGraph.not_parallel (h : ConvexGraph G p) {v x y : V} (hx : x ≠ v) (hy : y ≠ v)
    (hxy : x ≠ y) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    s • (p x - p v) ≠ t • (p y - p v) := by
  intro heq
  wlog hst : s ≤ t generalizing x y s t
  · exact this hy hx hxy.symm ht hs heq.symm (le_of_not_ge hst)
  refine h.notMem_segment (x := y) (v := x) (w := v) hxy (Ne.symm hy)
    ⟨s / t, 1 - s / t, by positivity, ?_, by ring, ?_⟩
  · rw [sub_nonneg, div_le_one ht]
    exact hst
  · have h1 : p y - p v = (s / t) • (p x - p v) := by
      rw [div_eq_inv_mul, mul_smul, heq, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    have h2 : p y = p v + (s / t) • (p x - p v) := by rw [← h1]; abel
    rw [h2]
    module

/-- A linear function that is largest at `p v` among the neighbours of `v` is largest there among
all vertices. -/
theorem ConvexGraph.le_of_adj (h : ConvexGraph G p) {v : V} {u : E3}
    (hu : ∀ w, G.Adj v w → inner ℝ u (p w) ≤ inner ℝ u (p v)) (x : V) :
    inner ℝ u (p x) ≤ inner ℝ u (p v) := by
  classical
  by_contra! hx
  have hxv : x ≠ v := by
    rintro rfl
    exact lt_irrefl _ hx
  obtain ⟨g, hg⟩ := h.sep v
  have hk : ∀ y : {y // y ≠ v}, 0 < inner ℝ g (p v) - inner ℝ g (p y) :=
    fun y => sub_pos.2 (hg y y.2)
  have : Nonempty {y // y ≠ v} := ⟨⟨x, hxv⟩⟩
  let e : {y // y ≠ v} → E3 := fun y =>
    (inner ℝ g (p v) - inner ℝ g (p y))⁻¹ • (p y - p v)
  have he : Function.Injective e := by
    intro y z hyz
    by_contra hne
    exact h.not_parallel y.2 z.2 (fun h => hne (Subtype.ext h)) (inv_pos.2 (hk y))
      (inv_pos.2 (hk z)) hyz
  obtain ⟨z, hz, b, hb⟩ := exists_max_exposed he u
  have hval : ∀ (c : E3) (y : {y // y ≠ v}), inner ℝ c (p y) - inner ℝ c (p v) =
      (inner ℝ g (p v) - inner ℝ g (p y)) * inner ℝ c (e y) := by
    intro c y
    simp only [e]
    rw [inner_smul_right, inner_sub_right, mul_inv_cancel_left₀ (hk y).ne']
  have hadj : G.Adj v z := by
    rw [h.adj v z (Ne.symm z.2)]
    have hv2 : ∀ y : {y // y ≠ v}, inner ℝ (b + (inner ℝ b (e z)) • g) (p y)
        - inner ℝ (b + (inner ℝ b (e z)) • g) (p v) =
        (inner ℝ g (p v) - inner ℝ g (p y)) * (inner ℝ b (e y) - inner ℝ b (e z)) := by
      intro y
      have := hval b y
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      linear_combination this
    refine ⟨b + (inner ℝ b (e z)) • g, ?_, fun y hyv hyz => ?_⟩
    · have := hv2 z
      rw [sub_self, mul_zero] at this
      linarith
    · have h1 := hv2 ⟨y, hyv⟩
      have h2 := mul_neg_of_pos_of_neg (hk ⟨y, hyv⟩)
        (sub_neg.2 (hb ⟨y, hyv⟩ fun h => hyz (congrArg Subtype.val h)))
      simp only at h1 h2
      linarith
  have h1 := hu z hadj
  have h2 := hval u z
  have h3 := hval u ⟨x, hxv⟩
  have h4 : 0 < inner ℝ u (e ⟨x, hxv⟩) := by
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos (hk ⟨x, hxv⟩).le hle
    simp only at h3 this
    linarith
  have h5 := mul_pos (hk z) (h4.trans_le (hz _))
  linarith

/-- The strict form of `ConvexGraph.le_of_adj`. -/
theorem ConvexGraph.lt_of_adj (h : ConvexGraph G p) {v : V} {u : E3}
    (hu : ∀ w, G.Adj v w → inner ℝ u (p w) < inner ℝ u (p v)) (x : V) (hx : x ≠ v) :
    inner ℝ u (p x) < inner ℝ u (p v) := by
  obtain ⟨g, hg⟩ := h.sep v
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ w, G.Adj v w →
      inner ℝ (u - s • g) (p w) ≤ inner ℝ (u - s • g) (p v) := by
    rw [eventually_all]
    intro w
    by_cases hw : G.Adj v w
    · have hc : Continuous fun s : ℝ => inner ℝ (u - s • g) (p v) - inner ℝ (u - s • g) (p w) := by
        fun_prop
      have h0 := hc.tendsto 0
      simp only [zero_smul, sub_zero] at h0
      filter_upwards [(h0.eventually (lt_mem_nhds (sub_pos.2 (hu w hw)))).filter_mono
        nhdsWithin_le_nhds] with s hs _
      linarith
    · exact Eventually.of_forall fun s h => absurd h hw
  obtain ⟨s, hs, hs0⟩ := (hev.and self_mem_nhdsWithin).exists
  have h1 := h.le_of_adj hs x
  rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left] at h1
  simp only [conj_trivial] at h1
  have h2 := mul_pos (show (0 : ℝ) < s from hs0) (sub_pos.2 (hg x hx))
  linarith

omit [Fintype V] in
theorem ConvexGraph.nonempty (h : ConvexGraph G p) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  have := h.solid (EuclideanSpace.single 0 1) 0 (fun x => hV.elim x)
  have h2 := congrArg (fun z : E3 => z 0) this
  simp at h2

/-- Every vertex has a neighbour. -/
theorem ConvexGraph.exists_adj (h : ConvexGraph G p) (v : V) : ∃ w, G.Adj v w := by
  by_contra! hv
  have h0 : ∀ u : E3, ∀ x, inner ℝ u (p x) ≤ inner ℝ u (p v) := fun u x =>
    h.le_of_adj (fun w hw => absurd hw (hv w)) x
  have := h.solid (EuclideanSpace.single 0 1) (inner ℝ (EuclideanSpace.single 0 1) (p v))
    (fun x => le_antisymm (h0 _ x) (by
      have := h0 (-EuclideanSpace.single 0 1) x
      rw [inner_neg_left, inner_neg_left] at this
      linarith))
  have h2 := congrArg (fun z : E3 => z 0) this
  simp at h2

/-- Some linear function is nonzero at each of finitely many nonzero vectors. -/
theorem exists_generic (s : Finset E3) (h0 : (0 : E3) ∉ s) :
    ∃ f : E3, ∀ d ∈ s, inner ℝ f d ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨f, hf⟩ := ih fun h => h0 (Finset.mem_insert_of_mem h)
    have ha0 : a ≠ 0 := fun h => h0 (by simp [h])
    by_cases hfa : inner ℝ f a = 0
    · have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d ∈ s, inner ℝ (f + t • a) d ≠ 0 := by
        rw [Filter.eventually_all_finset]
        intro d hd
        have hc : Continuous fun t : ℝ => inner ℝ (f + t • a) d := by fun_prop
        have h1 := hc.tendsto 0
        simp only [zero_smul, add_zero] at h1
        exact (h1.eventually (isOpen_ne.mem_nhds (hf d hd))).filter_mono nhdsWithin_le_nhds
      obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
      refine ⟨f + t • a, fun d hd => ?_⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      · rw [inner_add_left, hfa, inner_smul_left, real_inner_self_eq_norm_sq, zero_add]
        exact (mul_pos (show (0 : ℝ) < t from ht0) (by positivity)).ne'
      · exact ht d hd
    · refine ⟨f, fun d hd => ?_⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact hfa
      · exact hf d hd

/-- A linear function on homogeneous coordinates. -/
theorem exists_affine (f : (E3 × ℝ) →ₗ[ℝ] ℝ) :
    ∃ (a : E3) (c : ℝ), ∀ z : E3 × ℝ, f z = inner ℝ a z.1 - c * z.2 := by
  refine ⟨(InnerProductSpace.toDual ℝ E3).symm
    (LinearMap.toContinuousLinearMap (f ∘ₗ LinearMap.inl ℝ E3 ℝ)), - f (0, 1), fun z => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.inl_apply]
  have h1 : z = (z.1, 0) + z.2 • ((0 : E3), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [h1, map_add, map_smul]
  rw [smul_eq_mul]
  ring

omit [Fintype V] in
/-- The supporting planes are carried along by a projective transformation. -/
theorem exists_transport {p p' : V → E3} (Λ : (E3 × ℝ) ≃ₗ[ℝ] (E3 × ℝ)) {s : V → ℝ}
    (hs : ∀ v, 0 < s v) (hΛ : ∀ v, Λ (p v, 1) = s v • (p' v, 1)) (a : E3) (c : ℝ) :
    ∃ (a' : E3) (c' : ℝ), ∀ v, inner ℝ a' (p' v) - c' = (s v)⁻¹ * (inner ℝ a (p v) - c) := by
  let f : (E3 × ℝ) →ₗ[ℝ] ℝ := ((InnerProductSpace.toDual ℝ E3 a : E3 →L[ℝ] ℝ) : E3 →ₗ[ℝ] ℝ)
    ∘ₗ LinearMap.fst ℝ E3 ℝ - c • LinearMap.snd ℝ E3 ℝ
  have hf : ∀ z, f z = inner ℝ a z.1 - c * z.2 := by
    intro z
    simp [f, InnerProductSpace.toDual_apply_apply]
  obtain ⟨a', c', h⟩ := exists_affine (f ∘ₗ (Λ.symm : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ)))
  refine ⟨a', c', fun v => ?_⟩
  have h1 := h (p' v, 1)
  have h2 : Λ.symm (p' v, 1) = (s v)⁻¹ • (p v, 1) := by
    rw [LinearEquiv.symm_apply_eq, map_smul, hΛ, smul_smul, inv_mul_cancel₀ (hs v).ne', one_smul]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h2, map_smul, hf] at h1
  simp only [mul_one, smul_eq_mul] at h1
  exact h1.symm

omit [Fintype V] in
/-- A projective transformation that sends no vertex to infinity or beyond carries a convex
polyhedron to a convex polyhedron with the same graph. -/
theorem ConvexGraph.transport {p p' : V → E3} (h : ConvexGraph G p)
    (Λ : (E3 × ℝ) ≃ₗ[ℝ] (E3 × ℝ)) {s : V → ℝ}
    (hs : ∀ v, 0 < s v) (hΛ : ∀ v, Λ (p v, 1) = s v • (p' v, 1)) : ConvexGraph G p' := by
  have hs' : ∀ v, 0 < (s v)⁻¹ := fun v => inv_pos.2 (hs v)
  have hΛ' : ∀ v, Λ.symm (p' v, 1) = (s v)⁻¹ • (p v, 1) := fun v => by
    rw [LinearEquiv.symm_apply_eq, map_smul, hΛ, smul_smul, inv_mul_cancel₀ (hs v).ne', one_smul]
  have key : ∀ {q q' : V → E3} {r : V → ℝ} (Θ : (E3 × ℝ) ≃ₗ[ℝ] (E3 × ℝ)) (_ : ∀ v, 0 < r v)
      (_ : ∀ v, Θ (q v, 1) = r v • (q' v, 1)) (v w : V),
      (∃ a : E3, inner ℝ a (q v) = inner ℝ a (q w) ∧
        ∀ x, x ≠ v → x ≠ w → inner ℝ a (q x) < inner ℝ a (q v)) →
      ∃ a : E3, inner ℝ a (q' v) = inner ℝ a (q' w) ∧
        ∀ x, x ≠ v → x ≠ w → inner ℝ a (q' x) < inner ℝ a (q' v) := by
    rintro q q' r Θ hr hΘ v w ⟨a, ha, hlt⟩
    obtain ⟨a', c', h'⟩ := exists_transport Θ hr hΘ a (inner ℝ a (q v))
    have h1 := h' v
    have h2 := h' w
    rw [sub_self, mul_zero] at h1
    rw [← ha, sub_self, mul_zero] at h2
    refine ⟨a', by linarith, fun x hxv hxw => ?_⟩
    have h3 := h' x
    have h4 := mul_neg_of_pos_of_neg (inv_pos.2 (hr x)) (sub_neg.2 (hlt x hxv hxw))
    linarith
  refine ⟨fun v => ?_, fun v w hvw => ?_, fun a c hac => ?_⟩
  · obtain ⟨g, hg⟩ := h.sep v
    obtain ⟨a', c', h'⟩ := exists_transport Λ hs hΛ g (inner ℝ g (p v))
    have h1 := h' v
    rw [sub_self, mul_zero] at h1
    refine ⟨a', fun x hx => ?_⟩
    have h3 := h' x
    have h4 := mul_neg_of_pos_of_neg (hs' x) (sub_neg.2 (hg x hx))
    linarith
  · rw [h.adj v w hvw]
    exact ⟨key Λ hs hΛ v w, key Λ.symm hs' hΛ' v w⟩
  · let f : (E3 × ℝ) →ₗ[ℝ] ℝ := ((InnerProductSpace.toDual ℝ E3 a : E3 →L[ℝ] ℝ) : E3 →ₗ[ℝ] ℝ)
      ∘ₗ LinearMap.fst ℝ E3 ℝ - c • LinearMap.snd ℝ E3 ℝ
    have hf : ∀ z, f z = inner ℝ a z.1 - c * z.2 := by
      intro z
      simp [f, InnerProductSpace.toDual_apply_apply]
    obtain ⟨b, d, hb⟩ := exists_affine (f ∘ₗ (Λ : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ)))
    have hz : ∀ v, inner ℝ b (p v) = d := by
      intro v
      have h1 := hb (p v, 1)
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hΛ, map_smul, hf] at h1
      simp only [mul_one, smul_eq_mul, hac v, sub_self, mul_zero] at h1
      linarith
    have hb0 := h.solid b d hz
    obtain ⟨v⟩ := h.nonempty
    have hd0 : d = 0 := by rw [← hz v, hb0, inner_zero_left]
    have h2 := hb (Λ.symm (a, 0))
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hf, hb0, hd0]
      at h2
    simpa using h2

end

end PseudolineNOver3LowerBou
