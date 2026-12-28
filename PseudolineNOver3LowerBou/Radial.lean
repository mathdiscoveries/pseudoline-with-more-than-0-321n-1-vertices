/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Graph
public import PseudolineNOver3LowerBou.Tangent
public import PseudolineNOver3LowerBou.Separate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The curves of an edge-tangent polyhedron

Each curve of a curve system runs along edges of its edge-tangent polyhedron. A linear
isometry that realises the involution of the system moves each curve half a period along
itself and fixes none of its points.
-/

public section

open Set

namespace PseudolineNOver3LowerBou

namespace CurveSystem

variable {n : ℕ} {V : Type} (S : CurveSystem n V)

/-- The closed curve along the edges that belong to curve `i`. -/
@[expose] noncomputable def radial (p : V → E3) (i : Fin n) (t : ℝ) : E3 :=
  (1 - Int.fract t) • p (S.P i ⌊t⌋) + Int.fract t • p (S.P i (⌊t⌋ + 1))

/-- A linear isometry that realises the involution of the system on an edge-tangent
polyhedron. -/
structure Realizes (p : V → E3) (T : E3 →ₗ[ℝ] E3) : Prop where
  tangentGraph : TangentGraph S.graph p
  norm_map : ∀ x, ‖T x‖ = ‖x‖
  map_map : ∀ x, T (T x) = x
  map_vertex : ∀ v, T (p v) = p (S.neg v)

variable {S} {p : V → E3}

theorem radial_int (i : Fin n) (m : ℤ) : S.radial p i m = p (S.P i m) := by
  simp [radial]

theorem radial_eq (i : Fin n) {j : ℤ} {t : ℝ} (h : (j : ℝ) ≤ t) (h' : t ≤ j + 1) :
    S.radial p i t = (1 - (t - j)) • p (S.P i j) + (t - j) • p (S.P i (j + 1)) := by
  rcases h'.eq_or_lt with h' | h'
  · have : t = ((j + 1 : ℤ) : ℝ) := by push_cast; exact h'
    rw [this, radial_int]
    push_cast
    simp
  · have h1 : ⌊t⌋ = j := Int.floor_eq_iff.2 ⟨h, h'⟩
    rw [radial, Int.fract, h1]

theorem locallyFinite_unit : LocallyFinite fun j : ℤ => Icc (j : ℝ) (j + 1) := by
  intro x
  refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  refine (Set.finite_Icc (⌊x⌋ - 3) (⌊x⌋ + 3)).subset ?_
  rintro j ⟨y, ⟨h1, h2⟩, h3, h4⟩
  have h5 := Int.floor_le x
  have h6 := Int.lt_floor_add_one x
  constructor
  · have : ((⌊x⌋ - 3 : ℤ) : ℝ) ≤ j := by push_cast; linarith
    exact_mod_cast this
  · have : (j : ℝ) ≤ ((⌊x⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

theorem continuous_radial (i : Fin n) : Continuous (S.radial p i) := by
  refine locallyFinite_unit.continuous ?_ (fun j => isClosed_Icc) fun j => ?_
  · refine eq_univ_of_forall fun t => mem_iUnion.2 ⟨⌊t⌋, Int.floor_le t, ?_⟩
    exact (Int.lt_floor_add_one t).le
  · refine ContinuousOn.congr (f := fun t : ℝ =>
      (1 - (t - j)) • p (S.P i j) + (t - j) • p (S.P i (j + 1))) (by fun_prop) ?_
    exact fun t ht => radial_eq i ht.1 ht.2

theorem radial_ne_zero (h : TangentGraph S.graph p) (i : Fin n) (t : ℝ) :
    S.radial p i t ≠ 0 := by
  obtain ⟨τ, -, h1, h2, -⟩ := h.tangent _ _ (S.adj_succ i ⌊t⌋)
  intro h0
  have := congrArg (inner ℝ τ) h0
  rw [radial, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2,
    inner_zero_right] at this
  linarith

/-- Curves of the system meet only at common vertices. -/
theorem radial_meet [Fintype V] (h : TangentGraph S.graph p) {i j : Fin n} (hij : i ≠ j)
    {s t c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (he : c • S.radial p i s = c' • S.radial p j t) :
    ∃ m : ℤ, s = m ∧ S.P i m ∈ range (S.P j) := by
  have h0 := Int.floor_add_fract s
  rcases h.edge_meet (S.adj_succ i ⌊s⌋) (S.adj_succ j ⌊t⌋) (Int.fract_nonneg s)
    (Int.fract_lt_one s).le (Int.fract_nonneg t) (Int.fract_lt_one t).le hc hc' he with
    ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨⌊s⌋, by rw [h1, add_zero] at h0; exact h0.symm, ?_⟩
    rcases h2 with h2 | h2 <;> rw [h2] <;> exact ⟨_, rfl⟩
  · exact absurd h1 (Int.fract_lt_one s).ne
  · exact absurd (S.curve_eq (by rw [h1]; exact ⟨_, rfl⟩) (by rw [h2]; exact ⟨_, rfl⟩)) hij
  · exact absurd (S.curve_eq (by rw [h1]; exact ⟨_, rfl⟩) (by rw [h2]; exact ⟨_, rfl⟩)) hij

theorem radial_off [Fintype V] (h : TangentGraph S.graph p) {i j : Fin n} (hij : i ≠ j) {s : ℝ}
    (hs : ∀ m : ℤ, s = m → S.P i m ∉ range (S.P j)) :
    S.radial p i s ∈ OffCone (S.radial p j) := by
  refine ⟨radial_ne_zero h i s, fun t c hc he => ?_⟩
  obtain ⟨m, h1, h2⟩ := radial_meet h hij one_pos hc ((one_smul ℝ _).trans he)
  exact hs m h1 h2

theorem not_off {i j : Fin n} {m : ℤ} (hm : S.P i m ∈ range (S.P j)) :
    S.radial p i m ∉ OffCone (S.radial p j) := by
  obtain ⟨l, hl⟩ := hm
  intro h
  exact h.2 l 1 one_pos (by rw [one_smul, radial_int, radial_int, hl])

namespace Realizes

variable {T : E3 →ₗ[ℝ] E3} (hT : S.Realizes p T)
include hT

theorem inner_map (x y : E3) : inner ℝ (T x) (T y) = inner ℝ x y := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
    hT.norm_map, hT.norm_map, hT.norm_map]

theorem inner_map_right (x y : E3) : inner ℝ x (T y) = inner ℝ (T x) y := by
  rw [← hT.inner_map x (T y), hT.map_map]

theorem radial_add (i : Fin n) (t : ℝ) : S.radial p i (t + S.k i) = T (S.radial p i t) := by
  rw [radial, Int.fract_add_natCast, Int.floor_add_natCast, add_right_comm, S.P_add, S.P_add,
    radial, map_add, map_smul, map_smul, hT.map_vertex, hT.map_vertex]

theorem radial_ne [Fintype V] (i : Fin n) (t : ℝ) : T (S.radial p i t) ≠ S.radial p i t := by
  intro he
  have hv := S.adj_succ i ⌊t⌋
  have h1 := Int.fract_nonneg t
  have h2 := (Int.fract_lt_one t).le
  have he' : (1 : ℝ) • ((1 - Int.fract t) • p (S.neg (S.P i ⌊t⌋)) +
      Int.fract t • p (S.neg (S.P i (⌊t⌋ + 1)))) =
      (1 : ℝ) • ((1 - Int.fract t) • p (S.P i ⌊t⌋) + Int.fract t • p (S.P i (⌊t⌋ + 1))) := by
    rw [one_smul, one_smul, ← hT.map_vertex, ← hT.map_vertex, ← map_smul, ← map_smul, ← map_add]
    exact he
  rcases hT.tangentGraph.edge_meet (S.adj_neg hv) hv h1 h2 h1 h2 one_pos one_pos he' with
    ⟨-, h | h⟩ | ⟨-, h | h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact S.neg_ne _ h
  · exact S.adj_ne_neg hv h.symm
  · exact S.adj_ne_neg hv (by rw [← h, S.neg_neg])
  · exact S.neg_ne _ h
  · exact S.neg_ne _ h
  · exact S.adj_ne_neg hv h.symm

/-- Needed for the poles `u` and `-u` of a half-turn, which are nonzero and fixed by it. -/
theorem off_of_fixed [Fintype V] (i : Fin n) {x : E3} (hx : x ≠ 0) (hx' : T x = x) :
    x ∈ OffCone (S.radial p i) := by
  refine ⟨hx, fun t c hc h => hT.radial_ne i t ?_⟩
  rw [h, map_smul] at hx'
  exact smul_right_injective _ hc.ne' hx'

theorem off_map {i : Fin n} {x : E3} (hx : x ∈ OffCone (S.radial p i)) :
    T x ∈ OffCone (S.radial p i) := by
  refine ⟨fun h => hx.1 ?_, fun t c hc h => hx.2 (t + S.k i) c hc ?_⟩
  · rw [← hT.map_map x, h, map_zero]
  · rw [hT.radial_add, ← map_smul, ← h, hT.map_map]

theorem isOpen_off (i : Fin n) : IsOpen (OffCone (S.radial p i)) := by
  have hc := continuous_radial (S := S) (p := p) i
  have h0 := radial_ne_zero hT.tangentGraph i
  let A : ℝ → E3 := fun t => ‖S.radial p i t‖⁻¹ • S.radial p i t
  have hA : Continuous A := (hc.norm.inv₀ fun t => norm_ne_zero_iff.2 (h0 t)).smul hc
  have hper : Function.Periodic A (S.k i + S.k i) := by
    intro t
    simp only [A, ← add_assoc, hT.radial_add, hT.map_map]
  have hk : (0 : ℝ) < S.k i + S.k i := by
    have := S.two_le i
    positivity
  have hcl : IsClosed (range A) := (hper.compact_of_continuous hk.ne' hA).isClosed
  have hO : OffCone (S.radial p i) =
      {x | x ≠ 0} ∩ (fun x : E3 => ‖x‖⁻¹ • x) ⁻¹' (range A)ᶜ := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro ⟨t, ht⟩
      have hx := norm_pos_iff.2 h1
      have hq := norm_pos_iff.2 (h0 t)
      refine h2 t (‖x‖ * ‖S.radial p i t‖⁻¹) (by positivity) ?_
      rw [mul_smul]
      change x = ‖x‖ • A t
      rw [ht, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun t c hc he => h2 ⟨t, ?_⟩⟩
      have hq := norm_pos_iff.2 (h0 t)
      simp only [A]
      rw [he, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
      congr 1
      field_simp
  rw [hO]
  refine ContinuousOn.isOpen_inter_preimage (fun x hx => ?_) isOpen_ne hcl.isOpen_compl
  exact ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul
    continuousAt_id).continuousWithinAt

end Realizes

end CurveSystem

end PseudolineNOver3LowerBou
