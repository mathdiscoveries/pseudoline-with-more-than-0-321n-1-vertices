/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting incidences between vertices and pseudolines
-/

public section

namespace PseudolineNOver3LowerBou

namespace PseudolineArrangement

variable {n : ℕ} (A : PseudolineArrangement n)

theorem mem_vertices {v : RP2} :
    v ∈ A.vertices ↔ ∃ i j, i ≠ j ∧ v ∈ A.curve i ∧ v ∈ A.curve j := by
  unfold vertices
  rw [Set.Finite.mem_toFinset]
  rfl

/-- The pseudolines through a point, as a finite set. -/
@[expose] noncomputable def through (v : RP2) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i => v ∈ A.curve i

theorem mem_through {v : RP2} {i : Fin n} : i ∈ A.through v ↔ v ∈ A.curve i := by
  classical simp [through]

theorem card_through (v : RP2) : (A.through v).card = A.mult v := by
  unfold mult
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [mem_through]

/-- The vertices on one pseudoline, as a finite set. -/
@[expose] noncomputable def onLine (i : Fin n) : Finset RP2 := by
  classical exact A.vertices.filter fun v => v ∈ A.curve i

theorem mem_onLine {v : RP2} {i : Fin n} : v ∈ A.onLine i ↔ v ∈ A.vertices ∧ v ∈ A.curve i := by
  classical simp [onLine]

theorem card_onLine (i : Fin n) : (A.onLine i).card = A.vertsOn i := by
  unfold vertsOn
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [SetLike.mem_coe, mem_onLine, Set.mem_inter_iff, mem_vertices]
  rfl

/-- Two points common to the same two different pseudolines coincide. -/
theorem eq_of_mem {i j : Fin n} (hij : i ≠ j) {p q : RP2} (hp : p ∈ A.curve i)
    (hp' : p ∈ A.curve j) (hq : q ∈ A.curve i) (hq' : q ∈ A.curve j) : p = q := by
  obtain ⟨x, hx, -⟩ := A.cross i j hij
  have h1 : p ∈ ({x} : Set RP2) := hx ▸ ⟨hp, hp'⟩
  have h2 : q ∈ ({x} : Set RP2) := hx ▸ ⟨hq, hq'⟩
  exact h1.trans h2.symm

theorem exists_common {i j : Fin n} (hij : i ≠ j) : ∃ p, p ∈ A.curve i ∧ p ∈ A.curve j := by
  obtain ⟨x, hx, -⟩ := A.cross i j hij
  have h1 : x ∈ A.curve i ∩ A.curve j := hx ▸ rfl
  exact ⟨x, h1⟩

theorem two_le_mult {v : RP2} (hv : v ∈ A.vertices) : 2 ≤ A.mult v := by
  obtain ⟨i, j, hij, hi, hj⟩ := A.mem_vertices.1 hv
  rw [← card_through]
  exact Finset.one_lt_card.2 ⟨i, A.mem_through.2 hi, j, A.mem_through.2 hj, hij⟩

theorem sum_mult_eq :
    ∑ v ∈ A.vertices, (A.mult v : ℤ) * ((A.mult v : ℤ) - 1) = (n : ℤ) * ((n : ℤ) - 1) := by
  classical
  have h1 : ∀ m : ℕ, ((m * m - m : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    intro m
    rw [Nat.cast_sub (Nat.le_mul_self m)]
    push_cast
    ring
  have h2 : ((Finset.univ : Finset (Fin n)).offDiag).card =
      ∑ v ∈ A.vertices, ((A.through v).offDiag).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨i, j⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_biUnion, mem_through]
      constructor
      · intro hij
        obtain ⟨p, hp, hp'⟩ := A.exists_common hij
        exact ⟨p, A.mem_vertices.2 ⟨i, j, hij, hp, hp'⟩, hp, hp', hij⟩
      · rintro ⟨p, -, -, -, h⟩
        exact h
    · intro v _ w _ hvw
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨i, j⟩ h h'
      simp only [Finset.mem_offDiag, mem_through] at h h'
      exact hvw (A.eq_of_mem h.2.2 h.1 h.2.1 h'.1 h'.2.1)
  have h3 := congrArg (Nat.cast : ℕ → ℤ) h2
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, h1, Nat.cast_sum] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.offDiag_card, card_through, h1]

/-- Summing over incidences by vertices or by pseudolines gives the same. -/
theorem sum_mult_mul (f : RP2 → ℝ) :
    ∑ v ∈ A.vertices, (A.mult v : ℝ) * f v = ∑ i, ∑ v ∈ A.onLine i, f v := by
  classical
  have h1 : ∀ i, ∑ v ∈ A.onLine i, f v =
      ∑ v ∈ A.vertices, if v ∈ A.curve i then f v else 0 := by
    intro i
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp [mem_onLine]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← card_through]
  congr 3

/-- If the pseudolines are not concurrent, every one of them contains at least two vertices. -/
theorem two_le_vertsOn (hn : 2 ≤ n) (h : ¬ A.IsPencil) (i : Fin n) : 2 ≤ A.vertsOn i := by
  classical
  rw [← card_onLine]
  by_contra hcon
  push Not at hcon
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨p, hp, hp'⟩ := A.exists_common hj.symm
  refine h ⟨p, fun k => ?_⟩
  by_cases hk : k = i
  · rw [hk]; exact hp
  obtain ⟨q, hq, hq'⟩ := A.exists_common (Ne.symm hk)
  have h1 : p ∈ A.onLine i := A.mem_onLine.2 ⟨A.mem_vertices.2 ⟨i, j, hj.symm, hp, hp'⟩, hp⟩
  have h2 : q ∈ A.onLine i :=
    A.mem_onLine.2 ⟨A.mem_vertices.2 ⟨i, k, Ne.symm hk, hq, hq'⟩, hq⟩
  rw [Finset.card_le_one.1 (by omega) p h1 q h2]
  exact hq'

end PseudolineArrangement

/-- An arrangement of `n` pseudolines, for any `n`, has finitely many vertices, every vertex has
multiplicity at least two, and `∑ r_v (r_v - 1) = n (n - 1)`. -/
theorem vertex_count {n : ℕ} (A : PseudolineArrangement n) :
    A.vertexSet.Finite ∧ (∀ v ∈ A.vertices, 2 ≤ A.mult v) ∧
      ∑ v ∈ A.vertices, (A.mult v : ℤ) * ((A.mult v : ℤ) - 1) = (n : ℤ) * ((n : ℤ) - 1) :=
  ⟨A.finite_vertexSet, fun _ hv => A.two_le_mult hv, A.sum_mult_eq⟩

end PseudolineNOver3LowerBou
