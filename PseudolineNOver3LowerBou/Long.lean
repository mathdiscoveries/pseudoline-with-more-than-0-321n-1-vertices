/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Count
public import PseudolineNOver3LowerBou.Numerics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From vertex radii to a long pseudoline

`exists_long_of_radii` is about an arrangement of `n ≥ 3` pseudolines, not all through one point. If
the vertices carry radii in `[0, π/2]` with `∑ r_v R_v ≥ nπ/2` and `∑ A_{r_v}(R_v) ≤ 2π`, and if
`∑ (3 - r_v) ≥ 3`, then some pseudoline contains more than `0.321 n + 1` vertices.
-/

public section

namespace PseudolineNOver3LowerBou

open Real

namespace PseudolineArrangement

variable {n : ℕ} (A : PseudolineArrangement n)

open Classical in
/-- The vertices other than `c` on the pseudolines through `c`. -/
theorem exists_split {c : RP2} (hc : c ∈ A.vertices) {k : ℝ}
    (hK : ∀ i, (A.vertsOn i : ℝ) ≤ k) :
    ∃ s t : Finset RP2, Disjoint s t ∧ c ∉ s ∧ c ∉ t ∧ insert c (s ∪ t) = A.vertices ∧
      (s.card : ℝ) ≤ A.mult c * (k - 1) ∧
      (A.mult c : ℝ) * (n - A.mult c) ≤ ∑ v ∈ s, ((A.mult v : ℝ) - 1) ∧
      ∑ v ∈ t, (A.mult v : ℝ) ≤ (n - A.mult c) * (k - A.mult c) := by
  classical
  set s := (A.through c).biUnion fun i => (A.onLine i).erase c with hs
  have ms : ∀ u, u ∈ s ↔ ∃ i, c ∈ A.curve i ∧ u ≠ c ∧ u ∈ A.vertices ∧ u ∈ A.curve i := by
    intro u
    simp only [hs, Finset.mem_biUnion, mem_through, Finset.mem_erase, mem_onLine]
  set t := (A.vertices.erase c).filter fun u => u ∉ s with ht
  set J : Finset (Fin n) := Finset.univ.filter fun j => c ∉ A.curve j with hJ
  have hJc : ((J.card : ℕ) : ℝ) = n - A.mult c := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun j => c ∈ A.curve j)
    have h2 : (Finset.univ.filter fun j => c ∈ A.curve j) = A.through c := by
      ext j; simp [mem_through]
    rw [h2, card_through, Finset.card_univ, Fintype.card_fin] at h1
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast h1
  -- a pseudoline that misses `c` has at least `r_c` points of `s`
  have hd : ∀ j ∈ J, A.mult c ≤ (s.filter fun u => u ∈ A.curve j).card := by
    intro j hj
    have hcj : c ∉ A.curve j := (Finset.mem_filter.1 hj).2
    have hex : ∀ i, ∃ p, c ∈ A.curve i → p ∈ A.curve i ∧ p ∈ A.curve j := by
      intro i
      by_cases hi : c ∈ A.curve i
      · obtain ⟨p, hp⟩ := A.exists_common (i := i) (j := j) (fun h => hcj (h ▸ hi))
        exact ⟨p, fun _ => hp⟩
      · exact ⟨c, fun h => absurd h hi⟩
    choose p hp using hex
    rw [← card_through]
    refine Finset.card_le_card_of_injOn p ?_ ?_
    · intro i hi
      have hi' : c ∈ A.curve i := A.mem_through.1 hi
      obtain ⟨h1, h2⟩ := hp i hi'
      have hij : i ≠ j := fun h => hcj (h ▸ hi')
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(ms _).2 ⟨i, hi', ?_, ?_, h1⟩, h2⟩)
      · intro h; exact hcj (h ▸ h2)
      · exact A.mem_vertices.2 ⟨i, j, hij, h1, h2⟩
    · intro i hi i' hi' h
      have h1 := hp i (A.mem_through.1 hi)
      have h2 := hp i' (A.mem_through.1 hi')
      by_contra hne
      have h3 := A.eq_of_mem hne h1.1 (h ▸ h2.1) (A.mem_through.1 hi) (A.mem_through.1 hi')
      exact hcj (h3 ▸ h1.2)
  refine ⟨s, t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro u hu hu'
    exact (Finset.mem_filter.1 hu').2 hu
  · intro h
    obtain ⟨i, -, h1, -⟩ := (ms c).1 h
    exact h1 rfl
  · intro h
    exact Finset.notMem_erase c _ (Finset.mem_filter.1 h).1
  · ext u
    simp only [Finset.mem_insert, Finset.mem_union, ht, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (h | h | h)
      · exact h ▸ hc
      · obtain ⟨i, -, -, h1, -⟩ := (ms u).1 h
        exact h1
      · exact h.1.2
    · intro h
      by_cases h1 : u = c
      · exact Or.inl h1
      · by_cases h2 : u ∈ s
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨⟨h1, h⟩, h2⟩)
  · have h1 : (s.card : ℝ) ≤ ∑ i ∈ A.through c, (((A.onLine i).erase c).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans ?_
    rw [← card_through, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
    have h2 : c ∈ A.onLine i := A.mem_onLine.2 ⟨hc, A.mem_through.1 hi⟩
    have h3 := Finset.card_erase_add_one h2
    rw [card_onLine] at h3
    have h4 : (((A.onLine i).erase c).card : ℝ) + 1 = A.vertsOn i := by exact_mod_cast h3
    linarith [hK i]
  · have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := J)
      (fun u j => u ∈ A.curve j)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h1
    have h2 : J.card * A.mult c ≤ ∑ j ∈ J, (s.filter fun u => u ∈ A.curve j).card := by
      rw [← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ hd
    rw [← h1] at h2
    have h3 : ((J.card : ℕ) : ℝ) * A.mult c ≤
        ∑ u ∈ s, ((J.filter fun j => u ∈ A.curve j).card : ℝ) := by exact_mod_cast h2
    rw [hJc] at h3
    rw [mul_comm]
    refine h3.trans (Finset.sum_le_sum fun u hu => ?_)
    obtain ⟨i, hi, -, -, hui⟩ := (ms u).1 hu
    have h4 : (J.filter fun j => u ∈ A.curve j) ⊆ (A.through u).erase i := by
      intro j hj
      rw [Finset.mem_filter] at hj
      refine Finset.mem_erase.2 ⟨fun h => (Finset.mem_filter.1 hj.1).2 (h ▸ hi), ?_⟩
      exact A.mem_through.2 hj.2
    have h5 := Finset.card_le_card h4
    have h6 := Finset.card_erase_add_one (A.mem_through.2 hui)
    rw [card_through] at h6
    have h7 : (J.filter fun j => u ∈ A.curve j).card + 1 ≤ A.mult u := by omega
    have h8 : ((J.filter fun j => u ∈ A.curve j).card : ℝ) + 1 ≤ A.mult u := by
      exact_mod_cast h7
    linarith
  · have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := t) (t := J)
      (fun u j => u ∈ A.curve j)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h1
    have h2 : ∀ u ∈ t, (J.filter fun j => u ∈ A.curve j).card = A.mult u := by
      intro u hu
      rw [← card_through]
      congr 1
      ext j
      rw [Finset.mem_filter, mem_through, hJ, Finset.mem_filter]
      refine ⟨fun h => h.2, fun h => ⟨⟨Finset.mem_univ _, fun hcj => ?_⟩, h⟩⟩
      rw [ht, Finset.mem_filter, Finset.mem_erase] at hu
      exact hu.2 ((ms u).2 ⟨j, hcj, hu.1.1, hu.1.2, h⟩)
    rw [Finset.sum_congr rfl h2] at h1
    have h3 : ∑ v ∈ t, (A.mult v : ℝ) =
        ∑ j ∈ J, ((t.filter fun u => u ∈ A.curve j).card : ℝ) := by exact_mod_cast h1
    rw [h3, ← hJc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
    have h4 : (s.filter fun u => u ∈ A.curve j).card + (t.filter fun u => u ∈ A.curve j).card ≤
        A.vertsOn j := by
      rw [← card_onLine, ← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card fun u hu => ?_
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hu
        rcases hu with hu | hu
        · obtain ⟨i, -, -, h1, -⟩ := (ms u).1 hu.1
          exact A.mem_onLine.2 ⟨h1, hu.2⟩
        · exact A.mem_onLine.2 ⟨(Finset.mem_erase.1 (Finset.mem_filter.1 hu.1).1).2, hu.2⟩
      · rw [Finset.disjoint_left]
        intro u hu hu'
        exact (Finset.mem_filter.1 (Finset.mem_filter.1 hu').1).2 (Finset.mem_filter.1 hu).1
    have h5 : ((s.filter fun u => u ∈ A.curve j).card : ℝ) +
        (t.filter fun u => u ∈ A.curve j).card ≤ A.vertsOn j := by exact_mod_cast h4
    have h6 : (A.mult c : ℝ) ≤ (s.filter fun u => u ∈ A.curve j).card := by
      exact_mod_cast hd j hj
    linarith [hK j]

/-- Fact (3) of Step 5: a common upper bound for the numbers of vertices on the pseudolines also
bounds the multiplicities. The proof uses a pseudoline that misses `c`. -/
theorem mult_le {c : RP2} (h : ¬ A.IsPencil) {k : ℝ} (hK : ∀ i, (A.vertsOn i : ℝ) ≤ k) :
    (A.mult c : ℝ) ≤ k := by
  classical
  have h1 : ∃ j, c ∉ A.curve j := by
    by_contra! h2
    exact h ⟨c, h2⟩
  obtain ⟨j, hcj⟩ := h1
  refine le_trans ?_ (hK j)
  have hex : ∀ i, ∃ p, c ∈ A.curve i → p ∈ A.curve i ∧ p ∈ A.curve j := by
    intro i
    by_cases hi : c ∈ A.curve i
    · obtain ⟨p, hp⟩ := A.exists_common (i := i) (j := j) (fun h => hcj (h ▸ hi))
      exact ⟨p, fun _ => hp⟩
    · exact ⟨c, fun h => absurd h hi⟩
  choose p hp using hex
  rw [← card_through, ← card_onLine]
  norm_cast
  refine Finset.card_le_card_of_injOn p ?_ ?_
  · intro i hi
    have hi' : c ∈ A.curve i := A.mem_through.1 hi
    obtain ⟨h1, h2⟩ := hp i hi'
    have hij : i ≠ j := fun h => hcj (h ▸ hi')
    exact Finset.mem_coe.2 (A.mem_onLine.2 ⟨A.mem_vertices.2 ⟨i, j, hij, h1, h2⟩, h2⟩)
  · intro i hi i' hi' h
    have h1 := hp i (A.mem_through.1 hi)
    have h2 := hp i' (A.mem_through.1 hi')
    by_contra hne
    have h3 := A.eq_of_mem hne h1.1 (h ▸ h2.1) (A.mem_through.1 hi) (A.mem_through.1 hi')
    exact hcj (h3 ▸ h1.2)

/-- The number of vertices of multiplicity two. -/
@[expose] noncomputable def simpleCount : ℝ :=
  ∑ v ∈ A.vertices, if A.mult v = 2 then 1 else 0

/-- Two inequalities for the multiplicity of a vertex. -/
theorem mult_facts (mel : 3 ≤ ∑ v ∈ A.vertices, (3 - (A.mult v : ℝ))) {c : RP2}
    (hc : c ∈ A.vertices) {k : ℝ} (hK : ∀ i, (A.vertsOn i : ℝ) ≤ k) :
    (A.mult c : ℝ) * (n + 3 - A.mult c - 2 * k) ≤ A.simpleCount ∧
      2 * ((A.mult c : ℝ) * (n + 3 - A.mult c - 2 * k)) ≤ (n - A.mult c) * (k - A.mult c) := by
  classical
  obtain ⟨s, t, hst, hcs, hct, hV, h1, h2, h3⟩ := A.exists_split hc hK
  have hcst : c ∉ s ∪ t := by simp [hcs, hct]
  rw [← hV, Finset.sum_insert hcst, Finset.sum_union hst] at mel
  have h4 : ∑ v ∈ s, (3 - (A.mult v : ℝ)) = 2 * s.card - ∑ v ∈ s, ((A.mult v : ℝ) - 1) := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h5 : (A.mult c : ℝ) * (n + 3 - A.mult c - 2 * k) ≤ ∑ v ∈ t, (3 - (A.mult v : ℝ)) := by
    linarith
  have htV : ∀ v ∈ t, 2 ≤ A.mult v := fun v hv => A.two_le_mult (by
    rw [← hV]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hv))
  constructor
  · refine h5.trans ?_
    calc ∑ v ∈ t, (3 - (A.mult v : ℝ)) ≤ ∑ v ∈ t, if A.mult v = 2 then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun v hv => ?_
          split_ifs with h
          · rw [h]; norm_num
          · have : 3 ≤ A.mult v := by have := htV v hv; omega
            have : (3 : ℝ) ≤ A.mult v := by exact_mod_cast this
            linarith
      _ ≤ A.simpleCount := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => ?_
          · intro v hv
            rw [← hV]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hv)
          · split_ifs <;> norm_num
  · have h6 : ∑ v ∈ t, (3 - (A.mult v : ℝ)) ≤ ∑ v ∈ t, (A.mult v : ℝ) / 2 := by
      refine Finset.sum_le_sum fun v hv => ?_
      have : (2 : ℝ) ≤ A.mult v := by exact_mod_cast htV v hv
      linarith
    rw [← Finset.sum_div] at h6
    linarith

theorem sum_mult_eq_vertsOn : ∑ v ∈ A.vertices, (A.mult v : ℝ) = ∑ i, (A.vertsOn i : ℝ) := by
  have := A.sum_mult_mul fun _ => 1
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul, card_onLine] at this
  exact this

/-- The chord bound: `n (n - 1)` in terms of the largest multiplicity. -/
theorem chord_le (mel : 3 ≤ ∑ v ∈ A.vertices, (3 - (A.mult v : ℝ))) {k : ℝ}
    (hK : ∀ i, (A.vertsOn i : ℝ) ≤ k) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ v ∈ A.vertices, (A.mult v : ℝ) ≤ m) :
    3 * ((n : ℝ) * (n - 1)) ≤ (m + 3) * (n * k) - 6 * m := by
  have h1 : (n : ℝ) * (n - 1) = ∑ v ∈ A.vertices, (A.mult v : ℝ) * (A.mult v - 1) := by
    have := A.sum_mult_eq
    exact_mod_cast this.symm
  have h2 : ∑ v ∈ A.vertices, (A.mult v : ℝ) ≤ n * k := by
    rw [sum_mult_eq_vertsOn]
    calc ∑ i, (A.vertsOn i : ℝ) ≤ ∑ _i : Fin n, k := Finset.sum_le_sum fun i _ => hK i
      _ = n * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : 3 * ((n : ℝ) * (n - 1)) ≤ (m + 3) * ∑ v ∈ A.vertices, (A.mult v : ℝ) -
      2 * m * ∑ v ∈ A.vertices, (3 - (A.mult v : ℝ)) := by
    rw [h1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    have h4 : (2 : ℝ) ≤ A.mult v := by exact_mod_cast A.two_le_mult hv
    have := mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 (hm v hv))
    linarith
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ m + 3 by linarith)
  have h6 := mul_le_mul_of_nonneg_left mel (show 0 ≤ 2 * m by linarith)
  linarith

/-- The case of at most 24 pseudolines. -/
theorem exists_long_small (hn : 3 ≤ n) (hn' : n ≤ 24) (h : ¬ A.IsPencil)
    (mel : 3 ≤ ∑ v ∈ A.vertices, (3 - (A.mult v : ℝ))) :
    ∃ i, (0.321 : ℝ) * n + 1 < (A.vertsOn i : ℝ) := by
  by_contra! hcon
  set K : ℕ := (321 * n + 1000) / 1000 with hKdef
  have hK' : ∀ i, A.vertsOn i ≤ K := by
    intro i
    have h1 : (1000 : ℝ) * A.vertsOn i ≤ 321 * n + 1000 := by linarith [hcon i]
    have h2 : 1000 * A.vertsOn i ≤ 321 * n + 1000 := by exact_mod_cast h1
    omega
  have hK : ∀ i, (A.vertsOn i : ℝ) ≤ (K : ℝ) := fun i => by exact_mod_cast hK' i
  have hne : A.vertices.Nonempty := by
    have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    obtain ⟨p, hp, hp'⟩ := A.exists_common h0
    exact ⟨p, A.mem_vertices.2 ⟨_, _, h0, hp, hp'⟩⟩
  obtain ⟨c, hc, hmax⟩ := A.vertices.exists_max_image A.mult hne
  have h2 := A.two_le_mult hc
  have h3 : A.mult c ≤ K := by exact_mod_cast A.mult_le (c := c) h hK
  have h4 := (A.mult_facts mel hc hK).2
  set M := A.mult c with hM
  have h4' : 2 * ((M : ℤ) * (n + 3 - M - 2 * K)) ≤ (n - M) * (K - M) := by exact_mod_cast h4
  have key : ∀ m : ℕ, M ≤ m → 3 * ((n : ℤ) * (n - 1)) ≤ (m + 3) * (n * K) - 6 * m := by
    intro m hm
    have := A.chord_le mel hK (m := m) (Nat.cast_nonneg m) fun v hv => by
      exact_mod_cast (hmax v hv).trans hm
    exact_mod_cast this
  have k3 := key 3
  have k4 := key 4
  have k5 := key 5
  clear_value M K
  have hK8 : K ≤ 8 := by omega
  have hM8 : M ≤ 8 := by omega
  interval_cases n <;> norm_num at hKdef <;> subst hKdef <;> interval_cases M <;>
    omega

/-- Rescaling the final estimate by `x = 1 / n`. -/
theorem scale_identity {n x m M θ ε : ℝ} (hnx : n * x = 1) (hm : m = M * x)
    (hθx : θ = 0.0906 * x ^ 2) :
    ((0.6366198 + ε) * (n * (n - 1)) +
      (0.4588114 - 2 * ε + 27 * θ) * (n * (0.321 * n + 1)) + (0.1822 - 4 * ε + 148 * θ) * -3 -
      (0.0086 + 2 * ε - 110 * θ) * (M * (n + 3 - M - 2 * (0.321 * n + 1)))) * x ^ 2 =
      0.6366198 * (1 - x) + 0.4588114 * (0.321 + x) + ε * (0.358 - 3 * x + 12 * x ^ 2) +
      27 * 0.0906 * x ^ 2 * (0.321 + x) - 3 * 0.1822 * x ^ 2 - 444 * 0.0906 * x ^ 4 -
      (0.0086 + 2 * ε - 110 * 0.0906 * x ^ 2) * (m * (0.358 + x - m)) := by
  have e1 : (n * (n - 1)) * x ^ 2 = 1 - x := by
    linear_combination (n * x + 1 - x) * hnx
  have e2 : (n * (0.321 * n + 1)) * x ^ 2 = 0.321 + x := by
    linear_combination (0.321 * (n * x) + 0.321 + x) * hnx
  have e3 : (M * (n + 3 - M - 2 * (0.321 * n + 1))) * x ^ 2 = m * (0.358 + x - m) := by
    rw [hm]
    linear_combination (0.358 * M * x) * hnx
  calc _ = (0.6366198 + ε) * ((n * (n - 1)) * x ^ 2) +
      (0.4588114 - 2 * ε + 27 * θ) * ((n * (0.321 * n + 1)) * x ^ 2) +
      (0.1822 - 4 * ε + 148 * θ) * -3 * x ^ 2 -
      (0.0086 + 2 * ε - 110 * θ) * ((M * (n + 3 - M - 2 * (0.321 * n + 1))) * x ^ 2) := by ring
    _ = _ := by rw [e1, e2, e3, hθx]; ring

/-- A polynomial lower bound for `√(1 - (2x)²)`. -/
theorem le_sqrt_scale {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 20) :
    1 - 2 * x ^ 2 - 3 * x ^ 4 ≤ √(1 - (2 * x) ^ 2) := by
  refine le_sqrt_of_sq_le ?_
  have e2 : x ^ 2 ≤ (1 / 20) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
  have e3 : 0 ≤ x ^ 4 * (2 - 12 * x ^ 2 - 9 * x ^ 4) := by
    refine mul_nonneg (by positivity) ?_
    have e4 : x ^ 4 ≤ (1 / 20) ^ 4 := pow_le_pow_left₀ hx0 hx1 4
    norm_num at e2 e4 ⊢
    linarith
  linarith

/-- Replacing `π / 4` by a decimal. -/
theorem le_quarter_pi_mul {y q : ℝ} (hq : 0 ≤ q) (h : y ≤ q) : 0.785398 * y ≤ π / 4 * q := by
  have e1 := pi_gt_d6
  have e2 : (0.785398 : ℝ) ≤ π / 4 := by norm_num at e1 ⊢; linarith
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (mul_le_mul_of_nonneg_right e2 hq)

/-- The angle sum and the area sum give a lower bound for a sum over the vertices that no longer
contains the radii. -/
theorem sum_lower (hn' : (20 : ℝ) ≤ n)
    (hmax : ∀ v ∈ A.vertices, (A.mult v : ℝ) ≤ 0.249 * n + 1 / 2) {R : RP2 → ℝ}
    (hR : ∀ v ∈ A.vertices, 0 ≤ R v ∧ R v ≤ π / 2)
    (h1 : n * π / 2 ≤ ∑ v ∈ A.vertices, (A.mult v : ℝ) * R v)
    (h2 : ∑ v ∈ A.vertices, areaFn (A.mult v) (R v) ≤ 2 * π) :
    π / 4 * n ^ 2 * √(1 - (2 / (n : ℝ)) ^ 2) ≤
      ∑ v ∈ A.vertices, (cotFn (A.mult v) + 0.0906 / (n : ℝ) ^ 2 * (A.mult v : ℝ) ^ 4) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hy : (0 : ℝ) < 1 - (2 / n) ^ 2 := by
    have e1 : 2 / (n : ℝ) ≤ 1 / 10 := by rw [div_le_iff₀ hn0]; linarith
    have e2 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 / n by positivity) e1 2
    have e3 : ((1 : ℝ) / 10) ^ 2 < 1 := by norm_num
    linarith
  set q := √(1 - (2 / (n : ℝ)) ^ 2) with hq
  have hq0 : 0 < q := sqrt_pos.2 hy
  have hq2 : q ^ 2 = 1 - (2 / n) ^ 2 := sq_sqrt hy.le
  have g1 : ∑ v ∈ A.vertices, ((A.mult v : ℝ) * R v - n / 8 * areaFn (A.mult v) (R v)) ≤
      ∑ v ∈ A.vertices, 1 / q / n *
        (cotFn (A.mult v) + (0.0906 / (n : ℝ) ^ 2) * (A.mult v : ℝ) ^ 4) := by
    refine Finset.sum_le_sum fun v hv => ?_
    refine gain_le hn' (by positivity) ?_ (A.two_le_mult hv) (hmax v hv)
      (hR v hv).1 (hR v hv).2
    rw [← hq2]
    field_simp
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at g1
  have g2 : n * π / 4 ≤ 1 / q / n *
      ∑ v ∈ A.vertices, (cotFn (A.mult v) + (0.0906 / (n : ℝ) ^ 2) * (A.mult v : ℝ) ^ 4) := by
    refine le_trans ?_ g1
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (n : ℝ) / 8 by positivity)
    linarith
  have e1 (T : ℝ) : 1 / q / n * T = T / (q * n) := by field_simp
  rw [e1, le_div_iff₀ (by positivity)] at g2
  linarith

/-- The case of at least 20 pseudolines. -/
theorem exists_long_large (hn : 20 ≤ n) (h : ¬ A.IsPencil)
    (mel : 3 ≤ ∑ v ∈ A.vertices, (3 - (A.mult v : ℝ))) {R : RP2 → ℝ}
    (hR : ∀ v ∈ A.vertices, 0 ≤ R v ∧ R v ≤ π / 2)
    (h1 : n * π / 2 ≤ ∑ v ∈ A.vertices, (A.mult v : ℝ) * R v)
    (h2 : ∑ v ∈ A.vertices, areaFn (A.mult v) (R v) ≤ 2 * π) :
    ∃ i, (0.321 : ℝ) * n + 1 < (A.vertsOn i : ℝ) := by
  by_contra! hcon
  have hn' : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hne : A.vertices.Nonempty := by
    have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    obtain ⟨p, hp, hp'⟩ := A.exists_common h0
    exact ⟨p, A.mem_vertices.2 ⟨_, _, h0, hp, hp'⟩⟩
  obtain ⟨c, hc, hmax⟩ := A.vertices.exists_max_image A.mult hne
  have hM2 : (2 : ℝ) ≤ A.mult c := by exact_mod_cast A.two_le_mult hc
  have hMK := A.mult_le (c := c) h hcon
  obtain ⟨f5, f6⟩ := A.mult_facts mel hc hcon
  set M : ℝ := (A.mult c : ℝ) with hM
  have hmax' : ∀ v ∈ A.vertices, (A.mult v : ℝ) ≤ M := fun v hv => by
    rw [hM]; exact_mod_cast hmax v hv
  -- the largest multiplicity
  have h7 : M < 0.249 * n + 1 / 2 := by
    by_contra! h8
    have e1 := mul_nonneg (sub_nonneg.2 h8) (sub_nonneg.2 hMK)
    have e2 := mul_nonneg (sub_nonneg.2 h8) (show 0 ≤ 0.327 * (n : ℝ) - 1.5 by linarith)
    have e3 := sq_nonneg (n : ℝ)
    linarith
  set x : ℝ := 1 / n with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 20 := by rw [hx]; exact one_div_le_one_div_of_le (by norm_num) hn'
  have hnx : n * x = 1 := by rw [hx]; field_simp
  set m := M * x with hm
  have hm0 : 0 ≤ m := by positivity
  have hm1 : m ≤ 0.249 + x / 2 := by
    have := mul_le_mul_of_nonneg_right h7.le hx0.le
    linear_combination this + 0.249 * hnx
  set θ : ℝ := 0.0906 / n ^ 2 with hθ
  have hθx : θ = 0.0906 * x ^ 2 := by rw [hθ, hx]; field_simp
  have hθ0 : 0 ≤ θ := by positivity
  set ε := θ * (M ^ 2 + 7 * M + 37) with hε
  have hεx : ε = 0.0906 * (m ^ 2 + 7 * m * x + 37 * x ^ 2) := by
    rw [hε, hθx, hm]; ring
  have hε0 : 0 ≤ ε := by rw [hεx]; positivity
  have hε1 : ε ≤ 0.03 := by
    have hm2 : m ≤ 0.274 := by linarith
    have e1 : m ^ 2 ≤ 0.274 ^ 2 := pow_le_pow_left₀ hm0 hm2 2
    have e2 : x ^ 2 ≤ (1 / 20) ^ 2 := pow_le_pow_left₀ hx0.le hx1 2
    have e3 : m * x ≤ 0.274 * (1 / 20) := mul_le_mul hm2 hx1 hx0.le (by norm_num)
    rw [hεx]
    norm_num at e1 e2 e3 ⊢
    linarith
  -- the sum of the gains
  have g3 := A.sum_lower hn' (fun v hv => (hmax' v hv).trans h7.le) hR h1 h2
  rw [← hθ] at g3
  set q := √(1 - (2 / (n : ℝ)) ^ 2) with hq
  have hq0 : 0 ≤ q := sqrt_nonneg _
  set T := ∑ v ∈ A.vertices, (cotFn (A.mult v) + θ * (A.mult v : ℝ) ^ 4) with hT
  -- the pointwise bound
  have g4 : T ≤ ∑ v ∈ A.vertices, ((0.6366198 + ε) * (A.mult v * (A.mult v - 1)) +
      (0.4588114 - 2 * ε + 27 * θ) * A.mult v + (0.1822 - 4 * ε + 148 * θ) * (A.mult v - 3) -
      (0.0086 + 2 * ε - 110 * θ) * if A.mult v = 2 then 1 else 0) :=
    Finset.sum_le_sum fun v hv => cot_add_pow_le (A.two_le_mult hv) (hmax' v hv) hθ0 hε
  have s1 : ∑ v ∈ A.vertices, (A.mult v : ℝ) * (A.mult v - 1) = n * (n - 1) := by
    exact_mod_cast A.sum_mult_eq
  have s2 : ∑ v ∈ A.vertices, (A.mult v : ℝ) ≤ n * (0.321 * n + 1) := by
    rw [sum_mult_eq_vertsOn]
    calc ∑ i, (A.vertsOn i : ℝ) ≤ ∑ _i : Fin n, (0.321 * (n : ℝ) + 1) :=
          Finset.sum_le_sum fun i _ => hcon i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have s3 : ∑ v ∈ A.vertices, ((A.mult v : ℝ) - 3) ≤ -3 := by
    have : ∑ v ∈ A.vertices, ((A.mult v : ℝ) - 3) = -∑ v ∈ A.vertices, (3 - (A.mult v : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, s1] at g4
  change _ ≤ _ - _ * A.simpleCount at g4
  have hσ : 0 ≤ 0.0086 + 2 * ε - 110 * θ := by
    have e1 : 0 ≤ θ * (M ^ 2 + 7 * M - 18) :=
      mul_nonneg hθ0 (by nlinarith)
    rw [hε]
    linarith
  have t1 := mul_le_mul_of_nonneg_left s2 (show 0 ≤ 0.4588114 - 2 * ε + 27 * θ by linarith)
  have t2 := mul_le_mul_of_nonneg_left s3 (show 0 ≤ 0.1822 - 4 * ε + 148 * θ by linarith)
  have t3 := mul_le_mul_of_nonneg_left f5 hσ
  have g5 : T ≤ (0.6366198 + ε) * (n * (n - 1)) +
      (0.4588114 - 2 * ε + 27 * θ) * (n * (0.321 * n + 1)) + (0.1822 - 4 * ε + 148 * θ) * -3 -
      (0.0086 + 2 * ε - 110 * θ) * (M * (n + 3 - M - 2 * (0.321 * n + 1))) := by linarith
  -- in terms of `x = 1 / n`
  have hMn : M = m * n := by rw [hm, mul_assoc, mul_comm x, hnx, mul_one]
  have g6 := mul_le_mul_of_nonneg_right (g3.trans g5) (sq_nonneg x)
  have g7 : π / 4 * n ^ 2 * q * x ^ 2 = π / 4 * q := by
    calc _ = π / 4 * q * (n * x) ^ 2 := by ring
      _ = _ := by rw [hnx]; ring
  have g8 := scale_identity hnx hm hθx (ε := ε)
  rw [g7, g8] at g6
  have g9 := final_lt hx0.le hx1 hm0 hm1 hεx
  have g10 : 1 - 2 * x ^ 2 - 3 * x ^ 4 ≤ q := by
    have e1 : 2 / (n : ℝ) = 2 * x := by rw [hx]; ring
    rw [hq, e1]
    exact le_sqrt_scale hx0.le hx1
  have g11 := le_quarter_pi_mul hq0 g10
  linarith

/-- Part (b) from the two sums of part (a) and from `mel`. The hypothesis `mel` is fact (2) of
Step 5, and `radii_and_long_pseudoline` gets it from the number of edges of the polyhedron. -/
theorem exists_long_of_radii (hn : 3 ≤ n) (h : ¬ A.IsPencil)
    (mel : 3 ≤ ∑ v ∈ A.vertices, (3 - (A.mult v : ℝ))) {R : RP2 → ℝ}
    (hR : ∀ v ∈ A.vertices, 0 ≤ R v ∧ R v ≤ π / 2)
    (h1 : n * π / 2 ≤ ∑ v ∈ A.vertices, (A.mult v : ℝ) * R v)
    (h2 : ∑ v ∈ A.vertices, areaFn (A.mult v) (R v) ≤ 2 * π) :
    ∃ i, (0.321 : ℝ) * n + 1 < (A.vertsOn i : ℝ) := by
  rcases Nat.lt_or_ge n 20 with h3 | h3
  · exact A.exists_long_small hn (by omega) h mel
  · exact A.exists_long_large h3 h mel hR h1 h2

end PseudolineArrangement

end PseudolineNOver3LowerBou
