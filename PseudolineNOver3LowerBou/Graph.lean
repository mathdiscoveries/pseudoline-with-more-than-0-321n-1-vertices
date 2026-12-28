/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The graph of a system of centrally symmetric closed curves

An arrangement of `n ≥ 2` pseudolines, not all through one point, lifts to the sphere as a system
of closed curves, each carried to itself by the antipodal map. `CurveSystem` keeps only the order
of the vertices along each curve. For a curve system with at least one curve and a finite vertex
set, the graph whose edges join consecutive vertices is 3-connected, and a vertex on `r` curves has
degree `2 r`.
-/

public section

open Set

namespace PseudolineNOver3LowerBou

/-- The combinatorics of `n` centrally symmetric closed curves. The vertices of curve `i` in
order are `P i j`, half a turn is `k i` steps and acts as the involution `neg`, and two
different curves meet in exactly one pair of opposite vertices. -/
structure CurveSystem (n : ℕ) (V : Type) where
  /-- The involution. -/
  neg : V → V
  /-- The number of steps in half a turn. -/
  k : Fin n → ℕ
  /-- The vertices along each curve. -/
  P : Fin n → ℤ → V
  neg_neg : ∀ v, neg (neg v) = v
  neg_ne : ∀ v, neg v ≠ v
  two_le : ∀ i, 2 ≤ k i
  P_add : ∀ i j, P i (j + k i) = neg (P i j)
  P_inj : ∀ i j j', P i j = P i j' → (2 * k i : ℤ) ∣ j - j'
  inter : ∀ i i', i ≠ i' → ∃ x, x ∈ range (P i) ∧ x ∈ range (P i') ∧
    ∀ y, y ∈ range (P i) → y ∈ range (P i') → y = x ∨ y = neg x
  surj : ∀ x, ∃ i i', i ≠ i' ∧ x ∈ range (P i) ∧ x ∈ range (P i')
  nonpencil : ∀ x, ∃ i, x ∉ range (P i)

namespace CurveSystem

variable {n : ℕ} {V : Type} (S : CurveSystem n V)

/-- The graph joining consecutive vertices of each curve. -/
@[expose] def graph : SimpleGraph V where
  Adj x y := ∃ i j, (x = S.P i j ∧ y = S.P i (j + 1)) ∨ (y = S.P i j ∧ x = S.P i (j + 1))
  symm := ⟨fun x y ⟨i, j, h⟩ => ⟨i, j, h.symm⟩⟩
  loopless := by
    refine ⟨fun x ⟨i, j, h⟩ => ?_⟩
    have h1 : S.P i (j + 1) = S.P i j := by rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [← a, ← b]
    have h2 := Int.le_of_dvd (by omega) (S.P_inj i _ _ h1)
    have := S.two_le i
    omega

theorem adj_succ (i : Fin n) (j : ℤ) : S.graph.Adj (S.P i j) (S.P i (j + 1)) :=
  ⟨i, j, Or.inl ⟨rfl, rfl⟩⟩

theorem P_sub (i : Fin n) (j : ℤ) : S.P i (j - S.k i) = S.neg (S.P i j) := by
  have := S.P_add i (j - S.k i)
  rw [sub_add_cancel] at this
  rw [this, S.neg_neg]

theorem P_mul (i : Fin n) (j m : ℤ) : S.P i (j + 2 * S.k i * m) = S.P i j := by
  have h1 : ∀ j, S.P i (j + 2 * S.k i) = S.P i j := fun j => by
    rw [show j + 2 * (S.k i : ℤ) = j + S.k i + S.k i by ring, S.P_add, S.P_add, S.neg_neg]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show j + 2 * (S.k i : ℤ) * (m + 1) = j + 2 * S.k i * m + 2 * S.k i by ring, h1, ih]
  | pred m ih =>
    rw [← h1, show j + 2 * (S.k i : ℤ) * (-m - 1) + 2 * S.k i = j + 2 * S.k i * -m by ring, ih]

theorem P_congr {i : Fin n} {j j' : ℤ} (h : (2 * S.k i : ℤ) ∣ j - j') : S.P i j = S.P i j' := by
  obtain ⟨m, hm⟩ := h
  rw [← S.P_mul i j' m]
  congr 1
  omega

theorem P_half {i : Fin n} {j j' : ℤ} (h : (S.k i : ℤ) ∣ j - j') :
    S.P i j = S.P i j' ∨ S.P i j = S.neg (S.P i j') := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨c, hc | hc⟩ := Int.even_or_odd' m
  · exact Or.inl (S.P_congr ⟨c, by rw [hm, hc]; ring⟩)
  · refine Or.inr ?_
    rw [← S.P_add]
    exact S.P_congr ⟨c, by rw [← sub_sub, hm, hc]; ring⟩

theorem neg_inj {x y : V} (h : S.neg x = S.neg y) : x = y := by
  rw [← S.neg_neg x, h, S.neg_neg]

theorem half_of_neg {i : Fin n} {j j' : ℤ} (h : S.P i j = S.neg (S.P i j')) :
    (S.k i : ℤ) ∣ j - j' := by
  rw [← S.P_add] at h
  obtain ⟨m, hm⟩ := S.P_inj i _ _ h
  exact ⟨2 * m + 1, by linear_combination hm⟩

theorem neg_mem {i : Fin n} {x : V} (h : x ∈ range (S.P i)) : S.neg x ∈ range (S.P i) := by
  obtain ⟨j, rfl⟩ := h
  exact ⟨_, S.P_add i j⟩

theorem mem_of_neg_mem {i : Fin n} {x : V} (h : S.neg x ∈ range (S.P i)) :
    x ∈ range (S.P i) := by
  simpa [S.neg_neg] using S.neg_mem h

theorem succ_ne_neg (i : Fin n) (j : ℤ) : S.P i (j + 1) ≠ S.neg (S.P i j) := by
  intro h
  have h1 := Int.le_of_dvd (by omega) (S.half_of_neg h)
  have := S.two_le i
  omega

theorem adj_ne_neg {x y : V} (h : S.graph.Adj x y) : y ≠ S.neg x := by
  rintro rfl
  obtain ⟨i, j, ⟨rfl, h⟩ | ⟨h, rfl⟩⟩ := h
  · exact S.succ_ne_neg i j h.symm
  · refine S.succ_ne_neg i j ?_
    rw [← h, S.neg_neg]

theorem adj_neg {x y : V} (h : S.graph.Adj x y) : S.graph.Adj (S.neg x) (S.neg y) := by
  obtain ⟨i, j, h⟩ := h
  refine ⟨i, j + S.k i, ?_⟩
  rw [add_right_comm, S.P_add, S.P_add]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Two common vertices of different curves are equal or opposite. -/
theorem common {i i' : Fin n} (h : i ≠ i') {x y : V} (hx : x ∈ range (S.P i))
    (hx' : x ∈ range (S.P i')) (hy : y ∈ range (S.P i)) (hy' : y ∈ range (S.P i')) :
    y = x ∨ y = S.neg x := by
  obtain ⟨q, -, -, hq⟩ := S.inter i i' h
  rcases hq x hx hx' with rfl | rfl
  · exact hq y hy hy'
  · rw [S.neg_neg]
    exact (hq y hy hy').symm

/-- An edge lies on only one curve. -/
theorem curve_eq {i i' : Fin n} {j : ℤ} (h : S.P i j ∈ range (S.P i'))
    (h' : S.P i (j + 1) ∈ range (S.P i')) : i = i' := by
  by_contra hne
  rcases S.common hne ⟨j, rfl⟩ h ⟨j + 1, rfl⟩ h' with h | h
  · exact (S.adj_succ i j).ne h.symm
  · exact S.succ_ne_neg i j h

open Classical in
/-- The number of curves through a vertex. -/
@[expose] noncomputable def deg (x : V) : ℕ := (Finset.univ.filter fun i => x ∈ range (S.P i)).card

open Classical in
/-- A vertex on `r` curves has `2 r` neighbours. -/
theorem card_adj [Fintype V] (x : V) :
    (Finset.univ.filter fun y => S.graph.Adj x y).card = 2 * S.deg x := by
  have hc : ∀ i, ∃ j, x ∈ range (S.P i) → S.P i j = x := fun i => by
    by_cases h : x ∈ range (S.P i)
    · exact h.imp fun j hj _ => hj
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hc
  let f : Fin n × Bool → V := fun e => S.P e.1 (if e.2 then c e.1 + 1 else c e.1 - 1)
  have hf : (Finset.univ.filter fun y => S.graph.Adj x y) =
      ((Finset.univ.filter fun i => x ∈ range (S.P i)) ×ˢ (Finset.univ : Finset Bool)).image f := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product,
      and_true, Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨h, rfl⟩ | ⟨rfl, h⟩⟩
      · have hx : x ∈ range (S.P i) := ⟨j, h.symm⟩
        refine ⟨i, true, hx, S.P_congr ?_⟩
        simpa using S.P_inj i _ _ ((hc i hx).trans h)
      · have hx : x ∈ range (S.P i) := ⟨j + 1, h.symm⟩
        refine ⟨i, false, hx, S.P_congr ?_⟩
        have := S.P_inj i _ _ ((hc i hx).trans h)
        simpa [sub_sub, add_comm] using this
    · rintro ⟨i, b, hx, rfl⟩
      have h := hc i hx
      cases b
      · refine ⟨i, c i - 1, Or.inr ⟨by simp [f], by rw [sub_add_cancel, h]⟩⟩
      · exact ⟨i, c i, Or.inl ⟨h.symm, by simp [f]⟩⟩
  rw [hf, Finset.card_image_of_injOn, Finset.card_product, deg]
  · simp [mul_comm]
  · rintro ⟨i, b⟩ hi ⟨i', b'⟩ hi' he
    simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, and_true, Set.mem_univ] at hi hi'
    have h := hc i hi
    have e : i = i' := by
      have hy : f (i, b) ∈ range (S.P i') := by rw [he]; exact ⟨_, rfl⟩
      cases b
      · refine S.curve_eq (j := c i - 1) (by simpa [f] using hy) ?_
        rw [sub_add_cancel, h]; exact hi'
      · exact S.curve_eq (j := c i) (by rw [h]; exact hi') (by simpa [f] using hy)
    subst e
    have hd := S.P_inj i _ _ he
    have := S.two_le i
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hd ⊢
    · have := Int.le_of_dvd (by omega) ((dvd_neg (α := ℤ)).2 hd)
      omega
    · have := Int.le_of_dvd (by omega) hd
      omega

section Connected

variable {S} {T : Finset V} {c : V → Prop}
  (hc : ∀ a b, a ∉ T → b ∉ T → S.graph.Adj a b → (c a ↔ c b))
include hc

/-- A label constant along edges outside `T` is constant along a stretch avoiding `T`. -/
theorem label_stretch (i : Fin n) (a : ℤ) (m : ℕ)
    (h : ∀ j, a ≤ j → j ≤ a + m → S.P i j ∉ T) : c (S.P i a) ↔ c (S.P i (a + m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih fun j h1 h2 => h j h1 (by push_cast; omega)]
    have := hc _ _ (h (a + m) (by omega) (by push_cast; omega))
      (h (a + m + 1) (by omega) (by push_cast; omega)) (S.adj_succ i (a + m))
    rw [this]
    push_cast
    rw [add_assoc]

theorem label_between (i : Fin n) (lo hi : ℤ) (h : ∀ j, lo < j → j < hi → S.P i j ∉ T)
    {a b : ℤ} (ha : lo < a) (ha' : a < hi) (hb : lo < b) (hb' : b < hi) :
    c (S.P i a) ↔ c (S.P i b) := by
  rcases le_total a b with hab | hab
  · obtain ⟨m, rfl⟩ := Int.le.dest hab
    exact label_stretch hc i a m fun j h1 h2 => h j (by omega) (by omega)
  · obtain ⟨m, rfl⟩ := Int.le.dest hab
    exact (label_stretch hc i b m fun j h1 h2 => h j (by omega) (by omega)).symm

/-- A curve meeting `T` in at most one vertex stays connected outside `T`. -/
theorem label_good (i : Fin n) (h : ∀ x ∈ T, ∀ y ∈ T, x ∈ range (S.P i) → y ∈ range (S.P i) → x = y)
    {x y : V} (hx : x ∈ range (S.P i)) (hx' : x ∉ T) (hy : y ∈ range (S.P i)) (hy' : y ∉ T) :
    c x ↔ c y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  by_cases hT : ∃ j, S.P i j ∈ T
  · obtain ⟨z, hz⟩ := hT
    have hk : (0 : ℤ) < 2 * S.k i := by have := S.two_le i; omega
    have red : ∀ a, S.P i a ∉ T → ∃ a', S.P i a' = S.P i a ∧ z < a' ∧ a' < z + 2 * S.k i := by
      intro a ha
      have h0 := Int.emod_nonneg (a - z) hk.ne'
      have h1 := Int.emod_lt_of_pos (a - z) hk
      have h2 := Int.emod_add_mul_ediv (a - z) (2 * S.k i)
      have e : S.P i (z + (a - z) % (2 * S.k i)) = S.P i a :=
        S.P_congr ⟨-((a - z) / (2 * S.k i)), by linear_combination h2⟩
      refine ⟨_, e, ?_, by omega⟩
      rcases h0.eq_or_lt with h0 | h0
      · rw [← h0, add_zero] at e
        exact absurd (e ▸ hz) ha
      · omega
    obtain ⟨a', ea, h1, h2⟩ := red a hx'
    obtain ⟨b', eb, h3, h4⟩ := red b hy'
    rw [← ea, ← eb]
    refine label_between hc i z (z + 2 * S.k i) (fun j j1 j2 hj => ?_) h1 h2 h3 h4
    have := Int.le_of_dvd (by omega) (S.P_inj i _ _ (h _ hj _ hz ⟨_, rfl⟩ ⟨_, rfl⟩))
    omega
  · push Not at hT
    exact label_between hc i (min a b - 1) (max a b + 1) (fun j _ _ => hT j)
      (by omega) (by omega) (by omega) (by omega)

/-- Removing two opposite vertices leaves the graph connected. -/
theorem label_opposite {a : V} (hT : ∀ x, x ∈ T ↔ x = a ∨ x = S.neg a) {x y : V} (hx : x ∉ T)
    (hy : y ∉ T) : c x ↔ c y := by
  obtain ⟨D, hD⟩ := S.nonpencil a
  have hDT : ∀ x ∈ range (S.P D), x ∉ T := by
    intro x hx hxT
    rcases (hT x).1 hxT with rfl | rfl
    · exact hD hx
    · exact hD (S.mem_of_neg_mem hx)
  have key : ∀ x ∉ T, c x ↔ c (S.P D 0) := by
    intro x hx
    obtain ⟨i, i', hne, hi, hi'⟩ := S.surj x
    have good : ∀ x ∈ range (S.P D), c x ↔ c (S.P D 0) := fun x hx =>
      label_good hc D (fun u hu v _ hu' _ => absurd hu (hDT u hu')) hx (hDT x hx) ⟨0, rfl⟩
        (hDT _ ⟨0, rfl⟩)
    by_cases hD' : i = D
    · subst hD'
      exact good x hi
    obtain ⟨q, hq, hqD, -⟩ := S.inter i D hD'
    by_cases ha : a ∈ range (S.P i)
    · obtain ⟨z, rfl⟩ := ha
      obtain ⟨m, rfl⟩ := hi
      obtain ⟨l, rfl⟩ := hq
      have hk : (0 : ℤ) < S.k i := by have := S.two_le i; omega
      have off : ∀ j, S.P i j ∉ T → ¬ (S.k i : ℤ) ∣ j - z := fun j hj hd =>
        hj ((hT _).2 (S.P_half hd))
      have hm := off m hx
      have hl := off l (hDT _ hqD)
      have h0 := Int.emod_nonneg (m - z) hk.ne'
      have h1 := Int.emod_lt_of_pos (m - z) hk
      have h2 := Int.emod_add_mul_ediv (m - z) (S.k i)
      have h0' := Int.emod_nonneg (l - z) hk.ne'
      have h1' := Int.emod_lt_of_pos (l - z) hk
      have h2' := Int.emod_add_mul_ediv (l - z) (S.k i)
      have h3 : (m - z) % S.k i ≠ 0 := fun h => hm (Int.dvd_of_emod_eq_zero h)
      have h3' : (l - z) % S.k i ≠ 0 := fun h => hl (Int.dvd_of_emod_eq_zero h)
      set A := z + S.k i * ((m - z) / S.k i) with hA
      have e1 : m = A + (m - z) % S.k i := by linear_combination -h2
      have hs : S.P i (A + (l - z) % S.k i) ∈ range (S.P D) := by
        have : (S.k i : ℤ) ∣ A + (l - z) % S.k i - l :=
          ⟨(m - z) / S.k i - (l - z) / S.k i, by linear_combination h2'⟩
        rcases S.P_half this with h | h
        · rw [h]; exact hqD
        · rw [h]; exact S.neg_mem hqD
      rw [← good _ hs]
      refine label_between hc i A (A + S.k i) (fun j j1 j2 hj => ?_) (by omega) (by omega)
        (by omega) (by omega)
      have hd : (S.k i : ℤ) ∣ j - z := by
        rcases (hT _).1 hj with h | h
        · exact (Dvd.intro_left 2 rfl).trans (S.P_inj i _ _ h)
        · exact S.half_of_neg h
      have hd' : (S.k i : ℤ) ∣ j - A := by
        have : j - A = j - z - S.k i * ((m - z) / S.k i) := by rw [hA]; ring
        rw [this]
        exact dvd_sub hd (Dvd.intro _ rfl)
      have := Int.le_of_dvd (by omega) hd'
      omega
    · rw [← good q hqD]
      refine label_good hc i (fun u hu v _ hu' _ => ?_) hi hx hq (hDT _ hqD)
      rcases (hT u).1 hu with rfl | rfl
      · exact absurd hu' ha
      · exact absurd (S.mem_of_neg_mem hu') ha
  rw [key x hx, key y hy]

/-- Removing at most two vertices leaves the graph connected. -/
theorem label_const (hT : T.card ≤ 2) {x y : V} (hx : x ∉ T) (hy : y ∉ T) : c x ↔ c y := by
  classical
  by_cases ho : ∃ a ∈ T, S.neg a ∈ T
  · obtain ⟨a, ha, ha'⟩ := ho
    refine label_opposite hc (a := a) (fun x => ?_) hx hy
    have h2 : ({a, S.neg a} : Finset V) = T := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rwa [Finset.card_pair (S.neg_ne a).symm]
    rw [← h2]
    simp
  · push Not at ho
    let good : Fin n → Prop := fun i =>
      ∀ x ∈ T, ∀ y ∈ T, x ∈ range (S.P i) → y ∈ range (S.P i) → x = y
    have hg : ∀ x, ∃ i, good i ∧ x ∈ range (S.P i) := by
      intro x
      obtain ⟨i, i', hne, hi, hi'⟩ := S.surj x
      by_cases h1 : good i
      · exact ⟨i, h1, hi⟩
      by_cases h2 : good i'
      · exact ⟨i', h2, hi'⟩
      exfalso
      simp only [good] at h1 h2
      push Not at h1 h2
      obtain ⟨u, hu, v, hv, hui, hvi, huv⟩ := h1
      obtain ⟨u', hu', v', hv', hui', hvi', huv'⟩ := h2
      have hT2 : ({u, v} : Finset V) = T := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rwa [Finset.card_pair huv]
      rw [← hT2] at hu' hv'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
      have h3 : u ∈ range (S.P i') ∧ v ∈ range (S.P i') := by
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact absurd rfl huv'
        · exact ⟨hui', hvi'⟩
        · exact ⟨hvi', hui'⟩
        · exact absurd rfl huv'
      rcases S.common hne hui h3.1 hvi h3.2 with h | h
      · exact huv h.symm
      · exact ho u hu (h ▸ hv)
    obtain ⟨i, gi, hi⟩ := hg x
    obtain ⟨i', gi', hi'⟩ := hg y
    by_cases hne : i = i'
    · subst hne
      exact label_good hc i gi hi hx hi' hy
    obtain ⟨q, hq, hq', -⟩ := S.inter i i' hne
    by_cases hqT : q ∈ T
    · have h := ho q hqT
      rw [label_good hc i gi hi hx (S.neg_mem hq) h,
        label_good hc i' gi' (S.neg_mem hq') h hi' hy]
    · rw [label_good hc i gi hi hx hq hqT, label_good hc i' gi' hq' hqT hi' hy]

end Connected

/-- The graph of a curve system with `0 < n` and a finite vertex set is 3-connected. -/
theorem isThreeConnected [Fintype V] (hn : 0 < n) : IsThreeConnected S.graph := by
  have hinj : Function.Injective fun j : Fin 4 => S.P ⟨0, hn⟩ (j : ℕ) := by
    intro a b h
    have h1 := S.P_inj _ _ _ h
    have h2 := S.two_le ⟨0, hn⟩
    have h3 : ((a : ℕ) : ℤ) - (b : ℕ) = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd h1 ?_
      rw [abs_lt]
      have := a.2
      have := b.2
      constructor <;> omega
    exact Fin.ext (by omega)
  have hcard : 4 ≤ Nat.card V := by
    simpa using Nat.card_le_card_of_injective _ hinj
  refine ⟨hcard, fun T hT => ?_⟩
  have hne : ∃ x, x ∉ T := by
    by_contra h
    push Not at h
    have h1 := Finset.card_le_card (fun x _ => h x : (Finset.univ : Finset V) ⊆ T)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
    omega
  obtain ⟨x₀, hx₀⟩ := hne
  have : Nonempty {v | v ∉ T} := ⟨⟨x₀, hx₀⟩⟩
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  let c : V → Prop := fun w => ∃ hw : w ∉ T, (S.graph.induce {v | v ∉ T}).Reachable ⟨x, hx⟩ ⟨w, hw⟩
  have hc : ∀ a b, a ∉ T → b ∉ T → S.graph.Adj a b → (c a ↔ c b) := by
    intro a b ha hb hab
    have h1 : (S.graph.induce {v | v ∉ T}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
    exact ⟨fun ⟨_, h⟩ => ⟨hb, h.trans h1.reachable⟩, fun ⟨_, h⟩ => ⟨ha, h.trans h1.symm.reachable⟩⟩
  obtain ⟨_, h⟩ := (label_const hc hT hx hy).1 ⟨hx, SimpleGraph.Reachable.refl _⟩
  exact h

end CurveSystem

end PseudolineNOver3LowerBou
