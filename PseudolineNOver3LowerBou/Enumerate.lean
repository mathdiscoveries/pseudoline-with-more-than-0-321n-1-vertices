/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Graph
public import PseudolineNOver3LowerBou.Lift
public import PseudolineNOver3LowerBou.Count
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The vertices of an arrangement in order

For an arrangement of `n ≥ 2` pseudolines, not all through one point, the lifted pseudolines pass
through the lifted vertices in a definite order. This gives a system of curves whose graph is drawn
on the sphere by the arcs between consecutive vertices.
-/

public section

open Set Topology

namespace PseudolineNOver3LowerBou

/-- A nonempty finite set of numbers in `[0, 1)`, repeated with period `1`, can be listed in
increasing order by the integers. -/
theorem exists_enum (F : Finset ℝ) (hF : ∀ x ∈ F, 0 ≤ x ∧ x < 1) (hk : 0 < F.card) :
    ∃ z : ℤ → ℝ, StrictMono z ∧ (∀ j, z (j + F.card) = z j + 1) ∧
      ∀ t, Int.fract t ∈ F ↔ ∃ j, z j = t := by
  let k : ℤ := F.card
  have hk' : 0 < k := Int.natCast_pos.2 hk
  let g : Fin F.card ↪o ℝ := F.orderEmbOfFin rfl
  have hr : ∀ j : ℤ, (j % k).toNat < F.card := fun j => by
    have h1 := Int.emod_nonneg j hk'.ne'
    have h2 := Int.emod_lt_of_pos j hk'
    omega
  let z : ℤ → ℝ := fun j => (j / k : ℤ) + g ⟨(j % k).toNat, hr j⟩
  have hg : ∀ m, 0 ≤ g m ∧ g m < 1 := fun m => hF _ (F.orderEmbOfFin_mem rfl m)
  -- the value at quotient `q` and remainder `r`
  have hz : ∀ (q : ℤ) (r : Fin F.card), z (q * k + (r : ℕ)) = q + g r := by
    intro q r
    have h1 : ((r : ℕ) : ℤ) < k := Int.ofNat_lt.2 r.2
    have h2 : (q * k + (r : ℕ)) / k = q := by
      rw [add_comm, Int.add_mul_ediv_right _ _ hk'.ne', Int.ediv_eq_zero_of_lt (by omega) h1,
        zero_add]
    have h3 : (q * k + (r : ℕ)) % k = (r : ℕ) := by
      rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) h1]
    have h4 : (⟨((q * k + (r : ℕ)) % k).toNat, hr _⟩ : Fin F.card) = r :=
      Fin.ext (by simp only [h3, Int.toNat_natCast])
    simp only [z, h4, h2]
  have hsplit : ∀ j : ℤ, ∃ (q : ℤ) (r : Fin F.card), j = q * k + (r : ℕ) := fun j => by
    refine ⟨j / k, ⟨(j % k).toNat, hr j⟩, ?_⟩
    have h1 := Int.emod_nonneg j hk'.ne'
    have h2 := Int.mul_ediv_add_emod j k
    simp only [Int.toNat_of_nonneg h1]
    linear_combination -h2
  refine ⟨z, strictMono_int_of_lt_succ fun j => ?_, fun j => ?_, fun t => ⟨fun ht => ?_, ?_⟩⟩
  · obtain ⟨q, r, rfl⟩ := hsplit j
    rw [hz]
    by_cases h : (r : ℕ) + 1 < F.card
    · have h1 := hz q ⟨r + 1, h⟩
      rw [show q * k + (r : ℕ) + 1 = q * k + ((r + 1 : ℕ) : ℤ) by push_cast; ring, h1]
      have h2 : g r < g ⟨r + 1, h⟩ := g.strictMono (Fin.lt_def.2 (Nat.lt_succ_self _))
      linarith
    · have h1 := hz (q + 1) ⟨0, hk⟩
      have h2 : ((r : ℕ) : ℤ) + 1 = k := by
        have := r.2
        change ((r : ℕ) : ℤ) + 1 = (F.card : ℤ)
        omega
      rw [show q * k + (r : ℕ) + 1 = (q + 1) * k + ((0 : ℕ) : ℤ) by
        push_cast; linear_combination h2, h1]
      push_cast
      linarith [(hg r).2, (hg ⟨0, hk⟩).1]
  · obtain ⟨q, r, rfl⟩ := hsplit j
    change z (q * k + (r : ℕ) + k) = _
    rw [show q * k + (r : ℕ) + k = (q + 1) * k + (r : ℕ) by ring, hz, hz]
    push_cast
    ring
  · have h1 : Int.fract t ∈ range g := by
      rw [F.range_orderEmbOfFin rfl]
      exact ht
    obtain ⟨r, hr⟩ := h1
    exact ⟨⌊t⌋ * k + (r : ℕ), by rw [hz, hr, Int.floor_add_fract]⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨q, r, rfl⟩ := hsplit j
    rw [hz, Int.fract_intCast_add, Int.fract_eq_self.2 (hg r)]
    exact F.orderEmbOfFin_mem rfl r

/-! ## One curve with its vertices -/

/-- The path `Γ` reaches the opposite point after one turn, and passes through the points of `T`
exactly at the times `z j`, with `k` such times in one turn. -/
structure Marked (T : Set S2) (Γ : ℝ → S2) (z : ℤ → ℝ) (k : ℕ) : Prop where
  continuous : Continuous Γ
  anti : ∀ t, Γ (t + 1) = -Γ t
  inj : ∀ s t, toRP2 (Γ s) = toRP2 (Γ t) → ∃ m : ℤ, s = t + m
  mono : StrictMono z
  add : ∀ j, z (j + k) = z j + 1
  times : ∀ t, Γ t ∈ T ↔ ∃ j, z j = t

namespace Marked

variable {T : Set S2} {Γ : ℝ → S2} {z : ℤ → ℝ} {k : ℕ} (h : Marked T Γ z k)
include h

theorem add_mul (j m : ℤ) : z (j + k * m) = z j + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show j + (k : ℤ) * (m + 1) = j + k * m + k by ring, h.add, ih]
    push_cast
    ring
  | pred m ih =>
    have := h.add (j + k * (-m - 1))
    rw [show j + (k : ℤ) * (-m - 1) + k = j + k * -m by ring, ih] at this
    push_cast at this ⊢
    linarith

theorem even_shift (t : ℝ) (c : ℤ) : Γ (t + 2 * c) = Γ t := by
  have h2 : Function.Periodic Γ 2 := fun t => by
    rw [← one_add_one_eq_two, ← add_assoc, h.anti, h.anti, neg_neg]
  have := h2.int_mul c t
  rwa [mul_comm] at this

/-- Times that give the same point differ by an even number of half turns. -/
theorem eq_shift {s t : ℝ} (hst : Γ s = Γ t) : ∃ c : ℤ, s = t + 2 * c := by
  obtain ⟨m, hm⟩ := h.inj s t (by rw [hst])
  obtain ⟨c, hc | hc⟩ := Int.even_or_odd' m
  · exact ⟨c, by rw [hm, hc]; push_cast; ring⟩
  · exfalso
    have h1 : s = t + 1 + 2 * c := by rw [hm, hc]; push_cast; ring
    rw [h1, h.even_shift, h.anti] at hst
    exact S2_ne_neg _ hst.symm

theorem mark_mem (j : ℤ) : Γ (z j) ∈ T := (h.times _).2 ⟨j, rfl⟩

theorem mark_inj {j j' : ℤ} (hj : Γ (z j) = Γ (z j')) : (2 * k : ℤ) ∣ j - j' := by
  obtain ⟨c, hc⟩ := h.eq_shift hj
  refine ⟨c, ?_⟩
  have h1 : z j = z (j' + k * (2 * c)) := by rw [h.add_mul, hc]; push_cast; ring
  have h2 := h.mono.injective h1
  linear_combination h2

/-- The arc between two consecutive points of `T`. -/
theorem arc_mark {j : ℤ} {t : ℝ} (ht : t ∈ Icc (z j) (z (j + 1))) (hT : Γ t ∈ T) :
    t = z j ∨ t = z (j + 1) := by
  obtain ⟨m, rfl⟩ := (h.times t).1 hT
  have h1 := h.mono.le_iff_le.1 ht.1
  have h2 := h.mono.le_iff_le.1 ht.2
  rcases (by omega : m = j ∨ m = j + 1) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem gap_lt (hk : 1 ≤ k) (j : ℤ) : z (j + 1) ≤ z j + 1 := by
  rw [← h.add]
  exact h.mono.monotone (by omega)

theorem isArcBetween (hk : 1 ≤ k) (j : ℤ) :
    IsArcBetween (Γ '' Icc (z j) (z (j + 1))) (Γ (z j)) (Γ (z (j + 1))) := by
  have hlt := h.mono (show j < j + 1 by omega)
  have hle := h.gap_lt hk j
  refine ⟨fun s => Γ (z j + (z (j + 1) - z j) * s), h.continuous.comp (by fun_prop), ?_, ?_, ?_, ?_⟩
  · intro s t hst
    obtain ⟨c, hc⟩ := h.eq_shift hst
    have hs := s.2
    have ht := t.2
    have h1 : (z (j + 1) - z j) * ((s : ℝ) - t) = 2 * c := by linarith
    have h2 : |(2 : ℝ) * c| ≤ 1 := by
      rw [← h1, abs_mul, abs_of_pos (sub_pos.2 hlt)]
      have h3 : |(s : ℝ) - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      have h4 := abs_nonneg ((s : ℝ) - t)
      nlinarith
    have h3 : c = 0 := by
      have h4 := abs_le.1 h2
      have h5 : (-1 : ℝ) < c := by linarith [h4.1]
      have h6 : (c : ℝ) < 1 := by linarith [h4.2]
      have : -1 < c := by exact_mod_cast h5
      have : c < 1 := by exact_mod_cast h6
      omega
    rw [h3, Int.cast_zero, mul_zero] at h1
    rcases mul_eq_zero.1 h1 with h4 | h4
    · linarith
    · exact Subtype.ext (by linarith)
  · simp
  · simp
  · ext x
    constructor
    · rintro ⟨s, rfl⟩
      have h1 := mul_nonneg (sub_pos.2 hlt).le s.2.1
      have h2 := mul_le_mul_of_nonneg_left s.2.2 (sub_pos.2 hlt).le
      exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have h0 := sub_pos.2 hlt
      refine ⟨⟨(t - z j) / (z (j + 1) - z j), div_nonneg (by linarith [ht.1]) h0.le,
        (div_le_one h0).2 (by linarith [ht.2])⟩, ?_⟩
      change Γ (z j + (z (j + 1) - z j) * ((t - z j) / (z (j + 1) - z j))) = Γ t
      rw [mul_div_cancel₀ _ h0.ne', add_sub_cancel]

/-- Two arcs of the same curve that share a point outside `T` are the same arc. -/
theorem arc_eq {j j' : ℤ} {x : S2} (hx : x ∈ Γ '' Icc (z j) (z (j + 1)))
    (hx' : x ∈ Γ '' Icc (z j') (z (j' + 1))) (hT : x ∉ T) : (2 * k : ℤ) ∣ j - j' := by
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨t', ht', hE⟩ := hx'
  obtain ⟨c, hc⟩ := h.eq_shift hE.symm
  have h1 : z (j' + k * (2 * c)) = z j' + 2 * c := by rw [h.add_mul]; push_cast; ring
  have h2 : z (j' + k * (2 * c) + 1) = z (j' + 1) + 2 * c := by
    rw [show j' + (k : ℤ) * (2 * c) + 1 = j' + 1 + k * (2 * c) by ring, h.add_mul]
    push_cast
    ring
  have hne : ∀ m, z m ≠ t := fun m hm => hT ((h.times t).2 ⟨m, hm⟩)
  have h3 : z j < z (j' + k * (2 * c) + 1) := by
    refine lt_of_le_of_ne ht.1 (hne j) |>.trans_le ?_
    rw [h2, hc]
    linarith [ht'.2]
  have h4 : z (j' + k * (2 * c)) < z (j + 1) := by
    refine lt_of_lt_of_le (lt_of_le_of_ne ?_ (hne _)) ht.2
    rw [h1, hc]
    linarith [ht'.1]
  have h5 := h.mono.lt_iff_lt.1 h3
  have h6 := h.mono.lt_iff_lt.1 h4
  have h7 : j = j' + k * (2 * c) := by omega
  exact ⟨c, by linear_combination h7⟩

/-- The lifted arcs repeat after a full circuit on the sphere, or two turns in the projective
plane (`2k` steps). -/
theorem arc_congr {j j' : ℤ} (hj : (2 * k : ℤ) ∣ j - j') :
    Γ '' Icc (z j) (z (j + 1)) ⊆ Γ '' Icc (z j') (z (j' + 1)) := by
  obtain ⟨c, hc⟩ := hj
  have h0 : j = j' + k * (2 * c) := by linear_combination hc
  have h1 : z j = z j' + 2 * c := by rw [h0, h.add_mul]; push_cast; ring
  have h2 : z (j + 1) = z (j' + 1) + 2 * c := by
    rw [h0, show j' + (k : ℤ) * (2 * c) + 1 = j' + 1 + k * (2 * c) by ring, h.add_mul]
    push_cast
    ring
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨t - 2 * c, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  rw [← h.even_shift (t - 2 * c) c, sub_add_cancel]

end Marked

theorem IsArcBetween.symm {T : Set S2} {x y : S2} (h : IsArcBetween T x y) :
    IsArcBetween T y x := by
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := h
  refine ⟨γ ∘ unitInterval.symm, h1.comp unitInterval.continuous_symm,
    h2.comp unitInterval.symm_bijective.injective, ?_, ?_, ?_⟩
  · simp [h4]
  · simp [h3]
  · rw [unitInterval.symm_bijective.surjective.range_comp, h5]

/-! ## The drawing -/

/-- A system of curves carried by marked paths on the sphere has a planar graph if any two different
paths meet only in points of `T`. -/
theorem CurveSystem.isPlanar {n : ℕ} {T : Set S2} (S : CurveSystem n T) {Γ : Fin n → ℝ → S2}
    {z : Fin n → ℤ → ℝ} (h : ∀ i, Marked T (Γ i) (z i) (S.k i))
    (hP : ∀ i j, (S.P i j : S2) = Γ i (z i j))
    (hmeet : ∀ i i', i ≠ i' → ∀ x, x ∈ range (Γ i) → x ∈ range (Γ i') → x ∈ T) :
    IsPlanar S.graph := by
  let arc : Sym2 T → Set S2 := fun e =>
    {x | ∃ i j, e = s(S.P i j, S.P i (j + 1)) ∧ x ∈ Γ i '' Icc (z i j) (z i (j + 1))}
  have hk : ∀ i, 1 ≤ S.k i := fun i => le_trans one_le_two (S.two_le i)
  -- the arc of an edge
  have harc : ∀ i j, arc s(S.P i j, S.P i (j + 1)) = Γ i '' Icc (z i j) (z i (j + 1)) := by
    intro i j
    refine Subset.antisymm ?_ fun x hx => ⟨i, j, rfl, hx⟩
    rintro x ⟨i', j', he, hx⟩
    rw [Sym2.eq_iff] at he
    obtain rfl : i = i' := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact S.curve_eq ⟨j', h1.symm⟩ ⟨j' + 1, h2.symm⟩
      · exact S.curve_eq ⟨j' + 1, h1.symm⟩ ⟨j', h2.symm⟩
    refine (h i).arc_congr ?_ hx
    rcases he with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact S.P_inj i _ _ h1.symm
    · exfalso
      have h3 := S.P_inj i _ _ h1
      have h4 := S.P_inj i _ _ h2
      have h5 := Int.le_of_dvd (by norm_num) (show (2 * S.k i : ℤ) ∣ 2 by
        have := dvd_sub h4 h3
        rwa [show j + 1 - j' - (j - (j' + 1)) = 2 by ring] at this)
      have := S.two_le i
      omega
  have hedge : ∀ e ∈ S.graph.edgeSet, ∃ i j, e = s(S.P i j, S.P i (j + 1)) := by
    intro e
    induction e with
    | _ x y =>
      rintro ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨i, j, rfl⟩
      · exact ⟨i, j, Sym2.eq_swap⟩
  have hav : ∀ e ∈ S.graph.edgeSet, ∀ u : T, (u : S2) ∈ arc e → u ∈ e := by
    intro e he u hu
    obtain ⟨i, j, rfl⟩ := hedge e he
    rw [harc] at hu
    obtain ⟨t, ht, htu⟩ := hu
    rw [Sym2.mem_iff]
    rcases (h i).arc_mark ht (by rw [htu]; exact u.2) with rfl | rfl
    · exact Or.inl (Subtype.ext (by rw [hP, htu]))
    · exact Or.inr (Subtype.ext (by rw [hP, htu]))
  refine ⟨Subtype.val, arc, Subtype.val_injective, fun v w hvw => ?_, hav,
    fun e he f hf hne x hx => ?_⟩
  · obtain ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hvw
    · rw [harc, hP, hP]
      exact (h i).isArcBetween (hk i) j
    · rw [Sym2.eq_swap, harc, hP, hP]
      exact ((h i).isArcBetween (hk i) j).symm
  · by_cases hT : x ∈ T
    · exact ⟨⟨x, hT⟩, hav e he _ hx.1, hav f hf _ hx.2, rfl⟩
    · exfalso
      obtain ⟨i, j, rfl⟩ := hedge e he
      obtain ⟨i', j', rfl⟩ := hedge f hf
      rw [harc, harc] at hx
      obtain rfl : i = i' := by
        by_contra hii
        exact hT (hmeet i i' hii x (image_subset_range _ _ hx.1) (image_subset_range _ _ hx.2))
      have hd := (h i).arc_eq hx.1 hx.2 hT
      refine hne ?_
      rw [S.P_congr hd, S.P_congr (j := j + 1) (j' := j' + 1) (by
        rwa [show j + 1 - (j' + 1) = j - j' by ring])]

/-! ## The system of an arrangement -/

namespace PseudolineArrangement

variable {n : ℕ} (A : PseudolineArrangement n)

/-- The points of the sphere over the vertices. -/
@[expose] def sphereVertices : Set S2 := {x | toRP2 x ∈ A.vertexSet}

theorem finite_sphereVertices : A.sphereVertices.Finite := by
  refine A.finite_vertexSet.preimage' fun u _ => ?_
  obtain ⟨x, rfl⟩ := toRP2_surjective u
  refine (Set.toFinite {x, -x}).subset fun y hy => ?_
  exact toRP2_eq_iff.1 hy

theorem exists_marked (hn : 2 ≤ n) (hpen : ¬ A.IsPencil) (i : Fin n) : ∃ Γ z,
    Marked A.sphereVertices Γ z (A.vertsOn i) ∧ ∀ x : S2, toRP2 x ∈ A.curve i ↔ x ∈ range Γ := by
  obtain ⟨Γ, hc, ha, hinj, hr⟩ := A.exists_lift hn i
  have hs : ∀ (t : ℝ) (m : ℤ), toRP2 (Γ (t + m)) = toRP2 (Γ t) := by
    intro t m
    have h1 : Function.Periodic (fun t => toRP2 (Γ t)) 1 := fun t => by
      simp only [ha, toRP2_neg]
    have := h1.int_mul m t
    simpa using this
  have hfr : ∀ t, toRP2 (Γ (Int.fract t)) = toRP2 (Γ t) := fun t => by
    have := hs (Int.fract t) ⌊t⌋
    rw [Int.fract_add_floor] at this
    exact this.symm
  let f : ℝ → RP2 := fun t => toRP2 (Γ t)
  let F : Set ℝ := {t | t ∈ Ico 0 1 ∧ f t ∈ A.vertexSet}
  have hfi : InjOn f F := by
    intro s hs' t ht' hst
    obtain ⟨m, hm⟩ := hinj s t hst
    have h1 : (-1 : ℝ) < m := by linarith [hs'.1.1, ht'.1.2]
    have h2 : (m : ℝ) < 1 := by linarith [hs'.1.2, ht'.1.1]
    have h3 : m = 0 := by
      have : -1 < m := by exact_mod_cast h1
      have : m < 1 := by exact_mod_cast h2
      omega
    rw [hm, h3, Int.cast_zero, add_zero]
  have him : f '' F = A.vertexSet ∩ A.curve i := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht.2, (hr _).2 ⟨t, rfl⟩⟩
    · rintro ⟨hu, hui⟩
      obtain ⟨x, rfl⟩ := toRP2_surjective u
      obtain ⟨t, rfl⟩ := (hr x).1 hui
      refine ⟨Int.fract t, ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩, hfr t⟩
      change toRP2 (Γ (Int.fract t)) ∈ A.vertexSet
      rw [hfr]
      exact hu
  have hfin : F.Finite := Set.Finite.of_finite_image
    (by rw [him]; exact A.finite_vertexSet.subset inter_subset_left) hfi
  have hcard : hfin.toFinset.card = A.vertsOn i := by
    rw [← Set.ncard_eq_toFinset_card F hfin, vertsOn, ← him, Set.ncard_def,
      Set.ncard_def, hfi.encard_image]
  have hpos : 0 < hfin.toFinset.card := by
    have := A.two_le_vertsOn hn hpen i
    omega
  obtain ⟨z, hz1, hz2, hz3⟩ := exists_enum hfin.toFinset
    (fun x hx => ((hfin.mem_toFinset).1 hx).1) hpos
  refine ⟨Γ, z, ⟨hc, ha, hinj, hz1, by rw [← hcard]; exact hz2, fun t => ?_⟩, hr⟩
  rw [← hz3, hfin.mem_toFinset]
  change toRP2 (Γ t) ∈ A.vertexSet ↔
    Int.fract t ∈ Ico (0 : ℝ) 1 ∧ toRP2 (Γ (Int.fract t)) ∈ A.vertexSet
  rw [hfr]
  exact ⟨fun h => ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, h⟩, fun h => h.2⟩

/-- The lifted arrangement as a system of curves with a planar graph. -/
theorem exists_system (hn : 2 ≤ n) (hpen : ¬ A.IsPencil) :
    ∃ S : CurveSystem n A.sphereVertices, (∀ v, (S.neg v : S2) = -(v : S2)) ∧
      (∀ i v, v ∈ range (S.P i) ↔ toRP2 (v : S2) ∈ A.curve i) ∧
        (∀ i, S.k i = A.vertsOn i) ∧ IsPlanar S.graph := by
  choose Γ z h hr using A.exists_marked hn hpen
  have hnegT : ∀ x ∈ A.sphereVertices, -x ∈ A.sphereVertices := fun x hx => by
    change toRP2 (-x) ∈ A.vertexSet
    rw [toRP2_neg]
    exact hx
  let P : Fin n → ℤ → A.sphereVertices := fun i j => ⟨Γ i (z i j), (h i).mark_mem j⟩
  have hmem : ∀ i v, v ∈ range (P i) ↔ toRP2 (v : S2) ∈ A.curve i := by
    intro i v
    rw [hr]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨t, ht⟩
      obtain ⟨j, hj⟩ := ((h i).times t).1 (by rw [ht]; exact v.2)
      exact ⟨j, Subtype.ext (by rw [← ht, ← hj])⟩
  let S : CurveSystem n A.sphereVertices :=
    { neg := fun v => ⟨-(v : S2), hnegT _ v.2⟩
      k := A.vertsOn
      P := P
      neg_neg := fun v => Subtype.ext (neg_neg (v : S2))
      neg_ne := fun v hv => S2_ne_neg (v : S2) (congrArg Subtype.val hv).symm
      two_le := A.two_le_vertsOn hn hpen
      P_add := fun i j => Subtype.ext (by
        change Γ i (z i (j + A.vertsOn i)) = -Γ i (z i j)
        rw [(h i).add, (h i).anti])
      P_inj := fun i j j' hj => (h i).mark_inj (congrArg Subtype.val hj)
      inter := fun i i' hne => by
        obtain ⟨q, hq, -⟩ := A.cross i i' hne
        have hq1 : q ∈ A.curve i ∩ A.curve i' := by rw [hq]; exact mem_singleton q
        obtain ⟨x, rfl⟩ := toRP2_surjective q
        refine ⟨⟨x, i, i', hne, hq1.1, hq1.2⟩, (hmem _ _).2 hq1.1, (hmem _ _).2 hq1.2, ?_⟩
        intro y hy hy'
        have h1 : toRP2 (y : S2) ∈ A.curve i ∩ A.curve i' := ⟨(hmem _ _).1 hy, (hmem _ _).1 hy'⟩
        rw [hq] at h1
        exact (toRP2_eq_iff.1 h1).imp Subtype.ext Subtype.ext
      surj := fun x => by
        obtain ⟨i, i', hne, h1, h2⟩ := x.2
        exact ⟨i, i', hne, (hmem _ _).2 h1, (hmem _ _).2 h2⟩
      nonpencil := fun x => by
        by_contra hx
        push Not at hx
        exact hpen ⟨toRP2 (x : S2), fun i => (hmem _ _).1 (hx i)⟩ }
  refine ⟨S, fun _ => rfl, hmem, fun _ => rfl, S.isPlanar h (fun _ _ => rfl) ?_⟩
  exact fun i i' hne x hx hx' => ⟨i, i', hne, (hr _ _).2 hx, (hr _ _).2 hx'⟩

end PseudolineArrangement

end PseudolineNOver3LowerBou
