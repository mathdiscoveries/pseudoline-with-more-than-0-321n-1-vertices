/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Radial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The symmetry of the polyhedron is the antipodal map

The isometry that realises the involution of a curve system on an edge-tangent polyhedron is
`x ↦ -x`. A reflection or the identity would fix a point of some curve. A half-turn would let
the curves be compared by which of them can be reached from a pole off the other; three curves
without a common vertex make this comparison contradictory.
-/

public section

open Set

namespace PseudolineNOver3LowerBou

/-- Two vectors of three-space have a common unit normal. -/
theorem exists_unit_orth (x y : E3) : ∃ m : E3, ‖m‖ = 1 ∧ inner ℝ x m = 0 ∧ inner ℝ y m = 0 := by
  let f : E3 →ₗ[ℝ] ℝ × ℝ :=
    ((innerSL ℝ x : E3 →L[ℝ] ℝ) : E3 →ₗ[ℝ] ℝ).prod ((innerSL ℝ y : E3 →L[ℝ] ℝ) : E3 →ₗ[ℝ] ℝ)
  have hf : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hf
  have h1 : inner ℝ x m = 0 ∧ inner ℝ y m = 0 := by
    have := LinearMap.mem_ker.1 hm
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  refine ⟨‖m‖⁻¹ • m, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hm0)]
  · rw [real_inner_smul_right, h1.1, mul_zero]
  · rw [real_inner_smul_right, h1.2, mul_zero]

theorem exists_basis_of_orth {u v w : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : inner ℝ u v = 0) (huw : inner ℝ u w = 0) (hvw : inner ℝ v w = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 0 = u ∧ b 1 = v ∧ b 2 = w := by
  have ho : Orthonormal ℝ ![u, v, w] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hu, hv, hw, huv, huw, hvw, real_inner_comm]
  have hs : ⊤ ≤ Submodule.span ℝ (range ![u, v, w]) := by
    rw [ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)]
  refine ⟨OrthonormalBasis.mk ho hs, ?_, ?_, ?_⟩ <;> simp

theorem offCone_smul {Q : ℝ → E3} {x : E3} (hx : x ∈ OffCone Q) {c : ℝ} (hc : 0 < c) :
    c • x ∈ OffCone Q := by
  refine ⟨smul_ne_zero hc.ne' hx.1, fun t d hd h => hx.2 t (c⁻¹ * d) (by positivity) ?_⟩
  rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

theorem joinedIn_smul {Q : ℝ → E3} {x : E3} (hx : x ∈ OffCone Q) {c : ℝ} (hc : 0 < c) :
    JoinedIn (OffCone Q) x (c • x) := by
  have h1 : IsPathConnected (Ioi (0 : ℝ)) := (convex_Ioi _).isPathConnected ⟨1, one_pos⟩
  have h2 := h1.image' (f := fun s : ℝ => s • x) (by fun_prop)
  refine (h2.joinedIn _ ⟨1, mem_Ioi.2 one_pos, one_smul _ _⟩ _ ⟨c, hc, rfl⟩).mono ?_
  rintro _ ⟨s, hs, rfl⟩
  exact offCone_smul hx hs

namespace CurveSystem.Realizes

variable {n : ℕ} {V : Type} [Fintype V] {S : CurveSystem n V} {p : V → E3} {T : E3 →ₗ[ℝ] E3}
  (hT : S.Realizes p T)
include hT

/-- If the isometry is not `-1`, it is the half-turn about some axis. -/
theorem exists_axis (hn : 0 < n) (hne : ∃ x, T x ≠ -x) :
    ∃ u : E3, ‖u‖ = 1 ∧ T u = u ∧ ∀ x, inner ℝ u x = 0 → T x = -x := by
  have fixed : ∀ x, T (x + T x) = x + T x := fun x => by rw [map_add, hT.map_map, add_comm]
  have unit : ∀ x : E3, x ≠ 0 → T x = x → ‖‖x‖⁻¹ • x‖ = 1 ∧ T (‖x‖⁻¹ • x) = ‖x‖⁻¹ • x :=
    fun x hx h => ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)],
      by rw [map_smul, h]⟩
  obtain ⟨x, hx⟩ := hne
  have hx0 : x + T x ≠ 0 := fun h => hx (eq_neg_of_add_eq_zero_right h)
  obtain ⟨hu, hu'⟩ := unit _ hx0 (fixed x)
  set u := ‖x + T x‖⁻¹ • (x + T x)
  refine ⟨u, hu, hu', fun y hy => ?_⟩
  by_contra hy'
  have hy0 : y + T y ≠ 0 := fun h => hy' (eq_neg_of_add_eq_zero_right h)
  obtain ⟨hv, hv'⟩ := unit _ hy0 (fixed y)
  have huv : inner ℝ u (‖y + T y‖⁻¹ • (y + T y)) = 0 := by
    rw [real_inner_smul_right, inner_add_right, hT.inner_map_right, hu', hy, add_zero, mul_zero]
  set v := ‖y + T y‖⁻¹ • (y + T y)
  obtain ⟨m, hm, hum, hvm⟩ := exists_unit_orth u v
  obtain ⟨b, hb0, hb1, hb2⟩ := exists_basis_of_orth hu hv hm huv hum hvm
  have h0 : ∀ z, inner ℝ (b 0) (T z) = inner ℝ (b 0) z := fun z => by
    rw [hT.inner_map_right, hb0, hu']
  have h1 : ∀ z, inner ℝ (b 1) (T z) = inner ℝ (b 1) z := fun z => by
    rw [hT.inner_map_right, hb1, hv']
  have hTm : T m = (inner ℝ m (T m)) • m := by
    refine ext_coords b fun i => ?_
    rw [real_inner_smul_right]
    fin_cases i
    · change inner ℝ (b 0) (T m) = _ * inner ℝ (b 0) m
      rw [h0, hb0, hum, mul_zero]
    · change inner ℝ (b 1) (T m) = _ * inner ℝ (b 1) m
      rw [h1, hb1, hvm, mul_zero]
    · change inner ℝ (b 2) (T m) = _ * inner ℝ (b 2) m
      rw [hb2, real_inner_self_eq_norm_sq, hm]; ring
  have hsq : (inner ℝ m (T m)) = 1 ∨ (inner ℝ m (T m)) = -1 := by
    have h2 := hT.norm_map m
    rw [hTm, norm_smul, hm, mul_one, Real.norm_eq_abs] at h2
    exact eq_or_eq_neg_of_abs_eq h2
  have fix_of : ∀ z, inner ℝ (b 2) (T z) = inner ℝ (b 2) z → T z = z := by
    intro z hz
    refine ext_coords b fun i => ?_
    fin_cases i
    · exact h0 z
    · exact h1 z
    · exact hz
  have h2 : ∀ z, inner ℝ (b 2) (T z) = inner ℝ m (T m) * inner ℝ (b 2) z := fun z => by
    rw [hT.inner_map_right, hb2]
    conv_lhs => rw [hTm]
    rw [real_inner_smul_left]
  let i : Fin n := ⟨0, hn⟩
  rcases hsq with hs | hs
  · exact hT.radial_ne i 0 (fix_of _ (by rw [h2, hs, one_mul]))
  · have hc : Continuous fun t => inner ℝ (b 2) (S.radial p i t) :=
      continuous_const.inner (continuous_radial i)
    have hz : ∃ t, inner ℝ (b 2) (S.radial p i t) = 0 := by
      have e : inner ℝ (b 2) (S.radial p i (0 + S.k i)) = -inner ℝ (b 2) (S.radial p i 0) := by
        rw [hT.radial_add, h2, hs, neg_one_mul]
      rcases le_total (inner ℝ (b 2) (S.radial p i 0)) 0 with h | h
      · exact mem_range_of_exists_le_of_exists_ge hc ⟨0, h⟩ ⟨_, by rw [e]; linarith⟩
      · exact mem_range_of_exists_le_of_exists_ge hc ⟨_, by rw [e]; linarith⟩ ⟨0, h⟩
    obtain ⟨t, ht⟩ := hz
    exact hT.radial_ne i t (fix_of _ (by rw [h2, ht, mul_zero]))

omit [Fintype V] in
/-- The poles of a half-turn are separated by every curve. -/
theorem separated {u : E3} (hu : ‖u‖ = 1) (hu' : T u = u)
    (hu2 : ∀ x, inner ℝ u x = 0 → T x = -x) (i : Fin n) :
    ¬ JoinedIn (OffCone (S.radial p i)) u (-u) := by
  obtain ⟨v, hv, huv, -⟩ := exists_unit_orth u u
  obtain ⟨w, hw, huw, hvw⟩ := exists_unit_orth u v
  obtain ⟨b, hb0, hb1, hb2⟩ := exists_basis_of_orth hv hw hu hvw
    (by rw [real_inner_comm]; exact huv) (by rw [real_inner_comm]; exact huw)
  have hv' := hu2 v huv
  have hw' := hu2 w huw
  have := not_joinedIn_axis b (continuous_radial (S := S) (p := p) i)
    (radial_ne_zero hT.tangentGraph i) (k := S.k i) (fun t => ?_) (fun t => ?_) (fun t => ?_)
  · rwa [hb2] at this
  · rw [hT.radial_add, horiz, horiz, hT.inner_map_right, hT.inner_map_right, hb0, hb1, hv', hw',
      inner_neg_left, inner_neg_left]
    push_cast
    ring
  · rw [hT.radial_add, hT.inner_map_right, hb2, hu']
  · rw [hT.radial_add, hT.norm_map]

omit [Fintype V] in
theorem joined_map {u x : E3} (hu' : T u = u) {j : Fin n}
    (h : JoinedIn (OffCone (S.radial p j)) u x) : JoinedIn (OffCone (S.radial p j)) u (T x) := by
  have h1 := h.map (f := T) (LinearMap.continuous_of_finiteDimensional T).continuousOn
  rw [hu'] at h1
  refine h1.mono ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hT.off_map hy

omit [Fintype V] in
theorem joined_shift {u : E3} (hu' : T u = u) {i j : Fin n} {t : ℝ} (m : ℤ)
    (h : JoinedIn (OffCone (S.radial p j)) u (S.radial p i t)) :
    JoinedIn (OffCone (S.radial p j)) u (S.radial p i (t + m * S.k i)) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have := hT.joined_map hu' ih
    rw [← hT.radial_add] at this
    convert this using 2
    push_cast
    ring
  | pred m ih =>
    have := hT.joined_map hu' ih
    have e : S.radial p i (t + (-(m : ℤ) : ℤ) * S.k i) =
        T (S.radial p i (t + (-(m : ℤ) - 1 : ℤ) * S.k i)) := by
      rw [← hT.radial_add]
      congr 1
      push_cast
      ring
    rwa [e, hT.map_map] at this

/-- Needed to compare two different curves from a pole `u`, which `T` fixes: if one point of
curve `i` off curve `j` can be reached from `u` by a path off curve `j`, then every such point
can. -/
theorem joined_curve {u : E3} (hu' : T u = u) {i j : Fin n} (hij : i ≠ j) {s t : ℝ}
    (hs : S.radial p i s ∈ OffCone (S.radial p j)) (ht : S.radial p i t ∈ OffCone (S.radial p j))
    (h : JoinedIn (OffCone (S.radial p j)) u (S.radial p i s)) :
    JoinedIn (OffCone (S.radial p j)) u (S.radial p i t) := by
  obtain ⟨q, ⟨l, rfl⟩, hq, -⟩ := S.inter i j hij
  have hk : (0 : ℝ) < S.k i := by
    have := S.two_le i
    positivity
  have only : ∀ m : ℤ, S.P i m ∈ range (S.P j) → (S.k i : ℤ) ∣ m - l := by
    intro m hm
    rcases S.common hij ⟨l, rfl⟩ hq ⟨m, rfl⟩ hm with h | h
    · exact (Dvd.intro_left 2 rfl).trans (S.P_inj i _ _ h)
    · exact S.half_of_neg h
  have red : ∀ r, S.radial p i r ∈ OffCone (S.radial p j) →
      ∃ (r' : ℝ) (m : ℤ), r' ∈ Ioo (l : ℝ) (l + S.k i) ∧ r = r' + m * S.k i := by
    intro r hr
    have h1 := Int.floor_le ((r - l) / S.k i)
    have h2 := Int.lt_floor_add_one ((r - l) / S.k i)
    rw [le_div_iff₀ hk] at h1
    rw [div_lt_iff₀ hk] at h2
    refine ⟨r - ⌊(r - l) / S.k i⌋ * S.k i, ⌊(r - l) / S.k i⌋, ⟨?_, by linarith⟩, by ring⟩
    refine lt_of_le_of_ne (by linarith) fun h3 => ?_
    have h4 : r = ((l + ⌊(r - l) / S.k i⌋ * S.k i : ℤ) : ℝ) := by push_cast; linarith
    rw [h4] at hr
    refine not_off ?_ hr
    rcases S.P_half (i := i) (j := l + ⌊(r - l) / S.k i⌋ * S.k i) (j' := l)
      ⟨⌊(r - l) / S.k i⌋, by ring⟩ with h | h
    · rw [h]; exact hq
    · rw [h]; exact S.neg_mem hq
  obtain ⟨s', a, hs', rfl⟩ := red s hs
  obtain ⟨t', b, ht', rfl⟩ := red t ht
  have h1 := hT.joined_shift hu' (-a) h
  rw [show s' + a * S.k i + (-a : ℤ) * S.k i = s' by push_cast; ring] at h1
  refine hT.joined_shift hu' b (h1.trans ?_)
  have h2 : IsPathConnected (Ioo (l : ℝ) (l + S.k i)) :=
    (convex_Ioo _ _).isPathConnected ⟨s', hs'⟩
  refine ((h2.image' (continuous_radial (S := S) (p := p) i).continuousOn).joinedIn _
    ⟨s', hs', rfl⟩ _ ⟨t', ht', rfl⟩).mono ?_
  rintro _ ⟨r, hr, rfl⟩
  refine radial_off hT.tangentGraph hij fun m hm hP => ?_
  subst hm
  have h3 : l < m := by exact_mod_cast hr.1
  have h4 : m < l + S.k i := by exact_mod_cast hr.2
  have := Int.le_of_dvd (by omega) (only m hP)
  omega

/-- The comparison of two curves from a pole `u`. The proof goes from `u` to `-u` along a half great
circle that avoids the common vertices of the two curves, and takes the curve that is met first. -/
theorem first_hit {u : E3} (hu : ‖u‖ = 1) (hu' : T u = u)
    (hu2 : ∀ x, inner ℝ u x = 0 → T x = -x) {i j : Fin n} (hij : i ≠ j) :
    (∃ t, S.radial p i t ∈ OffCone (S.radial p j) ∧
        JoinedIn (OffCone (S.radial p j)) u (S.radial p i t)) ∨
      ∃ t, S.radial p j t ∈ OffCone (S.radial p i) ∧
        JoinedIn (OffCone (S.radial p i)) u (S.radial p j t) := by
  obtain ⟨q, hqi, hqj, hq⟩ := S.inter i j hij
  obtain ⟨m, hm, hum, hqm⟩ := exists_unit_orth u (p q)
  have hqm' : inner ℝ (p (S.neg q)) m = 0 := by
    rw [← hT.map_vertex, ← hT.inner_map, hT.map_map, hu2 m hum, inner_neg_right, hqm, neg_zero]
  let x : ℝ → E3 := fun φ => Real.cos φ • u + Real.sin φ • m
  have hx : Continuous x := by fun_prop
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have hup : ∀ i, u ∈ OffCone (S.radial p i) := fun i => hT.off_of_fixed i hu0 hu'
  have hdn : ∀ i, -u ∈ OffCone (S.radial p i) := fun i =>
    hT.off_of_fixed i (neg_ne_zero.2 hu0) (by rw [map_neg, hu'])
  have x0 : x 0 = u := by simp [x]
  have xπ : x Real.pi = -u := by simp [x]
  have hxm : ∀ φ, inner ℝ (x φ) m = Real.sin φ := fun φ => by
    simp only [x, inner_add_left, real_inner_smul_left, hum, real_inner_self_eq_norm_sq, hm]
    ring
  have hxu : ∀ φ, inner ℝ u (x φ) = Real.cos φ := fun φ => by
    simp only [x, inner_add_right, real_inner_smul_right, hum, real_inner_self_eq_norm_sq, hu]
    ring
  have hx1 : ∀ φ, x φ ≠ 0 := fun φ h => by
    have h1 := hxm φ
    have h2 := hxu φ
    rw [h, inner_zero_left] at h1
    rw [h, inner_zero_right] at h2
    have := Real.sin_sq_add_cos_sq φ
    rw [← h1, ← h2] at this
    norm_num at this
  let C : Set ℝ := Icc 0 Real.pi ∩ x ⁻¹' (OffCone (S.radial p i) ∩ OffCone (S.radial p j))ᶜ
  have hC : IsCompact C := isCompact_Icc.inter_right
    ((((hT.isOpen_off i).inter (hT.isOpen_off j)).isClosed_compl).preimage hx)
  have hseg : ∀ a, 0 ≤ a → ∀ A : Set E3, (∀ φ ∈ Icc 0 a, x φ ∈ A) → JoinedIn A u (x a) := by
    intro a ha A hA
    have h2 : IsPathConnected (Icc (0 : ℝ) a) := (convex_Icc _ _).isPathConnected ⟨0, le_rfl, ha⟩
    have := (h2.image' hx.continuousOn).joinedIn _ ⟨0, ⟨le_rfl, ha⟩, rfl⟩ _ ⟨a, ⟨ha, le_rfl⟩, rfl⟩
    rw [x0] at this
    refine this.mono ?_
    rintro _ ⟨φ, hφ, rfl⟩
    exact hA φ hφ
  have hCn : C.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    refine hT.separated hu hu' hu2 i ?_
    rw [← xπ]
    refine hseg _ Real.pi_pos.le _ fun φ hφ => ?_
    by_contra h1
    have : φ ∈ C := ⟨hφ, fun h2 => h1 h2.1⟩
    rw [h] at this
    exact this
  obtain ⟨a, ⟨ha, haC⟩, hmin⟩ := hC.exists_isLeast hCn
  have before : ∀ φ, 0 ≤ φ → φ < a →
      x φ ∈ OffCone (S.radial p i) ∩ OffCone (S.radial p j) := by
    intro φ h0 h1
    by_contra h2
    exact absurd (hmin ⟨⟨h0, h1.le.trans ha.2⟩, h2⟩) (not_le.2 h1)
  have key : ∀ i j : Fin n, i ≠ j → (∀ y, y ∈ range (S.P i) → y ∈ range (S.P j) →
      inner ℝ (p y) m = 0) → (∀ φ, 0 ≤ φ → φ < a → x φ ∈ OffCone (S.radial p j)) →
      x a ∉ OffCone (S.radial p i) → ∃ t, S.radial p i t ∈ OffCone (S.radial p j) ∧
        JoinedIn (OffCone (S.radial p j)) u (S.radial p i t) := by
    intro i j hij hy hb hi
    have : ∃ t c : ℝ, 0 < c ∧ x a = c • S.radial p i t := by
      by_contra h
      push Not at h
      exact hi ⟨hx1 a, h⟩
    obtain ⟨t, c, hc, hxa⟩ := this
    have hoff : S.radial p i t ∈ OffCone (S.radial p j) := by
      refine radial_off hT.tangentGraph hij fun l hl hP => ?_
      have h1 := hxm a
      rw [hxa, hl, radial_int, real_inner_smul_left, hy _ ⟨l, rfl⟩ hP, mul_zero] at h1
      have h2 : a = 0 ∨ a = Real.pi := by
        by_contra h3
        push Not at h3
        exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne ha.1 h3.1.symm)
          (lt_of_le_of_ne ha.2 h3.2)).ne h1
      rcases h2 with h2 | h2
      · rw [h2, x0] at hi; exact hi (hup i)
      · rw [h2, xπ] at hi; exact hi (hdn i)
    have hxo : x a ∈ OffCone (S.radial p j) := by rw [hxa]; exact offCone_smul hoff hc
    refine ⟨t, hoff, ?_⟩
    have h1 := hseg a ha.1 (OffCone (S.radial p j)) fun φ hφ => by
      rcases hφ.2.eq_or_lt with h | h
      · rw [h]; exact hxo
      · exact hb φ hφ.1 h
    have h2 := joinedIn_smul hxo (inv_pos.2 hc)
    rw [hxa, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, ← hxa] at h2
    exact h1.trans h2
  have hyq : ∀ y, y ∈ range (S.P i) → y ∈ range (S.P j) → inner ℝ (p y) m = 0 := by
    intro y h1 h2
    rcases hq y h1 h2 with rfl | rfl
    · exact hqm
    · exact hqm'
  by_cases h : x a ∈ OffCone (S.radial p i)
  · have h' : x a ∉ OffCone (S.radial p j) := fun h' => haC ⟨h, h'⟩
    exact Or.inr (key j i hij.symm (fun y h1 h2 => hyq y h2 h1)
      (fun φ h1 h2 => (before φ h1 h2).1) h')
  · exact Or.inl (key i j hij hyq (fun φ h1 h2 => (before φ h1 h2).2) h)

omit [Fintype V] hT in
/-- The curves of a system cannot be ranked by a relation that only depends on the side of a
curve on which the common vertices lie. -/
theorem _root_.PseudolineNOver3LowerBou.CurveSystem.no_ranking (S : CurveSystem n V) (hn : 0 < n)
    (W : Fin n → Fin n → Prop) (up : ∀ i j, i ≠ j → W i j ∨ W j i)
    (asymm : ∀ i j, i ≠ j → W i j → ¬ W j i)
    (share : ∀ i j k, i ≠ j → k ≠ j → ∀ y, y ∈ range (S.P i) → y ∈ range (S.P k) →
      y ∉ range (S.P j) → W i j → W k j) : False := by
  have hx₀ : ∃ i j k : Fin n, i ≠ k ∧ ∃ y, y ∈ range (S.P i) ∧ y ∈ range (S.P k) ∧
      y ∉ range (S.P j) := by
    obtain ⟨j, hj⟩ := S.nonpencil (S.P ⟨0, hn⟩ 0)
    obtain ⟨i, k, h1, h2, h3⟩ := S.surj (S.P ⟨0, hn⟩ 0)
    exact ⟨i, j, k, h1, _, h2, h3, hj⟩
  obtain ⟨i, j, k, hik, y, hyi, hyk, hyj⟩ := hx₀
  have hij : i ≠ j := by rintro rfl; exact hyj hyi
  have hkj : k ≠ j := by rintro rfl; exact hyj hyk
  obtain ⟨y', h1, h2, -⟩ := S.inter i j hij
  obtain ⟨y'', h3, h4, -⟩ := S.inter k j hkj
  have h5 : y' ∉ range (S.P k) := by
    intro h
    rcases S.common hik hyi hyk h1 h with e | e
    · exact hyj (e ▸ h2)
    · exact hyj (S.mem_of_neg_mem (e ▸ h2))
  have h6 : y'' ∉ range (S.P i) := by
    intro h
    rcases S.common hik hyi hyk h h3 with e | e
    · exact hyj (e ▸ h4)
    · exact hyj (S.mem_of_neg_mem (e ▸ h4))
  have r1 := share i j k hij hkj y hyi hyk hyj
  have r1' := share k j i hkj hij y hyk hyi hyj
  have r2 := share i k j hik hkj.symm y' h1 h2 h5
  have r2' := share j k i hkj.symm hik y' h2 h1 h5
  have r3 := share k i j hik.symm hij.symm y'' h3 h4 h6
  have r3' := share j i k hij.symm hik.symm y'' h4 h3 h6
  have a1 := asymm i j hij
  have a2 := asymm i k hik
  have a3 := asymm k j hkj
  have b1 := up i j hij
  have b2 := up i k hik
  have b3 := up k j hkj
  rcases b1 with h | h
  · rcases b2 with h' | h'
    · exact a3 (r1 h) (r2 h')
    · exact a1 h (r3 h')
  · rcases b3 with h' | h'
    · exact a1 (r1' h') h
    · exact a2 (r2' h') (r3' h)

/-- The isometry is the antipodal map. -/
theorem eq_neg (hn : 0 < n) (x : E3) : T x = -x := by
  by_contra hne
  obtain ⟨u, hu, hu', hu2⟩ := hT.exists_axis hn ⟨x, hne⟩
  -- `W w i j`: curve `i` meets the side of curve `j` that contains `w`.
  let W : E3 → Fin n → Fin n → Prop := fun w i j => ∃ t, S.radial p i t ∈ OffCone (S.radial p j) ∧
    JoinedIn (OffCone (S.radial p j)) w (S.radial p i t)
  have hd : ‖-u‖ = 1 := by rw [norm_neg, hu]
  have hd' : T (-u) = -u := by rw [map_neg, hu']
  have hd2 : ∀ x, inner ℝ (-u) x = 0 → T x = -x := fun x hx =>
    hu2 x (by rwa [inner_neg_left, neg_eq_zero] at hx)
  have up : ∀ i j, i ≠ j → W u i j ∨ W u j i := fun i j h => hT.first_hit hu hu' hu2 h
  have dn : ∀ i j, i ≠ j → W (-u) i j ∨ W (-u) j i := fun i j h => hT.first_hit hd hd' hd2 h
  have ex : ∀ i j, i ≠ j → W u i j → ¬ W (-u) i j := by
    rintro i j hij ⟨t, h1, h2⟩ ⟨t', h1', h2'⟩
    exact hT.separated hu hu' hu2 j (h2.trans (hT.joined_curve hd' hij h1' h1 h2').symm)
  have asymm : ∀ i j, i ≠ j → W u i j → ¬ W u j i := fun i j h h1 h2 =>
    (dn i j h).elim (ex i j h h1) (ex j i h.symm h2)
  have share : ∀ i j k, i ≠ j → k ≠ j → ∀ y, y ∈ range (S.P i) → y ∈ range (S.P k) →
      y ∉ range (S.P j) → W u i j → W u k j := by
    rintro i j k hij hkj _ ⟨a, rfl⟩ ⟨b, hb⟩ hy ⟨t, h1, h2⟩
    have hoff : S.radial p i a ∈ OffCone (S.radial p j) :=
      radial_off hT.tangentGraph hij fun m hm => by
        rw [← Int.cast_injective hm]; exact hy
    have h3 := hT.joined_curve hu' hij h1 hoff h2
    refine ⟨b, ?_, ?_⟩ <;> rw [radial_int, hb, ← radial_int (S := S) (p := p) i a]
    · exact hoff
    · exact h3
  exact S.no_ranking hn (W u) up asymm share

theorem map_neg_vertex (hn : 0 < n) (v : V) : p (S.neg v) = -p v := by
  rw [← hT.map_vertex, hT.eq_neg hn]

end CurveSystem.Realizes

end PseudolineNOver3LowerBou
