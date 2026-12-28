/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Tangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A symmetric edge-tangent polyhedron

Suppose that an involution of the vertices of an edge-tangent polyhedron is induced by a projective
transformation that preserves the unit sphere and sends no point of the polyhedron to infinity. Then
another edge-tangent polyhedron with the same graph has this involution induced by a linear isometry
of three-space. The proof obtains it from the first one by a projective transformation of the same
kind.
-/

public section

namespace PseudolineNOver3LowerBou

/-- The quadratic form `‖x‖² - t²` in bilinear form. -/
@[expose] noncomputable def lor (z w : E3 × ℝ) : ℝ := inner ℝ z.1 w.1 - z.2 * w.2

theorem lor_comm (z w : E3 × ℝ) : lor z w = lor w z := by
  simp only [lor, real_inner_comm, mul_comm]

theorem lor_add_left (z z' w : E3 × ℝ) : lor (z + z') w = lor z w + lor z' w := by
  simp only [lor, Prod.fst_add, Prod.snd_add, inner_add_left]; ring

theorem lor_smul_left (a : ℝ) (z w : E3 × ℝ) : lor (a • z) w = a * lor z w := by
  simp only [lor, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]; ring

theorem lor_add_right (z w w' : E3 × ℝ) : lor z (w + w') = lor z w + lor z w' := by
  rw [lor_comm, lor_add_left, lor_comm w, lor_comm w']

theorem lor_smul_right (a : ℝ) (z w : E3 × ℝ) : lor z (a • w) = a * lor z w := by
  rw [lor_comm, lor_smul_left, lor_comm w]

theorem lor_neg_left (z w : E3 × ℝ) : lor (-z) w = -lor z w := by
  rw [← neg_one_smul ℝ, lor_smul_left]; ring

theorem lor_neg_right (z w : E3 × ℝ) : lor z (-w) = -lor z w := by
  rw [lor_comm, lor_neg_left, lor_comm]

theorem lor_self (z : E3 × ℝ) : lor z z = ‖z.1‖ ^ 2 - z.2 ^ 2 := by
  simp only [lor, real_inner_self_eq_norm_sq]; ring

/-- The centre of the unit ball in homogeneous coordinates. -/
@[expose] def orig : E3 × ℝ := (0, 1)

theorem lor_orig (z : E3 × ℝ) : lor z orig = -z.2 := by simp [lor, orig]

theorem eq_zero_of_lor {z : E3 × ℝ} (h : ∀ w, lor z w = 0) : z = 0 := by
  have h1 := h (z.1, -z.2)
  simp only [lor, real_inner_self_eq_norm_sq] at h1
  have h2 : ‖z.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg z.2]
  have h3 : z.2 ^ 2 = 0 := by nlinarith
  ext1
  · simpa using h2
  · simpa using h3

/-- A linear map preserving the quadratic form preserves the bilinear form. -/
theorem lor_map {Λ : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ)}
    (h : ∀ z, ‖(Λ z).1‖ ^ 2 - (Λ z).2 ^ 2 = ‖z.1‖ ^ 2 - z.2 ^ 2) (z w : E3 × ℝ) :
    lor (Λ z) (Λ w) = lor z w := by
  have h' : ∀ z, lor (Λ z) (Λ z) = lor z z := fun z => by rw [lor_self, lor_self, h]
  have h1 := h' (z + w)
  rw [map_add, lor_add_left, lor_add_left, lor_add_right, lor_add_right, lor_add_right,
    lor_add_right, h', h', lor_comm (Λ w) (Λ z), lor_comm w z] at h1
  linarith

/-- An involution preserving the form and exchanging a given timelike direction with the centre. -/
theorem exists_boost {e : E3 × ℝ} (he : lor e e < 0) (h2 : 0 < e.2) :
    ∃ M : (E3 × ℝ) ≃ₗ[ℝ] (E3 × ℝ), (∀ z, M (M z) = z) ∧ (∀ z w, lor (M z) (M w) = lor z w) ∧
      ∃ k : ℝ, 0 < k ∧ M e = k • orig := by
  set k := √(-lor e e) with hk
  have hk0 : 0 < k := Real.sqrt_pos.2 (by linarith)
  have hk2 : k ^ 2 = -lor e e := Real.sq_sqrt (by linarith)
  set f := k⁻¹ • e with hf
  have hff : lor f f = -1 := by
    rw [hf, lor_smul_left, lor_smul_right]
    have : lor e e = -k ^ 2 := by linarith
    rw [this]; field_simp
  have hf2 : 0 < f.2 := by
    rw [hf, Prod.smul_snd, smul_eq_mul]; positivity
  set u := f + orig with hu
  have hfu : lor f u = -1 - f.2 := by rw [hu, lor_add_right, hff, lor_orig]; ring
  have huu : lor u u = -2 - 2 * f.2 := by
    rw [hu, lor_add_left, ← hu, hfu, hu, lor_add_right, lor_comm orig f, lor_orig, lor_orig]
    simp only [orig]; ring
  have hd : lor u u ≠ 0 := by rw [huu]; linarith
  let N : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ) :=
    { toFun := fun z => -z + (2 * lor z u / lor u u) • u
      map_add' := fun z w => by
        rw [lor_add_left]; module
      map_smul' := fun a z => by
        rw [lor_smul_left, RingHom.id_apply]; module }
  have hN : ∀ z, N z = -z + (2 * lor z u / lor u u) • u := fun z => rfl
  have hNu : ∀ z, lor (N z) u = lor z u := fun z => by
    rw [hN, lor_add_left, lor_neg_left, lor_smul_left]; field_simp; ring
  have hinv : ∀ z, N (N z) = z := fun z => by
    rw [hN (N z), hNu, hN]; module
  refine ⟨LinearEquiv.ofInvolutive N hinv, hinv, fun z w => ?_, k, hk0, ?_⟩
  · change lor (N z) (N w) = _
    rw [hN w, lor_add_right, lor_neg_right, lor_smul_right, hNu, hN z, lor_add_left, lor_neg_left,
      lor_smul_left, lor_comm u w]
    field_simp
    ring
  · change N e = _
    have h1 : e = k • f := by rw [hf, smul_smul, mul_inv_cancel₀ hk0.ne', one_smul]
    have h3 : N f = orig := by
      rw [hN, hfu, huu]
      have : 2 * (-1 - f.2) / (-2 - 2 * f.2) = 1 := by
        rw [div_eq_one_iff_eq (by linarith)]; ring
      rw [this, one_smul, hu]; abel
    rw [h1, map_smul, h3]

section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → E3}

omit [Fintype V] in
/-- A linear map is determined by the vertices in homogeneous coordinates. -/
theorem ConvexGraph.eq_zero_of_vertices (h : ConvexGraph G p) (F : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ))
    (hF : ∀ v, F (p v, 1) = 0) (z : E3 × ℝ) : F z = 0 := by
  refine eq_zero_of_lor fun w => ?_
  let f : (E3 × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => lor (F z) w
      map_add' := fun a b => by rw [map_add, lor_add_left]
      map_smul' := fun a b => by rw [map_smul, lor_smul_left, RingHom.id_apply, smul_eq_mul] }
  obtain ⟨a, c, hac⟩ := exists_affine f
  have h1 : ∀ v, inner ℝ a (p v) = c := fun v => by
    have h2 := hac (p v, 1)
    have h3 : f (p v, 1) = 0 := by
      change lor (F (p v, 1)) w = 0
      rw [hF, ← zero_smul ℝ (0 : E3 × ℝ), lor_smul_left, zero_mul]
    rw [h3] at h2
    simp only [mul_one] at h2
    linarith
  have ha := h.solid a c h1
  obtain ⟨v⟩ := h.nonempty
  have hc : c = 0 := by rw [← h1 v, ha, inner_zero_left]
  have := hac z
  rw [ha, hc, inner_zero_left, zero_mul, sub_zero] at this
  exact this

omit [Fintype V] in
/-- Tangency in homogeneous coordinates is preserved. -/
theorem TangentAt.transport {x y t x' y' : E3} (h : TangentAt x y t)
    {M : (E3 × ℝ) ≃ₗ[ℝ] (E3 × ℝ)} (hM : ∀ z w, lor (M z) (M w) = lor z w) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hx : M (x, 1) = a • (x', 1)) (hy : M (y, 1) = b • (y', 1)) :
    ∃ t', TangentAt x' y' t' := by
  obtain ⟨h1, h2, h3, c, d, hc, hd, hcd, ht⟩ := h
  have e0 : ((t, 1) : E3 × ℝ) = c • (x, 1) + d • (y, 1) := by
    ext1
    · simpa using ht
    · simpa using hcd.symm
  set m := c * a + d * b with hm
  have hm0 : 0 < m := by positivity
  set t' := (c * a / m) • x' + (d * b / m) • y' with ht'
  have e1 : M (t, 1) = m • (t', 1) := by
    rw [e0, map_add, map_smul, map_smul, hx, hy]
    ext1
    · simp only [Prod.fst_add, Prod.smul_fst, ht']
      match_scalars <;> field_simp
    · simp [hm]
  have e2 := hM (t, 1) (t, 1)
  have e3 := hM (t, 1) (x, 1)
  have e4 := hM (t, 1) (y, 1)
  rw [e1] at e2 e3 e4
  rw [hx] at e3
  rw [hy] at e4
  rw [lor_smul_left, lor_smul_right] at e2 e3 e4
  simp only [lor, h2, h3, inner_unit_self h1, mul_one, sub_self] at e2 e3 e4
  have e5 : inner ℝ t' t' = 1 := by
    have : inner ℝ t' t' - 1 = 0 := by simpa [hm0.ne'] using e2
    linarith
  refine ⟨t', ?_, ?_, ?_, c * a / m, d * b / m, by positivity, by positivity, ?_, rfl⟩
  · rw [real_inner_self_eq_norm_sq] at e5
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e5
  · have : inner ℝ t' x' - 1 = 0 := by simpa [hm0.ne', ha.ne'] using e3
    linarith
  · have : inner ℝ t' y' - 1 = 0 := by simpa [hm0.ne', hb.ne'] using e4
    linarith
  · rw [← add_div, div_self hm0.ne']

/-- A linear automorphism `Λ` that preserves the form `lor` and induces an involution of the
vertices, with positive factors `c v`, is an involution. -/
theorem TangentGraph.involutive (h : TangentGraph G p) {σ : V → V} (hσ : ∀ v, σ (σ v) = v)
    {Λ : (E3 × ℝ) ≃ₗ[ℝ] (E3 × ℝ)} (hB : ∀ z w, lor (Λ z) (Λ w) = lor z w) {c : V → ℝ}
    (hc0 : ∀ v, 0 < c v) (hcΛ : ∀ v, Λ (p v, 1) = c v • (p (σ v), 1)) (z : E3 × ℝ) :
    Λ (Λ z) = z := by
  have hn : ∀ v, 0 < lor (p v, 1) (p v, 1) := fun v => by
    rw [lor_self]
    have := one_lt_pow₀ (h.one_lt_norm v) two_ne_zero
    simp only; linarith
  have hΛΛ : ∀ v, Λ (Λ (p v, 1)) = (c v * c (σ v)) • (p v, 1) := fun v => by
    rw [hcΛ, map_smul, hcΛ, hσ, smul_smul]
  have hκ : ∀ v, c v * c (σ v) = 1 := fun v => by
    have h1 : lor (Λ (Λ (p v, 1))) (Λ (Λ (p v, 1))) = lor (p v, 1) (p v, 1) := by rw [hB, hB]
    rw [hΛΛ, lor_smul_left, lor_smul_right, ← mul_assoc] at h1
    have h2 : (c v * c (σ v)) ^ 2 = 1 := by
      have h3 := hn v
      have : ((c v * c (σ v)) ^ 2 - 1) * lor (p v, 1) (p v, 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 this with h4 | h4
      · linarith
      · exact absurd h4 h3.ne'
    exact (pow_eq_one_iff_of_nonneg (mul_pos (hc0 _) (hc0 _)).le two_ne_zero).1 h2
  have := h.eq_zero_of_vertices
    ((Λ : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ)) ∘ₗ (Λ : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ)) - LinearMap.id)
    (fun v => by simp [hΛΛ, hκ]) z
  simpa [sub_eq_zero] using this

/-- Such a transformation fixes a point inside the sphere. -/
theorem TangentGraph.exists_fixed (h : TangentGraph G p) {σ : V → V} (hσ : ∀ v, σ (σ v) = v)
    {Λ : (E3 × ℝ) ≃ₗ[ℝ] (E3 × ℝ)} (hB : ∀ z w, lor (Λ z) (Λ w) = lor z w) {c : V → ℝ}
    (hc0 : ∀ v, 0 < c v) (hcΛ : ∀ v, Λ (p v, 1) = c v • (p (σ v), 1)) :
    ∃ e, lor e e < 0 ∧ 0 < e.2 ∧ Λ e = e ∧ ∀ v, lor (p v, 1) e < 0 := by
  have hinv := h.involutive hσ hB hc0 hcΛ
  -- the image of the centre
  set y := Λ orig with hy
  have hyy : lor y y = -1 := by rw [hy, hB, lor_self]; simp [orig]
  have hneg : ∀ v, inner ℝ (p v) y.1 < y.2 := fun v => by
    have h1 := hB (p (σ v), 1) orig
    rw [hcΛ, hσ, lor_smul_left, ← hy, lor_orig] at h1
    have h2 : lor (p v, 1) y < 0 := by
      by_contra! h3
      have := mul_nonneg (hc0 (σ v)).le h3
      rw [h1] at this
      norm_num at this
    simp only [lor, one_mul] at h2
    linarith
  have hy2 : 0 < y.2 := by
    by_contra! h0
    obtain ⟨v⟩ := h.nonempty
    obtain ⟨w, hw⟩ := h.exists_adj v
    obtain ⟨t, h1, -, -, a, b, ha, hb, hab, ht⟩ := h.tangent v w hw
    have h2 : inner ℝ t y.1 < y.2 := by
      rw [ht, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have e1 := mul_lt_mul_of_pos_left (hneg v) ha
      have e2 := mul_lt_mul_of_pos_left (hneg w) hb
      have e3 : a * y.2 + b * y.2 = y.2 := by rw [← add_mul, hab, one_mul]
      linarith
    have h3 : -‖y.1‖ ≤ inner ℝ t y.1 := by
      have := inner_le_norm_of_unit (x := t) (y := -y.1) h1
      rw [inner_neg_right, norm_neg] at this
      linarith
    rw [lor_self] at hyy
    nlinarith [norm_nonneg y.1]
  set e := orig + y with he
  have hoy : lor orig y = -y.2 := by rw [lor_comm, lor_orig]
  have hoo : lor orig orig = -1 := by rw [lor_orig]; simp [orig]
  have hee : lor e e < 0 := by
    rw [he, lor_add_left, lor_add_right, lor_add_right, hoo, hoy, lor_orig, hyy]
    linarith
  have he2 : 0 < e.2 := by
    rw [he, Prod.snd_add]; simp only [orig]; linarith
  refine ⟨e, hee, he2, ?_, fun v => ?_⟩
  · rw [he, map_add, ← hy, hy, hinv, add_comm]
  · have h2 := hneg v
    rw [he, lor_add_right, lor_orig]
    simp only [lor, one_mul]
    linarith

omit [Fintype V] in
/-- Moving to the centre a point inside the sphere, given by a vector `e` with `lor (p v, 1) e < 0`
at every vertex, preserves edge-tangent polyhedra. -/
theorem TangentGraph.exists_boosted (h : TangentGraph G p) {e : E3 × ℝ} (hee : lor e e < 0)
    (he2 : 0 < e.2) (hXe : ∀ v, lor (p v, 1) e < 0) :
    ∃ (M : (E3 × ℝ) ≃ₗ[ℝ] (E3 × ℝ)) (k : ℝ) (s : V → ℝ) (p' : V → E3), (∀ z, M (M z) = z) ∧
      (∀ z w, lor (M z) (M w) = lor z w) ∧ 0 < k ∧ M e = k • orig ∧ (∀ v, 0 < s v) ∧
      (∀ v, M (p v, 1) = s v • (p' v, 1)) ∧ TangentGraph G p' := by
  obtain ⟨M, hMM, hMB, k, hk, hMe⟩ := exists_boost hee he2
  have hMo : M orig = k⁻¹ • e := by
    have := hMM e
    rw [hMe, map_smul] at this
    rw [← this, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  set s : V → ℝ := fun v => (M (p v, 1)).2 with hs
  have hs0 : ∀ v, 0 < s v := fun v => by
    have h1 := hMB (p v, 1) (M orig)
    rw [hMM, lor_orig, hMo, lor_smul_right] at h1
    have h3 := mul_neg_of_pos_of_neg (inv_pos.2 hk) (hXe v)
    change 0 < (M (p v, 1)).2
    linarith
  set p' : V → E3 := fun v => (s v)⁻¹ • (M (p v, 1)).1 with hp'
  have hMp : ∀ v, M (p v, 1) = s v • (p' v, 1) := fun v => by
    ext1
    · simp only [hp', Prod.smul_fst, smul_smul, mul_inv_cancel₀ (hs0 v).ne', one_smul]
    · simp [hs]
  refine ⟨M, k, s, p', hMM, hMB, hk, hMe, hs0, hMp, h.toConvexGraph.transport M hs0 hMp,
    fun v w hvw => ?_⟩
  obtain ⟨t, ht⟩ := h.tangent v w hvw
  exact ht.transport hMB (hs0 v) (hs0 w) (hMp v) (hMp w)

/-- A linear involution preserving the form and the centre restricts to a linear isometry. -/
theorem exists_isometry {N : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ)} (hNN : ∀ z, N (N z) = z)
    (hNB : ∀ z w, lor (N z) (N w) = lor z w) (hNo : N orig = orig) :
    ∃ T : E3 →ₗ[ℝ] E3, (∀ x, ‖T x‖ = ‖x‖) ∧ (∀ x, T (T x) = x) ∧ (∀ x, N (x, 1) = (T x, 1)) := by
  have hN2 : ∀ z, (N z).2 = z.2 := fun z => by
    have := hNB z orig
    rw [hNo, lor_orig, lor_orig] at this
    linarith
  let T : E3 →ₗ[ℝ] E3 := LinearMap.fst ℝ E3 ℝ ∘ₗ N ∘ₗ LinearMap.inl ℝ E3 ℝ
  have hT : ∀ x, N (x, 0) = (T x, 0) := fun x => by
    ext1
    · rfl
    · exact hN2 _
  refine ⟨T, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have := hNB (x, 0) (x, 0)
    rw [hT, lor_self, lor_self] at this
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  · have := hNN (x, 0)
    rw [hT, hT] at this
    exact congrArg Prod.fst this
  · have h3 : N (x, 1) = N (x, 0) + N orig := by
      rw [← map_add]; simp [orig]
    rw [h3, hT, hNo]; simp [orig]

theorem exists_conj (M Λ : (E3 × ℝ) ≃ₗ[ℝ] (E3 × ℝ)) :
    ∃ N : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ), ∀ z, N z = M (Λ (M z)) :=
  ⟨(M : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ)) ∘ₗ (Λ : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ)) ∘ₗ
    (M : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ)), fun _ => rfl⟩

/-- **Symmetric realisation.** If an involution `σ` of the vertices is induced by a projective
transformation preserving the unit sphere, then another edge-tangent polyhedron with the same
graph has `σ` induced by a linear isometry. -/
theorem TangentGraph.exists_symmetric (h : TangentGraph G p) {σ : V → V} (hσ : ∀ v, σ (σ v) = v)
    (hΛ : SphereProjectivelyEquivalent p (p ∘ σ)) :
    ∃ p' : V → E3, TangentGraph G p' ∧ ∃ T : E3 →ₗ[ℝ] E3, (∀ x, ‖T x‖ = ‖x‖) ∧
      (∀ x, T (T x) = x) ∧ ∀ v, T (p' v) = p' (σ v) := by
  obtain ⟨Λ, hQ, c, hc⟩ := hΛ
  have hc0 : ∀ v, 0 < c v := fun v => (hc v).1
  have hcΛ : ∀ v, Λ (p v, 1) = c v • (p (σ v), 1) := fun v => (hc v).2
  have hB : ∀ z w, lor (Λ z) (Λ w) = lor z w := lor_map (Λ := (Λ : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ))) hQ
  have hinv := h.involutive hσ hB hc0 hcΛ
  obtain ⟨e, hee, he2, hΛe, hXe⟩ := h.exists_fixed hσ hB hc0 hcΛ
  obtain ⟨M, k, s, p', hMM, hMB, hk, hMe, hs0, hMp, hp'⟩ := h.exists_boosted hee he2 hXe
  have hMo : M orig = k⁻¹ • e := by
    have := hMM e
    rw [hMe, map_smul] at this
    rw [← this, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  have hMp' : ∀ v, M (p' v, 1) = (s v)⁻¹ • (p v, 1) := fun v => by
    have := hMM (p v, 1)
    rw [hMp, map_smul] at this
    rw [← this, smul_smul, inv_mul_cancel₀ (hs0 v).ne', one_smul]
  -- the isometry
  obtain ⟨N, hN⟩ := exists_conj M Λ
  have hNo : N orig = orig := by
    rw [hN, hMo, map_smul, hΛe, map_smul, hMe, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  obtain ⟨T, hT1, hT2, hT⟩ := exists_isometry (N := N)
    (fun z => by rw [hN, hN, hMM, hinv, hMM]) (fun z w => by rw [hN, hN, hMB, hB, hMB]) hNo
  refine ⟨p', hp', T, hT1, hT2, fun v => ?_⟩
  have h1 := hT (p' v)
  have h2 : M (Λ (M (p' v, 1))) = ((s v)⁻¹ * c v * s (σ v)) • (p' (σ v), 1) := by
    rw [hMp', map_smul, hcΛ, map_smul, map_smul, hMp, smul_smul, smul_smul, mul_assoc]
  replace h1 : ((s v)⁻¹ * c v * s (σ v)) • ((p' (σ v), 1) : E3 × ℝ) = (T (p' v), 1) := by
    rw [← h2, ← h1, hN]
  have h3 : (s v)⁻¹ * c v * s (σ v) = 1 := by simpa using congrArg Prod.snd h1
  rw [h3, one_smul] at h1
  exact (congrArg Prod.fst h1).symm

end

end PseudolineNOver3LowerBou
