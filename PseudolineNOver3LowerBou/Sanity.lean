/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Main
public import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Witnesses and tests

Every hypothesis of a compared theorem, except the cited `EdgeTangentPolyhedronTheorem`, is
satisfied by an explicit example. Every definition of the statements, except that theorem, has a
test that holds and a test that fails. For that theorem, the tests say what it implies and what it
excludes for the complete graph on four vertices. The two running examples are the three coordinate
lines of the projective plane and the regular tetrahedron whose edges touch the unit sphere.
-/

public section

namespace PseudolineNOver3LowerBou

open Real Topology

/-! ## Coordinates -/

/-- The `k`-th coordinate vector, as a point of the unit sphere. -/
@[expose] noncomputable def basisPt (k : Fin 3) : S2 :=
  ⟨EuclideanSpace.single k 1, by simp⟩

/-- The corners `(1,1,1)`, `(1,-1,-1)`, `(-1,1,-1)`, `(-1,-1,1)` of a regular tetrahedron. -/
@[expose] noncomputable def tetra : Fin 4 → E3 :=
  ![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]]

private theorem inner_coord (x y : E3) :
    (inner ℝ x y : ℝ) = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

private theorem norm_sq_coord (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coord]; ring

private theorem ext_coord {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i; fin_cases i <;> assumption

private theorem sphere_coord (x : S2) :
    (x : E3) 0 ^ 2 + (x : E3) 1 ^ 2 + (x : E3) 2 ^ 2 = 1 := by
  rw [← norm_sq_coord, norm_S2]; norm_num

private theorem basisPt_apply (k i : Fin 3) : (basisPt k : E3) i = if i = k then 1 else 0 := by
  simp [basisPt]

private theorem basisPt_self (k : Fin 3) : (basisPt k : E3) k = 1 := by simp [basisPt_apply]

private theorem basisPt_ne {k i : Fin 3} (h : i ≠ k) : (basisPt k : E3) i = 0 := by
  simp [basisPt_apply, h]

theorem finrank_E3 : Module.finrank ℝ E3 = 3 := by simp

theorem finrank_E3_ne_two : Module.finrank ℝ E3 ≠ 2 := by simp

theorem basisPt_mem_S2 : ∃ x : S2, (x : E3) = EuclideanSpace.single 0 1 := ⟨basisPt 0, rfl⟩

theorem zero_not_S2 : ¬ ∃ x : S2, (x : E3) = 0 := by
  rintro ⟨x, hx⟩
  have := norm_S2 x
  rw [hx, norm_zero] at this
  exact zero_ne_one this

/-! ## The projective plane -/

theorem sameOrAntipodal_neg : SameOrAntipodal (basisPt 0) (-basisPt 0) :=
  Or.inr (neg_neg _).symm

private theorem basisPt_not_sameOrAntipodal {i j : Fin 3} (h : i ≠ j) :
    ¬ SameOrAntipodal (basisPt i) (basisPt j) := by
  rintro (h' | h')
  · have := congrArg (fun x : S2 => (x : E3) i) h'
    simp [basisPt_apply, h] at this
  · have := congrArg (fun x : S2 => (x : E3) i) h'
    simp [basisPt_apply, h] at this

theorem not_sameOrAntipodal_basisPt : ¬ SameOrAntipodal (basisPt 0) (basisPt 1) :=
  basisPt_not_sameOrAntipodal (by decide)

theorem toRP2_antipodal : toRP2 (-basisPt 0) = toRP2 (basisPt 0) := toRP2_neg _

theorem toRP2_basisPt_injective : Function.Injective fun k => toRP2 (basisPt k) := by
  intro i j h
  by_contra hne
  exact basisPt_not_sameOrAntipodal hne (toRP2_eq_iff.1 h)

theorem toRP2_basisPt_ne : toRP2 (basisPt 0) ≠ toRP2 (basisPt 1) :=
  toRP2_basisPt_injective.ne (by decide)

theorem exists_two_points_RP2 : ∃ p q : RP2, p ≠ q := ⟨_, _, toRP2_basisPt_ne⟩

theorem RP2_not_subsingleton : ¬ Subsingleton RP2 := fun h => toRP2_basisPt_ne (h.elim _ _)

/-! ## Lines with a given normal -/

private theorem finrank_perp {m : E3} (hm : m ≠ 0) :
    Module.finrank ℝ ((ℝ ∙ m)ᗮ : Submodule ℝ E3) = 2 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ m)
  rw [finrank_span_singleton hm, finrank_E3] at h1
  omega

private theorem mem_perp {m x : E3} : x ∈ (ℝ ∙ m)ᗮ ↔ (inner ℝ m x : ℝ) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

private theorem single_ne (k : Fin 3) : (basisPt k : E3) ≠ 0 := fun h => by
  have := basisPt_self k
  rw [h] at this
  simp at this

private theorem inner_basisPt (k : Fin 3) (x : E3) : (inner ℝ (basisPt k : E3) x : ℝ) = x k := by
  fin_cases k <;> simp [inner_coord, basisPt_apply]

private theorem projLine_coord (k : Fin 3) :
    projLine (ℝ ∙ (basisPt k : E3))ᗮ = toRP2 '' {x : S2 | (x : E3) k = 0} := by
  unfold projLine
  congr 1
  ext x
  change (x : E3) ∈ (ℝ ∙ (basisPt k : E3))ᗮ ↔ (x : E3) k = 0
  rw [mem_perp, inner_basisPt]

theorem basisPt_mem_projLine : toRP2 (basisPt 1) ∈ projLine (ℝ ∙ (basisPt 0 : E3))ᗮ := by
  rw [toRP2_mem_projLine, mem_perp, inner_basisPt]
  exact basisPt_ne (by decide)

theorem basisPt_notMem_projLine : ¬ toRP2 (basisPt 0) ∈ projLine (ℝ ∙ (basisPt 0 : E3))ᗮ := by
  rw [toRP2_mem_projLine, mem_perp, inner_basisPt, basisPt_self]
  exact one_ne_zero

/-! ## Simple closed curves and pseudolines -/

theorem coordinate_line_isSimpleClosedCurve :
    IsSimpleClosedCurve (toRP2 '' {x : S2 | (x : E3) 0 = 0}) := by
  rw [← projLine_coord]
  exact isSimpleClosedCurve_projLine (finrank_perp (single_ne 0))

theorem point_not_isSimpleClosedCurve (p : RP2) : ¬ IsSimpleClosedCurve {p} := by
  rintro ⟨γ, -, hinj, hr⟩
  have h : ∀ z, γ z = p := fun z => by
    have : γ z ∈ Set.range γ := ⟨z, rfl⟩
    rwa [hr] at this
  have h1 : (1 : Circle) = Circle.exp π := hinj ((h _).trans (h _).symm)
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
  simp only [Circle.coe_one, Circle.coe_exp, Complex.exp_pi_mul_I] at h2
  norm_num at h2

theorem coordinate_line_isPseudoline : IsPseudoline (toRP2 '' {x : S2 | (x : E3) 0 = 0}) := by
  rw [← projLine_coord]
  exact isPseudoline_projLine (finrank_perp (single_ne 0))

private theorem circle_coord (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  linarith

/-- A small round circle is a simple closed curve; the next test says that it is not a
pseudoline. -/
theorem small_circle_isSimpleClosedCurve :
    IsSimpleClosedCurve (toRP2 '' {x : S2 | (x : E3) 0 = 3 / 5}) := by
  have hn : ∀ z : Circle, ‖(!₂[3 / 5, 4 / 5 * (z : ℂ).re, 4 / 5 * (z : ℂ).im] : E3)‖ = 1 := by
    intro z
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_coord]
    have := circle_coord z
    simp
    linarith
  let g : Circle → S2 := fun z =>
    ⟨!₂[3 / 5, 4 / 5 * (z : ℂ).re, 4 / 5 * (z : ℂ).im], by simpa using hn z⟩
  have g0 : ∀ z, (g z : E3) 0 = 3 / 5 := fun z => by simp [g]
  have g1 : ∀ z, (g z : E3) 1 = 4 / 5 * (z : ℂ).re := fun z => by simp [g]
  have g2 : ∀ z, (g z : E3) 2 = 4 / 5 * (z : ℂ).im := fun z => by simp [g]
  have hg : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h1 : Continuous fun z : Circle => (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have h2 : Continuous fun z : Circle => (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    fin_cases i
    · exact continuous_const
    · exact continuous_const.mul h1
    · exact continuous_const.mul h2
  refine ⟨toRP2 ∘ g, continuous_toRP2.comp hg, ?_, ?_⟩
  · intro z w h
    rcases toRP2_eq_iff.1 h with h | h
    · have e1 := g1 z
      have e2 := g2 z
      rw [h, g1] at e1
      rw [h, g2] at e2
      exact Circle.ext (Complex.ext (by linarith) (by linarith))
    · have e0 := g0 z
      rw [h] at e0
      have := g0 w
      simp only [Metric.sphere, coe_neg_sphere, PiLp.neg_apply] at e0
      linarith
  · ext q
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨g z, g0 z, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : (x : E3) 0 = 3 / 5 := hx
      have hs := sphere_coord x
      rw [hx'] at hs
      have hz : ‖(⟨5 / 4 * (x : E3) 1, 5 / 4 * (x : E3) 2⟩ : ℂ)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
        linarith
      let z : Circle := ⟨⟨5 / 4 * (x : E3) 1, 5 / 4 * (x : E3) 2⟩, mem_sphere_zero_iff_norm.2 hz⟩
      refine ⟨z, congrArg toRP2 (Subtype.ext (ext_coord ?_ ?_ ?_))⟩
      · rw [g0, hx']
      · rw [g1]; simp only [z]; ring
      · rw [g2]; simp only [z]; ring

/-- The complement of this small round circle is not connected, so the circle is not a
pseudoline. -/
theorem small_circle_not_isPseudoline :
    ¬ IsPseudoline (toRP2 '' {x : S2 | (x : E3) 0 = 3 / 5}) := by
  rintro ⟨-, hconn⟩
  have hφ : ∀ x y : S2, SameOrAntipodal x y → |(x : E3) 0| = |(y : E3) 0| := by
    rintro x y (rfl | rfl)
    · rfl
    · simp
  let φ : RP2 → ℝ := Quot.lift (fun x : S2 => |(x : E3) 0|) hφ
  have hc : Continuous φ := continuous_quot_lift _ (by fun_prop)
  have hmem : ∀ x : S2, |(x : E3) 0| ≠ 3 / 5 →
      toRP2 x ∈ (toRP2 '' {x : S2 | (x : E3) 0 = 3 / 5})ᶜ := by
    rintro x hx ⟨y, hy, hxy⟩
    apply hx
    have h1 : φ (toRP2 y) = φ (toRP2 x) := congrArg φ hxy
    have h2 : |(y : E3) 0| = |(x : E3) 0| := h1
    have hy' : (y : E3) 0 = 3 / 5 := hy
    rw [← h2, hy']
    norm_num
  have h0 : φ (toRP2 (basisPt 1)) = 0 := by
    change |(basisPt 1 : E3) 0| = 0
    simp [basisPt_apply]
  have h1 : φ (toRP2 (basisPt 0)) = 1 := by
    change |(basisPt 0 : E3) 0| = 1
    simp [basisPt_apply]
  have m0 := hmem (basisPt 1) (by simp [basisPt_apply]; norm_num)
  have m1 := hmem (basisPt 0) (by simp [basisPt_apply]; norm_num)
  have hI := (hconn.isPreconnected.image φ hc.continuousOn).Icc_subset
    ⟨_, m0, h0⟩ ⟨_, m1, h1⟩
  obtain ⟨q, hq, hq'⟩ := hI (show (3 / 5 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
  obtain ⟨x, rfl⟩ := toRP2_surjective q
  have hx : |(x : E3) 0| = 3 / 5 := hq'
  rcases (abs_eq (by norm_num)).1 hx with h | h
  · exact hq ⟨x, h, rfl⟩
  · exact hq ⟨-x, by simp [h], toRP2_neg x⟩

/-! ## Crossings -/

private theorem mem_coord_line {x : S2} {k : Fin 3} :
    toRP2 x ∈ toRP2 '' {x : S2 | (x : E3) k = 0} ↔ (x : E3) k = 0 := by
  rw [← projLine_coord, toRP2_mem_projLine, mem_perp, inner_basisPt]

theorem coordinate_lines_cross :
    CrossAt (toRP2 '' {x : S2 | (x : E3) 0 = 0}) (toRP2 '' {x : S2 | (x : E3) 1 = 0})
      (toRP2 (basisPt 2)) := by
  rw [← projLine_coord, ← projLine_coord]
  refine crossAt_projLine (finrank_perp (single_ne 0)) (finrank_perp (single_ne 1)) ?_ ?_ ?_
  · rw [mem_perp, inner_basisPt]; exact basisPt_ne (by decide)
  · rw [mem_perp, inner_basisPt]; exact basisPt_ne (by decide)
  · intro x h0 h1
    rw [mem_perp, inner_basisPt] at h0 h1
    exact ⟨x 2, ext_coord (by simp [h0, basisPt_apply]) (by simp [h1, basisPt_apply])
      (by simp [basisPt_apply])⟩

/-- No set crosses itself. -/
theorem not_crossAt_self (L : Set RP2) (p : RP2) : ¬ CrossAt L L p := by
  rintro ⟨e, hp, h0, h⟩
  have hc : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ) := by fun_prop
  have hT : (0, 0) ∈ e.target := by rw [← h0]; exact e.map_source hp
  have hU : (fun s : ℝ => ((s, 0) : ℝ × ℝ)) ⁻¹' e.target ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hT)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hs : ((ε / 2, 0) : ℝ × ℝ) ∈ e.target := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have h1 := h _ (e.map_target hs)
  rw [e.right_inv hs] at h1
  have h2 := h1.2.1 (h1.1.2 rfl)
  simp only at h2
  linarith

/-! ## Arrangements -/

/-- The three coordinate lines form an arrangement. -/
theorem exists_coordinate_triangle :
    ∃ A : PseudolineArrangement 3, ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0} := by
  obtain ⟨A, hA⟩ := exists_line_arrangement 3 (fun i => (ℝ ∙ (basisPt i : E3))ᗮ)
    (fun i => finrank_perp (single_ne i)) (fun i j h => by
      by_contra hne
      have h1 : (basisPt i : E3) ∈ (ℝ ∙ (basisPt j : E3))ᗮ := by
        rw [mem_perp, inner_basisPt]; exact basisPt_ne (Ne.symm hne)
      have h' : (ℝ ∙ (basisPt i : E3))ᗮ = (ℝ ∙ (basisPt j : E3))ᗮ := h
      rw [← h', mem_perp, inner_basisPt, basisPt_self] at h1
      exact one_ne_zero h1)
  exact ⟨A, fun i => (hA i).trans (projLine_coord i)⟩

theorem arrangement_curves_ne {n : ℕ} (A : PseudolineArrangement n) (i j : Fin n) (h : i ≠ j) :
    A.curve i ≠ A.curve j := A.injective.ne h

/-- One line repeated is not an arrangement. -/
theorem repeated_line_not_arrangement (L : Set RP2) :
    ¬ ∃ A : PseudolineArrangement 2, ∀ i, A.curve i = L := by
  rintro ⟨A, hA⟩
  exact A.injective.ne (by decide : (0 : Fin 2) ≠ 1) ((hA 0).trans (hA 1).symm)

section Triangle

variable (A : PseudolineArrangement 3)
  (hA : ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0})

include hA

private theorem mem_curve (x : S2) (i : Fin 3) : toRP2 x ∈ A.curve i ↔ (x : E3) i = 0 := by
  rw [hA, mem_coord_line]

private theorem triangle_vertexSet : A.vertexSet = Set.range fun k => toRP2 (basisPt k) := by
  ext q
  obtain ⟨x, rfl⟩ := toRP2_surjective q
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    rw [mem_curve A hA] at hi hj
    have hthird : ∀ i j : Fin 3, i ≠ j → ∃ k, ∀ l, l ≠ k → l = i ∨ l = j := by decide
    obtain ⟨k, hk⟩ := hthird i j hij
    refine ⟨k, (toRP2_eq_of_smul (c := (x : E3) k) ?_).symm⟩
    ext l
    by_cases hl : l = k
    · subst hl; simp [basisPt_apply]
    · rcases hk l hl with rfl | rfl
      · simp [basisPt_apply, hl, hi]
      · simp [basisPt_apply, hl, hj]
  · rintro ⟨k, hk⟩
    have hk' : toRP2 (basisPt k) = toRP2 x := hk
    rw [← hk']
    have htwo : ∀ k : Fin 3, ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
    obtain ⟨i, j, hij, hi, hj⟩ := htwo k
    exact ⟨i, j, hij, (mem_curve A hA _ _).2 (basisPt_ne hi),
      (mem_curve A hA _ _).2 (basisPt_ne hj)⟩

theorem triangle_vertices :
    A.vertices = Finset.univ.map ⟨fun k => toRP2 (basisPt k), toRP2_basisPt_injective⟩ := by
  ext q
  rw [PseudolineArrangement.vertices, Set.Finite.mem_toFinset, triangle_vertexSet A hA]
  simp

theorem triangle_vertices_ne_empty : PseudolineArrangement.vertices A ≠ ∅ := by
  rw [triangle_vertices A hA]
  exact (Finset.univ_nonempty.map).ne_empty

theorem basisPt_mem_vertexSet (k : Fin 3) : toRP2 (basisPt k) ∈ A.vertexSet := by
  rw [triangle_vertexSet A hA]; exact ⟨k, rfl⟩

/-- A point on only one of the three lines is not a vertex. -/
theorem notMem_vertexSet (x : S2) (h1 : (x : E3) 1 ≠ 0) (h2 : (x : E3) 2 ≠ 0) :
    ¬ toRP2 x ∈ A.vertexSet := by
  rintro ⟨i, j, hij, hi, hj⟩
  rw [mem_curve A hA] at hi hj
  have h : ∀ l : Fin 3, (x : E3) l = 0 → l = 0 := by
    intro l hl
    fin_cases l
    · rfl
    · exact absurd hl h1
    · exact absurd hl h2
  exact hij ((h i hi).trans (h j hj).symm)

theorem triangle_mult (k : Fin 3) : A.mult (toRP2 (basisPt k)) = 2 := by
  have h : {i | toRP2 (basisPt k) ∈ A.curve i} =
      ((Finset.univ.erase k : Finset (Fin 3)) : Set _) := by
    ext i
    simp only [Set.mem_ofPred_eq, mem_curve A hA, basisPt_apply]
    simp
  rw [PseudolineArrangement.mult, h, Set.ncard_coe_finset]
  simp

theorem triangle_mult_ne_three (k : Fin 3) : A.mult (toRP2 (basisPt k)) ≠ 3 := by
  rw [triangle_mult A hA]; decide

theorem triangle_vertsOn (i : Fin 3) : PseudolineArrangement.vertsOn A i = 2 := by
  have h : A.vertexSet ∩ A.curve i =
      (fun k => toRP2 (basisPt k)) '' ((Finset.univ.erase i : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [triangle_vertexSet A hA]
    ext q
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      refine ⟨k, ?_, rfl⟩
      have h1 := (mem_curve A hA _ _).1 hk
      have hki : k ≠ i := by
        rintro rfl
        rw [basisPt_self] at h1
        exact one_ne_zero h1
      simpa using hki
    · rintro ⟨k, hk, rfl⟩
      have hki : k ≠ i := by simpa using hk
      exact ⟨⟨k, rfl⟩, (mem_curve A hA _ _).2 (basisPt_ne hki.symm)⟩
  rw [PseudolineArrangement.vertsOn, h, Set.ncard_image_of_injective _ toRP2_basisPt_injective,
    Set.ncard_coe_finset]
  simp

theorem triangle_vertsOn_ne_three (i : Fin 3) : PseudolineArrangement.vertsOn A i ≠ 3 := by
  rw [triangle_vertsOn A hA]; decide

theorem triangle_not_isPencil : ¬ PseudolineArrangement.IsPencil A := by
  rintro ⟨p, hp⟩
  obtain ⟨x, rfl⟩ := toRP2_surjective p
  have h := sphere_coord x
  rw [(mem_curve A hA _ _).1 (hp 0), (mem_curve A hA _ _).1 (hp 1),
    (mem_curve A hA _ _).1 (hp 2)] at h
  norm_num at h

end Triangle

/-- Any two crossing pseudolines form a pencil. -/
theorem two_curves_isPencil (A : PseudolineArrangement 2) : A.IsPencil := by
  obtain ⟨p, hp, -⟩ := A.cross 0 1 (by decide)
  have h : p ∈ A.curve 0 ∩ A.curve 1 := by rw [hp]; rfl
  exact ⟨p, fun i => by fin_cases i; exacts [h.1, h.2]⟩

/-! ## The area function -/

theorem areaFn_two_zero : areaFn 2 0 = 0 := by
  have h : arcsin (sin (π / (2 * (2 : ℕ)))) = π / (2 * (2 : ℕ)) :=
    arcsin_sin (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
  rw [areaFn, cos_zero, one_mul, h, sub_self, mul_zero]

/-- The value for which the three coordinate lines give equality in both sums. -/
theorem areaFn_two_quarter : areaFn 2 (π / 4) = 2 * π / 3 := by
  have h4 : π / (2 * ((2 : ℕ) : ℝ)) = π / 4 := by push_cast; ring
  have h : cos (π / 4) * sin (π / 4) = sin (π / 6) := by
    rw [cos_pi_div_four, sin_pi_div_four, sin_pi_div_six]
    have : √2 * √2 = (2 : ℝ) := mul_self_sqrt (by norm_num)
    linarith
  rw [areaFn, h4, h, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  push_cast
  ring

theorem areaFn_two_quarter_ne : areaFn 2 (π / 4) ≠ π := by
  rw [areaFn_two_quarter]
  intro h
  linarith [pi_pos]

/-! ## Spherical angles, triangles and area -/

private theorem angle_eq_of_cos {x y : E3} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) (hx : x ≠ 0)
    (hy : y ≠ 0) (h : (inner ℝ x y : ℝ) = cos θ * (‖x‖ * ‖y‖)) :
    InnerProductGeometry.angle x y = θ := by
  have h2 : ‖x‖ * ‖y‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy)
  rw [InnerProductGeometry.angle, h, mul_div_cancel_right₀ _ h2, arccos_cos h0 h1]

theorem sphAngle_octant : sphAngle (basisPt 0) (basisPt 1) (basisPt 2) = π / 2 := by
  rw [sphAngle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simp [inner_coord, basisPt_apply]

theorem sphAngle_octant_ne_zero : sphAngle (basisPt 0) (basisPt 1) (basisPt 2) ≠ 0 := by
  rw [sphAngle_octant]; exact (by linarith [pi_pos] : (0 : ℝ) < π / 2).ne'

/-- An explicit right triangle with `r = 2` and `R = π/4`. -/
theorem exists_octant_triangle :
    ∃ a b c : S2, InnerProductGeometry.angle (a : E3) (b : E3) = π / 4 ∧
      sphAngle a b c = π / (2 * (2 : ℕ)) ∧ sphAngle b a c = π / 2 := by
  have s2 : √2 * √2 = (2 : ℝ) := mul_self_sqrt (by norm_num)
  have s3 : √3 * √3 = (3 : ℝ) := mul_self_sqrt (by norm_num)
  have p2 : 0 < √2 := sqrt_pos.2 (by norm_num)
  have p3 : 0 < √3 := sqrt_pos.2 (by norm_num)
  have i2 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by rw [← mul_inv, s2]; norm_num
  have i3 : (√3)⁻¹ * (√3)⁻¹ = (1 / 3 : ℝ) := by rw [← mul_inv, s3]; norm_num
  have hb : ‖(!₂[(√2)⁻¹, (√2)⁻¹, 0] : E3)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_coord]
    simp only [Matrix.cons_val, pow_two, i2]; norm_num
  have hc : ‖(!₂[(√3)⁻¹, (√3)⁻¹, (√3)⁻¹] : E3)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_coord]
    simp only [Matrix.cons_val, pow_two, i3]; norm_num
  let b : S2 := ⟨_, mem_sphere_zero_iff_norm.2 hb⟩
  let c : S2 := ⟨_, mem_sphere_zero_iff_norm.2 hc⟩
  have b0 : (b : E3) 0 = (√2)⁻¹ := rfl
  have b1 : (b : E3) 1 = (√2)⁻¹ := rfl
  have b2 : (b : E3) 2 = 0 := rfl
  have c0 : (c : E3) 0 = (√3)⁻¹ := rfl
  have c1 : (c : E3) 1 = (√3)⁻¹ := rfl
  have c2 : (c : E3) 2 = (√3)⁻¹ := rfl
  have cosq : cos (π / 4) = (√2)⁻¹ := by
    rw [cos_pi_div_four, eq_comm, inv_eq_iff_eq_inv, inv_div, eq_div_iff p2.ne']; exact s2
  refine ⟨basisPt 0, b, c, ?_, ?_, ?_⟩
  · refine angle_eq_of_cos (by positivity) (by linarith [pi_pos]) (single_ne 0) ?_ ?_
    · intro h; have := norm_S2 b; rw [h] at this; simp at this
    · rw [norm_S2, norm_S2, inner_basisPt, cosq, b0]; ring
  · have e1 : (b : E3) - (inner ℝ (basisPt 0 : E3) (b : E3) : ℝ) • (basisPt 0 : E3) =
        (√2)⁻¹ • (basisPt 1 : E3) := by
      refine ext_coord ?_ ?_ ?_ <;> simp [inner_basisPt, basisPt_apply, b0, b1, b2]
    have e2 : (c : E3) - (inner ℝ (basisPt 0 : E3) (c : E3) : ℝ) • (basisPt 0 : E3) =
        (√3)⁻¹ • (!₂[0, 1, 1] : E3) := by
      refine ext_coord ?_ ?_ ?_ <;> simp [inner_basisPt, basisPt_apply, c0, c1, c2]
    have hq : π / (2 * ((2 : ℕ) : ℝ)) = π / 4 := by push_cast; ring
    have hn : ‖(!₂[0, 1, 1] : E3)‖ = √2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) p2.le, norm_sq_coord, pow_two √2, s2]
      simp; norm_num
    rw [sphAngle, e1, e2, InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.2 p2),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.2 p3), hq]
    refine angle_eq_of_cos (by positivity) (by linarith [pi_pos]) (single_ne 1) ?_ ?_
    · rw [← norm_ne_zero_iff, hn]; exact p2.ne'
    · rw [norm_S2, hn, inner_basisPt, cosq, one_mul, inv_mul_cancel₀ p2.ne']; simp
  · rw [sphAngle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    have hbb : (inner ℝ (b : E3) (b : E3) : ℝ) = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_S2]; norm_num
    have hba : (inner ℝ (b : E3) (basisPt 0 : E3) : ℝ) = (√2)⁻¹ := by
      rw [real_inner_comm, inner_basisPt, b0]
    have hbc : (inner ℝ (b : E3) (c : E3) : ℝ) = 2 * ((√2)⁻¹ * (√3)⁻¹) := by
      rw [inner_coord, b0, b1, b2, c0, c1, c2]; ring
    have hac : (inner ℝ (basisPt 0 : E3) (c : E3) : ℝ) = (√3)⁻¹ := by rw [inner_basisPt, c0]
    have hab : (inner ℝ (basisPt 0 : E3) (b : E3) : ℝ) = (√2)⁻¹ := by rw [inner_basisPt, b0]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hbb, hba, hbc, hac, hab]
    linear_combination (-2 * (√3)⁻¹) * i2

theorem basisPt_mem_sphTriangle : basisPt 0 ∈ sphTriangle (basisPt 0) (basisPt 1) (basisPt 2) :=
  ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by simp⟩

theorem neg_basisPt_notMem_sphTriangle :
    ¬ -basisPt 0 ∈ sphTriangle (basisPt 0) (basisPt 1) (basisPt 2) := by
  rintro ⟨s, t, u, hs, -, -, h⟩
  have := congrArg (fun x : E3 => x 0) h
  simp [basisPt_apply] at this
  linarith

/-- The whole sphere has area `4π`. -/
theorem sphArea_univ : sphArea Set.univ = 4 * π := by
  rw [sphArea, MeasureTheory.Measure.toSphere_real_apply_univ, finrank_E3,
    MeasureTheory.Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal (by positivity)]
  push_cast
  ring

theorem sphArea_univ_ne : sphArea Set.univ ≠ 2 * π := by
  rw [sphArea_univ]
  intro h
  linarith [pi_pos]

/-! ## Arcs -/

private theorem arc_of_cone {a b : E3} (hli : ∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    IsArcBetween {x : S2 | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ (x : E3) = s • a + t • b}
      (dir a ha) (dir b hb) := by
  have hne : ∀ t : unitInterval, (1 - (t : ℝ)) • a + (t : ℝ) • b ≠ 0 := by
    intro t h
    obtain ⟨h1, h2⟩ := hli _ _ h
    linarith
  refine ⟨fun t => dir _ (hne t), ?_, ?_, ?_, ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun t : unitInterval => (1 - (t : ℝ)) • a + (t : ℝ) • b := by fun_prop
    exact (hc.norm.inv₀ fun t => norm_ne_zero_iff.2 (hne t)).smul hc
  · intro t t' h
    have h1 : ‖(1 - (t : ℝ)) • a + (t : ℝ) • b‖⁻¹ • ((1 - (t : ℝ)) • a + (t : ℝ) • b) =
        ‖(1 - (t' : ℝ)) • a + (t' : ℝ) • b‖⁻¹ • ((1 - (t' : ℝ)) • a + (t' : ℝ) • b) :=
      congrArg Subtype.val h
    have hp : 0 < ‖(1 - (t : ℝ)) • a + (t : ℝ) • b‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hne t))
    generalize ‖(1 - (t : ℝ)) • a + (t : ℝ) • b‖⁻¹ = p at h1 hp
    generalize ‖(1 - (t' : ℝ)) • a + (t' : ℝ) • b‖⁻¹ = q at h1
    obtain ⟨h2, h3⟩ := hli (p * (1 - (t : ℝ)) - q * (1 - (t' : ℝ))) (p * (t : ℝ) - q * (t' : ℝ)) (by
      rw [← sub_eq_zero] at h1
      rw [← h1]
      module)
    have hpq : p = q := by linarith
    subst hpq
    refine Subtype.ext (mul_left_cancel₀ hp.ne' ?_)
    linarith
  · refine Subtype.ext ?_
    simp [dir_coe]
  · refine Subtype.ext ?_
    simp [dir_coe]
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      have h0 := inv_nonneg.2 (norm_nonneg ((1 - (t : ℝ)) • a + (t : ℝ) • b))
      refine ⟨_, _, mul_nonneg h0 (sub_nonneg.2 t.2.2), mul_nonneg h0 t.2.1, ?_⟩
      rw [dir_coe, smul_add, smul_smul, smul_smul]
    · rintro ⟨s, t, hs, ht, hx⟩
      have hst : 0 < s + t := by
        rcases (add_nonneg hs ht).eq_or_lt with h | h
        · have h1 : s = 0 := by linarith
          have h2 : t = 0 := by linarith
          rw [h1, h2, zero_smul, zero_smul, add_zero] at hx
          exact absurd ⟨x, hx⟩ zero_not_S2
        · exact h
      have hT : t / (s + t) ∈ unitInterval :=
        ⟨div_nonneg ht hst.le, (div_le_one hst).2 (by linarith)⟩
      have e : (1 - t / (s + t)) • a + (t / (s + t)) • b = (s + t)⁻¹ • (x : E3) := by
        have h1 : 1 - t / (s + t) = (s + t)⁻¹ * s := by field_simp; ring
        rw [hx, smul_add, smul_smul, smul_smul, h1, div_eq_inv_mul]
      refine ⟨⟨_, hT⟩, Subtype.ext ?_⟩
      rw [dir_coe]
      change ‖(1 - t / (s + t)) • a + (t / (s + t)) • b‖⁻¹ •
        ((1 - t / (s + t)) • a + (t / (s + t)) • b) = x
      rw [e, norm_smul, norm_S2, mul_one, norm_inv, inv_inv, norm_of_nonneg hst.le, smul_smul,
        mul_inv_cancel₀ hst.ne', one_smul]

private theorem dir_basisPt (k : Fin 3) (h : (basisPt k : E3) ≠ 0) :
    dir (basisPt k : E3) h = basisPt k := Subtype.ext (by simp [dir_coe])

theorem exists_arc : ∃ T, IsArcBetween T (basisPt 0) (basisPt 1) := by
  have h := arc_of_cone (a := basisPt 0) (b := basisPt 1) (fun s t h => by
    have h0 := congrArg (fun x : E3 => x 0) h
    have h1 := congrArg (fun x : E3 => x 1) h
    simp [basisPt_apply] at h0 h1
    exact ⟨h0, h1⟩) (single_ne 0) (single_ne 1)
  rw [dir_basisPt, dir_basisPt] at h
  exact ⟨_, h⟩

/-- An arc has two different ends. -/
theorem not_isArcBetween_self (T : Set S2) (x : S2) : ¬ IsArcBetween T x x := by
  rintro ⟨γ, -, hinj, h0, h1, -⟩
  exact zero_ne_one (hinj (h0.trans h1.symm))

/-! ## The tetrahedron -/

private theorem tetra_rel {c : Fin 4 → ℝ} (h : ∑ u, c u • tetra u = 0) (u v : Fin 4) :
    c u = c v := by
  have h0 := congrArg (fun x : E3 => x 0) h
  have h1 := congrArg (fun x : E3 => x 1) h
  have h2 := congrArg (fun x : E3 => x 2) h
  simp [Fin.sum_univ_four, tetra] at h0 h1 h2
  have e1 : c 1 = c 0 := by linarith
  have e2 : c 2 = c 0 := by linarith
  have e3 : c 3 = c 0 := by linarith
  have key : ∀ w, c w = c 0 := by intro w; fin_cases w; exacts [rfl, e1, e2, e3]
  rw [key u, key v]

private theorem inner_tetra (u v : Fin 4) :
    (inner ℝ (tetra u) (tetra v) : ℝ) = if u = v then 3 else -1 := by
  rw [inner_coord]
  fin_cases u <;> fin_cases v <;> simp [tetra] <;> norm_num

private theorem tetra_injective : Function.Injective tetra := by
  intro u v h
  by_contra hne
  have h1 := inner_tetra u v
  rw [h, inner_tetra, ite_eq_left rfl, ite_eq_right hne] at h1
  norm_num at h1

private theorem tetra_ne_zero (u : Fin 4) : tetra u ≠ 0 := by
  intro h
  have := inner_tetra u u
  rw [h, inner_zero_left, ite_eq_left rfl] at this
  norm_num at this

private theorem exists_third (v w : Fin 4) : ∃ u, u ≠ v ∧ u ≠ w := by
  revert v w; decide

private theorem tetra_pair {v w : Fin 4} (hvw : v ≠ w) (s t : ℝ)
    (h : s • tetra v + t • tetra w = 0) : s = 0 ∧ t = 0 := by
  obtain ⟨u, huv, huw⟩ := exists_third v w
  let c : Fin 4 → ℝ := fun i => (if i = v then s else 0) + if i = w then t else 0
  have hc : ∑ i, c i • tetra i = 0 := by
    simp only [c, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact h
  have h1 := tetra_rel hc v u
  have h2 := tetra_rel hc w u
  simp only [c, huv, huw, hvw, hvw.symm, ite_true, ite_false, add_zero, zero_add] at h1 h2
  exact ⟨h1, h2⟩

/-! ## 3-connected and planar graphs -/

theorem completeGraph_isThreeConnected : IsThreeConnected (⊤ : SimpleGraph (Fin 4)) := by
  refine ⟨by simp, fun S hS => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u ∉ S := by
    by_contra hcon
    push Not at hcon
    have : S = Finset.univ := Finset.eq_univ_iff_forall.2 hcon
    rw [this] at hS
    simp at hS
  have : Nonempty {v | v ∉ S} := ⟨⟨u, hu⟩⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨fun x y => ?_, this⟩
  by_cases hxy : x = y
  · rw [hxy]
  · exact SimpleGraph.Adj.reachable (by simpa [Subtype.ext_iff] using hxy)

/-- A 4-cycle is connected, but removing two opposite vertices disconnects it. -/
theorem fourCycle_not_isThreeConnected : ¬ IsThreeConnected (SimpleGraph.cycleGraph 4) := by
  rintro ⟨-, h⟩
  have hc := (h {0, 2} (by decide)).preconnected
  have hbot : (SimpleGraph.cycleGraph 4).induce {v | v ∉ ({0, 2} : Finset (Fin 4))} = ⊥ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    have key : ∀ x y : Fin 4, x ∉ ({0, 2} : Finset (Fin 4)) → y ∉ ({0, 2} : Finset (Fin 4)) →
        ¬ (SimpleGraph.cycleGraph 4).Adj x y := by decide
    simpa using key x y hx hy
  rw [hbot, SimpleGraph.preconnected_bot_iff_subsingleton] at hc
  have := congrArg Subtype.val (hc.elim ⟨1, by decide⟩ ⟨3, by decide⟩)
  exact absurd this (by decide)

private theorem exists_fourth (u v w : Fin 4) : ∃ i, i ≠ u ∧ i ≠ v ∧ i ≠ w := by
  revert u v w; decide

private theorem sum_pair {v w : Fin 4} (hvw : v ≠ w) {c : Fin 4 → ℝ}
    (hc : ∀ i, i ≠ v → i ≠ w → c i = 0) :
    ∑ i, c i • tetra i = c v • tetra v + c w • tetra w :=
  Finset.sum_eq_add v w hvw (fun i _ hi => by rw [hc i hi.1 hi.2, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)

private theorem sum_single {v : Fin 4} {c : Fin 4 → ℝ} (hc : ∀ i, i ≠ v → c i = 0) :
    ∑ i, c i • tetra i = c v • tetra v :=
  Finset.sum_eq_single v (fun i _ hi => by rw [hc i hi, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h)

/-- The tetrahedron drawn on the sphere by projection from the centre. -/
private theorem tetra_isSphereDrawing :
    IsSphereDrawing (⊤ : SimpleGraph (Fin 4)) (fun u => dir (tetra u) (tetra_ne_zero u))
      (fun e => {x : S2 | ∃ c : Fin 4 → ℝ, (∀ u, 0 ≤ c u) ∧ (∀ u, u ∉ e → c u = 0) ∧
        (x : E3) = ∑ u, c u • tetra u}) where
  injective := by
    intro u v h
    by_contra hne
    have h1 : ‖tetra u‖⁻¹ • tetra u = ‖tetra v‖⁻¹ • tetra v := congrArg Subtype.val h
    have h2 := tetra_pair hne ‖tetra u‖⁻¹ (-‖tetra v‖⁻¹) (by rw [h1, neg_smul, add_neg_cancel])
    exact inv_ne_zero (norm_ne_zero_iff.2 (tetra_ne_zero u)) h2.1
  joins := by
    intro v w hvw
    have hne : v ≠ w := hvw.ne
    have h := arc_of_cone (tetra_pair hne) (tetra_ne_zero v) (tetra_ne_zero w)
    convert h using 1
    ext x
    constructor
    · rintro ⟨c, hc0, hc, hx⟩
      refine ⟨c v, c w, hc0 v, hc0 w, hx.trans (sum_pair hne fun i h1 h2 => hc i ?_)⟩
      simp [h1, h2]
    · rintro ⟨s, t, hs, ht, hx⟩
      refine ⟨fun i => if i = v then s else if i = w then t else 0, ?_, ?_, ?_⟩
      · intro i
        dsimp only
        split_ifs
        exacts [hs, ht, le_rfl]
      · intro i hi
        rw [Sym2.mem_iff, not_or] at hi
        simp [hi.1, hi.2]
      · rw [sum_pair hne (fun i h1 h2 => by simp [h1, h2])]
        simpa [hne.symm] using hx
  avoids := by
    intro e _ u hu
    induction e using Sym2.ind with | _ v w => ?_
    obtain ⟨c, -, hc, hx⟩ := hu
    by_contra hcon
    have hcon' : ¬ (u = v ∨ u = w) := by simpa using hcon
    rw [not_or] at hcon'
    obtain ⟨i, hiu, hiv, hiw⟩ := exists_fourth u v w
    have hx' : ‖tetra u‖⁻¹ • tetra u = ∑ i, c i • tetra i := hx
    have h0 : ∑ i, (c i - if i = u then ‖tetra u‖⁻¹ else 0) • tetra i = 0 := by
      simp only [sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [← hx', sub_self]
    have h1 := tetra_rel h0 u i
    simp only [hiu, ite_true, ite_false, hc u hcon, hc i (by simp [hiv, hiw])] at h1
    have h2 := inv_ne_zero (norm_ne_zero_iff.2 (tetra_ne_zero u))
    exact h2 (by linarith)
  disjoint := by
    intro e _ f _ hef x hx
    obtain ⟨⟨c, hc0, hc, hxc⟩, ⟨d, hd0, hd, hxd⟩⟩ := hx
    have hout : ∀ e : Sym2 (Fin 4), ∃ i, i ∉ e := by
      intro e
      induction e using Sym2.ind with | _ v w => ?_
      obtain ⟨i, h1, h2⟩ := exists_third v w
      exact ⟨i, by simp [h1, h2]⟩
    have h0 : ∑ i, (c i - d i) • tetra i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← hxc, ← hxd, sub_self]
    obtain ⟨i, hi⟩ := hout e
    obtain ⟨j, hj⟩ := hout f
    have hcd : ∀ k, c k = d k := by
      intro k
      have h1 := tetra_rel h0 k i
      have h2 := tetra_rel h0 k j
      rw [hc i hi] at h1
      rw [hd j hj] at h2
      have := hd0 i
      have := hc0 j
      linarith
    obtain ⟨u, hu⟩ : ∃ u, c u ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact zero_not_S2 ⟨x, by rw [hxc]; simp [hcon]⟩
    have hue : u ∈ e := by by_contra h; exact hu (hc u h)
    have huf : u ∈ f := by by_contra h; exact hu ((hcd u).trans (hd u h))
    refine ⟨u, hue, huf, ?_⟩
    have hz : ∀ k, k ≠ u → c k = 0 := by
      intro k hk
      by_contra hck
      have hke : k ∈ e := by by_contra h; exact hck (hc k h)
      have hkf : k ∈ f := by by_contra h; exact hck ((hcd k).trans (hd k h))
      exact hef (((Sym2.mem_and_mem_iff hk).1 ⟨hke, hue⟩).trans
        ((Sym2.mem_and_mem_iff hk).1 ⟨hkf, huf⟩).symm)
    rw [sum_single hz] at hxc
    have hn := norm_S2 x
    rw [hxc, norm_smul, norm_of_nonneg (hc0 u)] at hn
    refine Subtype.ext ?_
    rw [hxc, dir_coe, eq_inv_of_mul_eq_one_left hn]

theorem completeGraph_isPlanar : IsPlanar (⊤ : SimpleGraph (Fin 4)) :=
  ⟨_, _, tetra_isSphereDrawing⟩

theorem exists_isSphereDrawing :
    ∃ pos arc, IsSphereDrawing (⊤ : SimpleGraph (Fin 4)) pos arc := completeGraph_isPlanar

theorem constant_not_isSphereDrawing (arc : Sym2 (Fin 2) → Set S2) :
    ¬ IsSphereDrawing (⊤ : SimpleGraph (Fin 2)) (fun _ => basisPt 0) arc := fun h =>
  absurd (h.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- A graph with more vertices than the sphere has points is not planar. -/
theorem large_not_isPlanar : ¬ IsPlanar (⊥ : SimpleGraph (Set S2)) := by
  rintro ⟨pos, arc, h⟩
  exact Function.cantor_injective pos h.injective

/-! ## Edge-tangent polyhedra -/

private theorem sum_inner_tetra (x : E3) :
    (inner ℝ (tetra 0) x : ℝ) + inner ℝ (tetra 1) x + inner ℝ (tetra 2) x +
      inner ℝ (tetra 3) x = 0 := by
  simp only [inner_coord]
  simp [tetra]
  ring

private theorem tetra_expand (x : E3) :
    ∑ u, ((1 + (inner ℝ (tetra u) x : ℝ)) / 4) • tetra u = x := by
  simp only [inner_coord, Fin.sum_univ_four]
  refine ext_coord ?_ ?_ ?_ <;> simp [tetra] <;> ring

private theorem mem_hull {x : E3} :
    x ∈ convexHull ℝ (Set.range tetra) ↔ ∀ u, 0 ≤ 1 + (inner ℝ (tetra u) x : ℝ) := by
  constructor
  · intro hx
    have hconv : Convex ℝ {x : E3 | ∀ u, 0 ≤ 1 + (inner ℝ (tetra u) x : ℝ)} := by
      intro x hx y hy a b ha hb hab u
      have h1 := mul_nonneg ha (hx u)
      have h2 := mul_nonneg hb (hy u)
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith
    refine convexHull_min ?_ hconv hx
    rintro _ ⟨v, rfl⟩ u
    rw [inner_tetra]
    split_ifs <;> norm_num
  · intro hx
    rw [← tetra_expand x]
    refine (convex_convexHull ℝ _).sum_mem (fun u _ => by linarith [hx u]) ?_
      fun u _ => subset_convexHull ℝ _ ⟨u, rfl⟩
    rw [Fin.sum_univ_four]
    linarith [sum_inner_tetra x]

private theorem four_single {f : Fin 4 → ℝ} (h0 : ∀ u, 0 ≤ 1 + f u)
    (hs : f 0 + f 1 + f 2 + f 3 = 0) (v : Fin 4) :
    f v ≤ 3 ∧ (3 ≤ f v → ∀ u, u ≠ v → f u = -1) := by
  have a0 := h0 0
  have a1 := h0 1
  have a2 := h0 2
  have a3 := h0 3
  constructor
  · fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  · intro h u huv
    fin_cases v <;> fin_cases u <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at h huv ⊢ <;>
      linarith

private theorem four_pair {f : Fin 4 → ℝ} (h0 : ∀ u, 0 ≤ 1 + f u)
    (hs : f 0 + f 1 + f 2 + f 3 = 0) {v w : Fin 4} (hvw : v ≠ w) :
    f v + f w ≤ 2 ∧ (2 ≤ f v + f w → ∀ u, u ≠ v → u ≠ w → f u = -1) := by
  have a0 := h0 0
  have a1 := h0 1
  have a2 := h0 2
  have a3 := h0 3
  constructor
  · fin_cases v <;> fin_cases w <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false]
        at hvw ⊢ <;> linarith
  · intro h u huv huw
    fin_cases v <;> fin_cases w <;> fin_cases u <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false]
        at hvw h huv huw ⊢ <;> linarith

private theorem tetra_mem_hull (v : Fin 4) : tetra v ∈ convexHull ℝ (Set.range tetra) :=
  subset_convexHull ℝ _ ⟨v, rfl⟩

/-- The regular tetrahedron with corners `tetra` has all its edges tangent to the unit sphere. -/
theorem tetra_isEdgeTangentPolyhedron :
    IsEdgeTangentPolyhedron (⊤ : SimpleGraph (Fin 4)) tetra where
  injective := tetra_injective
  solid := by
    refine ⟨0, mem_interior.2 ⟨{x | ∀ u, 0 < 1 + (inner ℝ (tetra u) x : ℝ)},
      fun x hx => mem_hull.2 fun u => (hx u).le, ?_, fun u => by simp⟩⟩
    have h : {x : E3 | ∀ u, 0 < 1 + (inner ℝ (tetra u) x : ℝ)} =
        ⋂ u, {x | 0 < 1 + (inner ℝ (tetra u) x : ℝ)} := by
      ext x; simp
    rw [h]
    exact isOpen_iInter_of_finite fun u => isOpen_lt continuous_const (by fun_prop)
  extremePoints_eq := by
    refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
    rintro _ ⟨v, rfl⟩
    refine exposedPoints_subset_extremePoints ⟨tetra_mem_hull v, innerSL ℝ (tetra v),
      fun y hy => ?_⟩
    have h := four_single (f := fun u => (inner ℝ (tetra u) y : ℝ)) (mem_hull.1 hy)
      (sum_inner_tetra y) v
    simp only [innerSL_apply_apply]
    rw [inner_tetra, ite_eq_left rfl]
    refine ⟨h.1, fun h3 => ?_⟩
    have h4 := h.2 h3
    have h5 : (inner ℝ (tetra v) y : ℝ) = 3 := le_antisymm h.1 h3
    rw [← tetra_expand y, sum_single (v := v) fun i hi => by
      have h6 : (inner ℝ (tetra i) y : ℝ) = -1 := h4 i hi
      rw [h6]; norm_num, h5]
    norm_num
  adj_iff := by
    intro v w hvw
    refine ⟨fun _ _ => ?_, fun _ => hvw⟩
    refine ⟨innerSL ℝ (tetra v + tetra w), ?_⟩
    have hle : ∀ y ∈ convexHull ℝ (Set.range tetra),
        (inner ℝ (tetra v) y : ℝ) + inner ℝ (tetra w) y ≤ 2 := fun y hy =>
      (four_pair (f := fun u => (inner ℝ (tetra u) y : ℝ)) (mem_hull.1 hy)
        (sum_inner_tetra y) hvw).1
    ext x
    simp only [innerSL_apply_apply, inner_add_left]
    constructor
    · intro hx
      have hxh : x ∈ convexHull ℝ (Set.range tetra) :=
        segment_subset_convexHull (Set.mem_range_self v) (Set.mem_range_self w) hx
      refine ⟨hxh, fun y hy => (hle y hy).trans (le_of_eq ?_)⟩
      obtain ⟨a, b, -, -, hab, rfl⟩ := hx
      simp only [inner_add_right, real_inner_smul_right, inner_tetra, hvw, hvw.symm, ite_true,
        ite_false]
      linarith
    · rintro ⟨hxh, hx⟩
      have h1 := hx _ (tetra_mem_hull v)
      simp only [inner_tetra, hvw.symm, ite_true, ite_false] at h1
      have h2 := (four_pair (f := fun u => (inner ℝ (tetra u) x : ℝ)) (mem_hull.1 hxh)
        (sum_inner_tetra x) hvw).2 (by linarith)
      have h3 := hle x hxh
      refine ⟨(1 + (inner ℝ (tetra v) x : ℝ)) / 4, (1 + (inner ℝ (tetra w) x : ℝ)) / 4,
        by linarith [mem_hull.1 hxh v], by linarith [mem_hull.1 hxh w], by linarith, ?_⟩
      have h4 := sum_pair hvw (c := fun u => (1 + (inner ℝ (tetra u) x : ℝ)) / 4) fun i hi hi' => by
        have h6 : (inner ℝ (tetra i) x : ℝ) = -1 := h2 i hi hi'
        simp only [h6]; norm_num
      exact h4.symm.trans (tetra_expand x)
  tangent := by
    intro v w hvw
    have hne : v ≠ w := hvw.ne
    refine ⟨(1 / 2 : ℝ) • tetra v + (1 / 2 : ℝ) • tetra w,
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩, ?_, ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_tetra, hne, hne.symm, ite_true, ite_false]
      norm_num
    · simp only [inner_add_left, inner_sub_right, real_inner_smul_left, inner_tetra, hne,
        hne.symm, ite_true, ite_false]
      norm_num

/-- The tetrahedron of twice the size does not have its edges tangent to the unit sphere. -/
theorem double_tetra_not_isEdgeTangentPolyhedron :
    ¬ IsEdgeTangentPolyhedron (⊤ : SimpleGraph (Fin 4)) fun v => (2 : ℝ) • tetra v := by
  intro h
  obtain ⟨t, ⟨a, b, -, -, hab, rfl⟩, hn, -⟩ := h.tangent 0 1 (by simp)
  have h1 : ‖a • (2 : ℝ) • tetra 0 + b • (2 : ℝ) • tetra 1‖ ^ 2 = 1 := by rw [hn]; norm_num
  rw [norm_sq_coord] at h1
  simp [tetra] at h1
  nlinarith [sq_nonneg (a - b)]

/-- A single point is not the vertex set of a polyhedron, so the edge-tangent polyhedron theorem
needs its hypothesis on the graph. -/
theorem point_not_isEdgeTangentPolyhedron :
    ¬ ∃ p : Fin 1 → E3, IsEdgeTangentPolyhedron (⊥ : SimpleGraph (Fin 1)) p := by
  rintro ⟨p, h⟩
  have h1 := h.solid
  have h2 : Set.range p = {p 0} := by
    ext x
    simp [Fin.exists_fin_one, eq_comm]
  rw [h2, convexHull_singleton, interior_singleton] at h1
  exact Set.not_nonempty_empty h1

/-! ## Projective equivalence -/

theorem tetra_equivalent_neg : SphereProjectivelyEquivalent tetra fun v => -tetra v := by
  refine ⟨(LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ ℝ), fun z => ?_, fun _ => 1,
    fun v => ⟨one_pos, ?_⟩⟩
  · simp
  · simp

/-- A projective transformation preserving the sphere does not take its centre to a point outside
it. -/
theorem centre_not_equivalent_outside :
    ¬ SphereProjectivelyEquivalent (fun _ : Fin 1 => (0 : E3))
      fun _ => (2 : ℝ) • (basisPt 0 : E3) := by
  rintro ⟨Λ, hΛ, c, hc⟩
  obtain ⟨hpos, h⟩ := hc 0
  have h1 := hΛ (0, 1)
  rw [h] at h1
  simp only [Prod.smul_mk, norm_smul, norm_S2, norm_zero, smul_eq_mul, norm_eq_abs, mul_one] at h1
  rw [mul_pow, sq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  nlinarith [sq_pos_of_pos hpos]

/-! ## The cited theorem -/

/-- The cited theorem applies to the complete graph on four vertices, and there it says that the
tetrahedron `tetra` is the only edge-tangent realisation up to projective equivalence. -/
theorem edgeTangent_completeGraph (h : EdgeTangentPolyhedronTheorem) :
    (∃ p : Fin 4 → E3, IsEdgeTangentPolyhedron (⊤ : SimpleGraph (Fin 4)) p) ∧
      ∀ p : Fin 4 → E3, IsEdgeTangentPolyhedron (⊤ : SimpleGraph (Fin 4)) p →
        SphereProjectivelyEquivalent tetra p :=
  have h' := h (Fin 4) ⊤ completeGraph_isThreeConnected completeGraph_isPlanar
  ⟨h'.1, fun p hp => h'.2 tetra p tetra_isEdgeTangentPolyhedron hp⟩

/-- The cited theorem excludes an edge-tangent tetrahedron that is not projectively equivalent to
the regular one. -/
theorem edgeTangent_excludes : ¬ (EdgeTangentPolyhedronTheorem ∧
    ∃ p : Fin 4 → E3, IsEdgeTangentPolyhedron (⊤ : SimpleGraph (Fin 4)) p ∧
      ¬ SphereProjectivelyEquivalent tetra p) := by
  rintro ⟨h, p, hp, hne⟩
  exact hne ((edgeTangent_completeGraph h).2 p hp)

/-! ## Witnesses for the hypotheses of the compared theorems -/

theorem witness_finite_vertexSet : ∃ (n : ℕ) (_ : PseudolineArrangement n), True :=
  ⟨3, exists_coordinate_triangle.choose, trivial⟩

theorem witness_vertex_count : ∃ (n : ℕ) (_ : PseudolineArrangement n), True :=
  ⟨3, exists_coordinate_triangle.choose, trivial⟩

theorem witness_areaFn_increasing : ∃ (r : ℕ) (_ : 2 ≤ r), True :=
  ⟨2, le_rfl, trivial⟩

theorem witness_areaFn_eq_right_triangles :
    ∃ (r : ℕ) (_ : 2 ≤ r) (R : ℝ) (_ : 0 < R) (_ : R ≤ π / 2), True :=
  ⟨2, le_rfl, π / 4, by positivity, by linarith [pi_pos], trivial⟩

theorem witness_exists_line_arrangement :
    ∃ (n : ℕ) (W : Fin n → Submodule ℝ E3) (_ : ∀ i, Module.finrank ℝ (W i) = 2)
      (_ : Function.Injective W), True :=
  ⟨1, fun _ => (ℝ ∙ (basisPt 0 : E3))ᗮ, fun _ => finrank_perp (single_ne 0),
    Function.injective_of_subsingleton _, trivial⟩

/-- The hypotheses of the main theorem on `n` and the arrangement hold for the coordinate lines. The
cited theorem, its remaining hypothesis, is left out. -/
theorem witness_radii_and_long_pseudoline :
    ∃ (n : ℕ) (_ : 3 ≤ n) (A : PseudolineArrangement n) (_ : ¬ A.IsPencil), True := by
  obtain ⟨A, hA⟩ := exists_coordinate_triangle
  exact ⟨3, le_rfl, A, triangle_not_isPencil A hA, trivial⟩

/-- For the coordinate lines both conclusions of the main theorem hold with `R_v = π/4`, without
the cited theorem. -/
theorem triangle_radii (A : PseudolineArrangement 3)
    (hA : ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0}) :
    (∃ R : RP2 → ℝ, (∀ v ∈ A.vertices, 0 < R v ∧ R v < π / 2) ∧
      ((3 : ℕ) : ℝ) * π / 2 ≤ ∑ v ∈ A.vertices, (A.mult v : ℝ) * R v ∧
      ∑ v ∈ A.vertices, areaFn (A.mult v) (R v) ≤ 2 * π) ∧
    ∃ i, (0.321 : ℝ) * (3 : ℕ) + 1 < (A.vertsOn i : ℝ) := by
  refine ⟨⟨fun _ => π / 4, fun v _ => ⟨by positivity, by linarith [pi_pos]⟩, ?_, ?_⟩, 0, ?_⟩
  · rw [triangle_vertices A hA, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, triangle_mult A hA, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · rw [triangle_vertices A hA, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, triangle_mult A hA, areaFn_two_quarter,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · rw [triangle_vertsOn A hA]
    norm_num

end PseudolineNOver3LowerBou
