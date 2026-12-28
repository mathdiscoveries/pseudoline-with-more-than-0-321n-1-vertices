/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.AreaFn
public import PseudolineNOver3LowerBou.RightTri
public import PseudolineNOver3LowerBou.Count
public import PseudolineNOver3LowerBou.Lines
public import PseudolineNOver3LowerBou.Enumerate
public import PseudolineNOver3LowerBou.Tangent
public import PseudolineNOver3LowerBou.Antipodal
public import PseudolineNOver3LowerBou.Euler
public import PseudolineNOver3LowerBou.Long
public import PseudolineNOver3LowerBou.Radii
public import PseudolineNOver3LowerBou.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The main theorem

The main theorem is about an arrangement of `n ≥ 3` pseudolines, not all through one point, and
assumes the edge-tangent polyhedron theorem, `EdgeTangentPolyhedronTheorem`. The lifted arrangement
has a 3-connected planar graph, so it is the graph of a polyhedron with edges tangent to the unit
sphere. The polyhedron can be chosen centrally symmetric, and its vertices give the radii.
-/

public section

open Set Real

namespace PseudolineNOver3LowerBou

namespace CurveSystem

variable {n : ℕ} {V : Type} {S : CurveSystem n V}

/-- Assume `EdgeTangentPolyhedronTheorem`. If the graph of a curve system with `0 < n` is finite and
planar, it is the graph of a polyhedron with edges tangent to the unit sphere on which the
involution `S.neg` acts as `x ↦ -x`. -/
theorem exists_symmetric_polyhedron [Fintype V] (hKAT : EdgeTangentPolyhedronTheorem)
    (hn : 0 < n) (hpl : IsPlanar S.graph) :
    ∃ p : V → E3, TangentGraph S.graph p ∧ ∀ v, p (S.neg v) = -p v := by
  obtain ⟨⟨p, hp⟩, huniq⟩ := hKAT V S.graph (S.isThreeConnected hn) hpl
  have hinv : Function.Involutive S.neg := S.neg_neg
  have hr : range (p ∘ S.neg) = range p := hinv.surjective.range_comp p
  have hq : IsEdgeTangentPolyhedron S.graph (p ∘ S.neg) :=
    { injective := hp.injective.comp hinv.injective
      solid := by rw [hr]; exact hp.solid
      extremePoints_eq := by rw [hr]; exact hp.extremePoints_eq
      adj_iff := fun v w hvw => by
        rw [hr]
        refine Iff.trans ⟨fun h => S.adj_neg h, fun h => ?_⟩
          (hp.adj_iff _ _ (hinv.injective.ne hvw))
        have := S.adj_neg h
        rwa [S.neg_neg, S.neg_neg] at this
      tangent := fun v w hvw => hp.tangent _ _ (S.adj_neg hvw) }
  obtain ⟨p', hp', T, hT1, hT2, hT3⟩ := hp.tangentGraph.exists_symmetric hinv (huniq _ _ hp hq)
  have hR : S.Realizes p' T := ⟨hp', hT1, hT2, hT3⟩
  exact ⟨p', hp', hR.map_neg_vertex hn⟩

/-- The bound for the number of edges, for a finite curve system whose graph has an edge-tangent
realisation `p`. The degree of `v` in the graph is `2 * S.deg v`, so the graph has `∑ v, S.deg v`
edges, and this number is at most `3 |V| - 6`. -/
theorem sum_deg_le [Fintype V] {p : V → E3} (h : TangentGraph S.graph p) :
    2 * ∑ v, S.deg v + 12 ≤ 6 * Fintype.card V := by
  classical
  have h1 := h.toConvexGraph.card_adj_le
  have h2 : (Finset.univ.filter fun e : V × V => S.graph.Adj e.1 e.2).card =
      ∑ v, 2 * S.deg v := by
    simp only [← S.card_adj, Finset.card_filter, Fintype.sum_prod_type]
  rw [h2, ← Finset.mul_sum] at h1
  exact h1

end CurveSystem

namespace PseudolineArrangement

variable {n : ℕ} (A : PseudolineArrangement n)

/-- Each vertex has two points of the sphere over it. -/
theorem sum_sphereVertices [Fintype A.sphereVertices] (g : RP2 → ℝ) :
    ∑ v : A.sphereVertices, g (toRP2 v) = 2 * ∑ u ∈ A.vertices, g u := by
  classical
  have hm : ∀ v ∈ (Finset.univ : Finset A.sphereVertices), toRP2 (v : S2) ∈ A.vertices :=
    fun v _ => A.mem_vertices.2 v.2
  rw [← Finset.sum_fiberwise_of_maps_to hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨x, rfl⟩ := toRP2_surjective u
  have hx : toRP2 x ∈ A.vertexSet := A.mem_vertices.1 hu
  have hx' : toRP2 (-x) ∈ A.vertexSet := by rwa [toRP2_neg]
  have hf : (Finset.univ.filter fun v : A.sphereVertices => toRP2 (v : S2) = toRP2 x) =
      {⟨x, hx⟩, ⟨-x, hx'⟩} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, toRP2_eq_iff]
    exact or_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [hf, Finset.sum_pair (fun h => S2_ne_neg x (congrArg Subtype.val h)), toRP2_neg]
  ring

end PseudolineArrangement

/-- **Main theorem.** Assume the edge-tangent polyhedron theorem, `EdgeTangentPolyhedronTheorem`.
Let `n ≥ 3` pseudolines, not all through one point, form an arrangement.
(a) There are numbers `R_v ∈ (0, π/2)`, one for each vertex `v`, with `∑ r_v R_v ≥ nπ/2` and
`∑ A_{r_v}(R_v) ≤ 2π`. (b) Some pseudoline contains more than `0.321n + 1` vertices. -/
theorem radii_and_long_pseudoline (hKAT : EdgeTangentPolyhedronTheorem) (n : ℕ) (hn : 3 ≤ n)
    (A : PseudolineArrangement n) (h : ¬ A.IsPencil) :
    (∃ R : RP2 → ℝ, (∀ v ∈ A.vertices, 0 < R v ∧ R v < π / 2) ∧
      n * π / 2 ≤ ∑ v ∈ A.vertices, (A.mult v : ℝ) * R v ∧
      ∑ v ∈ A.vertices, areaFn (A.mult v) (R v) ≤ 2 * π) ∧
    ∃ i, (0.321 : ℝ) * n + 1 < (A.vertsOn i : ℝ) := by
  classical
  obtain ⟨S, hneg, hmem, hk, hpl⟩ := A.exists_system (by omega) h
  have : Fintype A.sphereVertices := A.finite_sphereVertices.fintype
  obtain ⟨p, hp, hpn⟩ := CurveSystem.exists_symmetric_polyhedron hKAT (by omega) hpl
  have hdeg : ∀ v : A.sphereVertices, S.deg v = A.mult (toRP2 v) := fun v => by
    rw [← A.card_through]
    refine congrArg Finset.card (Finset.ext fun i => ?_)
    rw [A.mem_through, ← hmem, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
  -- the radius depends only on the point of the projective plane
  obtain ⟨R, hR⟩ : ∃ R : RP2 → ℝ, ∀ v : A.sphereVertices, R (toRP2 v) = capRadius (p v) := by
    have hfac : Function.FactorsThrough (fun v => capRadius (p v))
        (fun v : A.sphereVertices => toRP2 v) := by
      intro v w hvw
      rcases toRP2_eq_iff.1 hvw with h' | h'
      · rw [Subtype.ext h']
      · have h1 : v = S.neg w := Subtype.ext (by rw [hneg, h'])
        simp only [h1, hpn, capRadius_neg]
    exact ⟨Function.extend (fun v : A.sphereVertices => toRP2 v) (fun v => capRadius (p v)) 0,
      fun v => hfac.extend_apply 0 v⟩
  have hlift : ∀ u ∈ A.vertices, ∃ v : A.sphereVertices, toRP2 v = u := fun u hu => by
    obtain ⟨x, rfl⟩ := toRP2_surjective u
    exact ⟨⟨x, A.mem_vertices.1 hu⟩, rfl⟩
  have hR0 : ∀ u ∈ A.vertices, 0 < R u ∧ R u < π / 2 := by
    intro u hu
    obtain ⟨v, rfl⟩ := hlift u hu
    rw [hR]
    exact ⟨capRadius_pos (hp.one_lt_norm v), capRadius_lt (hp.one_lt_norm v)⟩
  have hline : ∀ i, π / 2 ≤ ∑ u ∈ A.onLine i, R u := by
    intro i
    refine (CurveSystem.half_turn hp hpn i).trans ?_
    have hinj : InjOn (fun j : ℕ => toRP2 (S.P i j)) (Finset.range (S.k i) : Set ℕ) := by
      intro j hj j' hj' hjj
      have hd : (S.k i : ℤ) ∣ (j : ℤ) - j' := by
        rcases toRP2_eq_iff.1 hjj with h' | h'
        · exact (Dvd.intro_left 2 rfl).trans (S.P_inj i _ _ (Subtype.ext h'))
        · exact S.half_of_neg (Subtype.ext (by rw [hneg]; exact h'))
      have h1 := Finset.mem_range.1 hj
      have h2 := Finset.mem_range.1 hj'
      have h3 := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
      omega
    simp only [← hR]
    rw [← Finset.sum_image (f := R) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u hu _ =>
      (hR0 u (A.mem_onLine.1 hu).1).1.le
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    exact A.mem_onLine.2 ⟨A.mem_vertices.2 (S.P i j).2, (hmem _ _).1 ⟨j, rfl⟩⟩
  have h1 : n * π / 2 ≤ ∑ v ∈ A.vertices, (A.mult v : ℝ) * R v := by
    rw [A.sum_mult_mul]
    calc (n : ℝ) * π / 2 = ∑ _i : Fin n, π / 2 := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => hline i
  have h2 : ∑ v ∈ A.vertices, areaFn (A.mult v) (R v) ≤ 2 * π := by
    have h3 := CurveSystem.sum_area_le hp
    simp only [hdeg, ← hR] at h3
    rw [A.sum_sphereVertices fun u => areaFn (A.mult u) (R u)] at h3
    linarith
  have mel : 3 ≤ ∑ v ∈ A.vertices, (3 - (A.mult v : ℝ)) := by
    have h3 : (2 : ℝ) * ∑ v, (S.deg v : ℝ) + 12 ≤ 6 * (Fintype.card A.sphereVertices : ℝ) := by
      exact_mod_cast CurveSystem.sum_deg_le hp
    have h4 := A.sum_sphereVertices fun _ => 1
    have h5 := A.sum_sphereVertices fun u => (A.mult u : ℝ)
    simp only [hdeg] at h3
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h4
    rw [h4, h5] at h3
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h3 ⊢
    linarith
  exact ⟨⟨R, hR0, h1, h2⟩, A.exists_long_of_radii hn h mel
    (fun v hv => ⟨(hR0 v hv).1.le, (hR0 v hv).2.le⟩) h1 h2⟩

end PseudolineNOver3LowerBou
