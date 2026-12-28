/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Vertex radii for pseudoline arrangements, and a pseudoline with more than 0.321n + 1 vertices

For every arrangement of `n ≥ 3` pseudolines, not all through one point, there are radii
`R_v ∈ (0, π/2)` with `∑ r_v R_v ≥ nπ/2` and `∑ A_{r_v}(R_v) ≤ 2π`, and some pseudoline contains
more than `0.321n + 1` vertices. The one cited result, the edge-tangent polyhedron theorem, is the
explicit hypothesis `EdgeTangentPolyhedronTheorem`.
-/

@[expose] public section

namespace PseudolineNOver3LowerBou

open Real

/-! ## The real projective plane -/

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of Euclidean three-space. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-- Two points of the unit sphere are equal or antipodal. -/
def SameOrAntipodal (x y : S2) : Prop := x = y ∨ x = -y

/-- The real projective plane: the unit sphere with antipodal points identified, carrying the
quotient topology. -/
abbrev RP2 : Type := Quot SameOrAntipodal

/-- The double cover from the unit sphere to the projective plane. -/
def toRP2 (x : S2) : RP2 := Quot.mk SameOrAntipodal x

/-- The points of the projective plane given by the unit vectors in a linear subspace `W` of
three-space. When `W` has dimension two, this is a straight line. -/
def projLine (W : Submodule ℝ E3) : Set RP2 := toRP2 '' {x : S2 | (x : E3) ∈ W}

/-! ## Pseudolines and arrangements -/

/-- A simple closed curve: the image of the circle under an injective continuous map. -/
def IsSimpleClosedCurve (L : Set RP2) : Prop :=
  ∃ γ : Circle → RP2, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = L

/-- A pseudoline: a simple closed curve in the projective plane whose complement is connected. -/
def IsPseudoline (L : Set RP2) : Prop := IsSimpleClosedCurve L ∧ IsConnected Lᶜ

/-- The curves `L` and `L'` cross at `p`: some local chart of the projective plane, defined on an
open neighbourhood of `p`, sends `p` to the origin of `ℝ × ℝ`, sends `L` to the first coordinate
axis and sends `L'` to the second coordinate axis. -/
def CrossAt (L L' : Set RP2) (p : RP2) : Prop :=
  ∃ e : OpenPartialHomeomorph RP2 (ℝ × ℝ), p ∈ e.source ∧ e p = (0, 0) ∧
    ∀ x ∈ e.source, (x ∈ L ↔ (e x).2 = 0) ∧ (x ∈ L' ↔ (e x).1 = 0)

/-- An arrangement of `n` pseudolines: `n` distinct pseudolines such that every two of them meet
in exactly one point and cross there. The curves need not be straight, or equivalent to straight
lines. -/
structure PseudolineArrangement (n : ℕ) where
  /-- The pseudolines. -/
  curve : Fin n → Set RP2
  /-- Every member is a pseudoline. -/
  isPseudoline : ∀ i, IsPseudoline (curve i)
  /-- The members are distinct. -/
  injective : Function.Injective curve
  /-- Two different members meet in exactly one point and cross there. -/
  cross : ∀ i j, i ≠ j → ∃ p, curve i ∩ curve j = {p} ∧ CrossAt (curve i) (curve j) p

namespace PseudolineArrangement

variable {n : ℕ}

/-- All the pseudolines pass through one point. -/
def IsPencil (A : PseudolineArrangement n) : Prop := ∃ p, ∀ i, p ∈ A.curve i

/-- The vertices: the points lying on at least two of the pseudolines. -/
def vertexSet (A : PseudolineArrangement n) : Set RP2 :=
  {p | ∃ i j, i ≠ j ∧ p ∈ A.curve i ∧ p ∈ A.curve j}

/-- There are finitely many vertices, because two pseudolines share one point. -/
theorem finite_vertexSet (A : PseudolineArrangement n) : A.vertexSet.Finite :=
  (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    Set.Subsingleton.finite (s := {p | i ≠ j ∧ p ∈ A.curve i ∧ p ∈ A.curve j})
      fun _ hx _ hy => (A.cross i j hx.1).elim fun _ hq =>
        (Set.mem_singleton_iff.1 (hq.1.subset hx.2)).trans
          (Set.mem_singleton_iff.1 (hq.1.subset hy.2)).symm).subset
    fun _ hp => hp.elim fun i hi => hi.elim fun j hj =>
      Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, hj⟩⟩

/-- The finite set of all vertices. -/
noncomputable def vertices (A : PseudolineArrangement n) : Finset RP2 :=
  A.finite_vertexSet.toFinset

/-- The multiplicity `r_v` of a point `v`: the number of pseudolines through it. -/
noncomputable def mult (A : PseudolineArrangement n) (v : RP2) : ℕ := {i | v ∈ A.curve i}.ncard

/-- The number of vertices lying on the `i`-th pseudoline. -/
noncomputable def vertsOn (A : PseudolineArrangement n) (i : Fin n) : ℕ :=
  (A.vertexSet ∩ A.curve i).ncard

end PseudolineArrangement

/-! ## The area function -/

/-- `A_r(R) = 4r(π/(2r) − arcsin(cos R · sin(π/(2r))))`. -/
noncomputable def areaFn (r : ℕ) (R : ℝ) : ℝ :=
  4 * r * (π / (2 * r) - arcsin (cos R * sin (π / (2 * r))))

/-- The angle at `a` between the great-circle arcs from `a` to `b` and from `a` to `c`: the angle
between the components of `b` and `c` orthogonal to the unit vector `a`. -/
noncomputable def sphAngle (a b c : S2) : ℝ :=
  InnerProductGeometry.angle ((b : E3) - inner ℝ (a : E3) (b : E3) • (a : E3))
    ((c : E3) - inner ℝ (a : E3) (c : E3) • (a : E3))

/-- The spherical triangle with corners `a`, `b`, `c`: the points of the unit sphere that are
nonnegative combinations of `a`, `b` and `c`. -/
def sphTriangle (a b c : S2) : Set S2 :=
  {x | ∃ s t u : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ u ∧ (x : E3) = s • (a : E3) + t • (b : E3) + u • (c : E3)}

/-- Surface area on the unit sphere (the whole sphere has area `4π`). -/
noncomputable def sphArea (T : Set S2) : ℝ :=
  (MeasureTheory.volume : MeasureTheory.Measure E3).toSphere.real T

/-! ## Planar graphs and edge-tangent polyhedra -/

/-- A simple graph is 3-connected: it is finite, has at least four vertices and stays connected when
at most two vertices are removed. -/
def IsThreeConnected {V : Type} (G : SimpleGraph V) : Prop :=
  4 ≤ Nat.card V ∧ ∀ S : Finset V, S.card ≤ 2 → (G.induce {v | v ∉ S}).Connected

/-- `T` is a simple arc on the sphere with ends `x` and `y`. -/
def IsArcBetween (T : Set S2) (x y : S2) : Prop :=
  ∃ γ : unitInterval → S2, Continuous γ ∧ Function.Injective γ ∧ γ 0 = x ∧ γ 1 = y ∧ Set.range γ = T

/-- The points `pos v` and the arcs `arc e` draw the graph `G` on the sphere: different vertices
are different points, the arc of an edge joins its two ends, it contains no other vertex, and the
arcs of two different edges meet only at a common end. -/
structure IsSphereDrawing {V : Type} (G : SimpleGraph V) (pos : V → S2) (arc : Sym2 V → Set S2) :
    Prop where
  /-- Different vertices are different points. -/
  injective : Function.Injective pos
  /-- The arc of an edge joins its two ends. -/
  joins : ∀ v w, G.Adj v w → IsArcBetween (arc s(v, w)) (pos v) (pos w)
  /-- The arc of an edge contains no vertex other than its two ends. -/
  avoids : ∀ e ∈ G.edgeSet, ∀ u, pos u ∈ arc e → u ∈ e
  /-- The arcs of two different edges meet only at a common end. -/
  disjoint : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f → ∀ x ∈ arc e ∩ arc f,
    ∃ u, u ∈ e ∧ u ∈ f ∧ x = pos u

/-- A planar graph: a graph that can be drawn on the sphere without crossings. -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (pos : V → S2) (arc : Sym2 V → Set S2), IsSphereDrawing G pos arc

/-- For a finite `V`: the points `p v` are the vertices of a convex polyhedron in three-space whose
graph is `G` and all of whose edges are tangent to the unit sphere. For any `V`, the conditions are
about the convex hull of the points `p v`, its extreme points and its exposed segments. -/
structure IsEdgeTangentPolyhedron {V : Type} (G : SimpleGraph V) (p : V → E3) : Prop where
  /-- Different vertices of `G` are different points. -/
  injective : Function.Injective p
  /-- The polyhedron, the convex hull of the points `p v`, is three-dimensional. -/
  solid : (interior (convexHull ℝ (Set.range p))).Nonempty
  /-- The vertices of the polyhedron are exactly the points `p v`. -/
  extremePoints_eq : (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p
  /-- The edges of the polyhedron, its one-dimensional faces, are exactly the segments between
  adjacent vertices of `G`. -/
  adj_iff : ∀ v w, v ≠ w →
    (G.Adj v w ↔ IsExposed ℝ (convexHull ℝ (Set.range p)) (segment ℝ (p v) (p w)))
  /-- Every edge touches the unit sphere at a point `t`, where it is perpendicular to the radius. -/
  tangent : ∀ v w, G.Adj v w →
    ∃ t ∈ segment ℝ (p v) (p w), ‖t‖ = 1 ∧ inner ℝ t (p w - p v) = 0

/-- Some projective transformation that preserves the unit sphere takes the point `p v` to `p' v`
for every `v`, and sends no point of the convex hull of the points `p v` to infinity. In
homogeneous coordinates `(x, t)` it is a linear automorphism `Λ` preserving the quadratic form
`‖x‖² − t²`, and the factors `c v` are positive. -/
def SphereProjectivelyEquivalent {V : Type} (p p' : V → E3) : Prop :=
  ∃ Λ : (E3 × ℝ) ≃ₗ[ℝ] (E3 × ℝ),
    (∀ z, ‖(Λ z).1‖ ^ 2 - (Λ z).2 ^ 2 = ‖z.1‖ ^ 2 - z.2 ^ 2) ∧
      ∃ c : V → ℝ, ∀ v, 0 < c v ∧ Λ (p v, 1) = c v • (p' v, 1)

/-- **The edge-tangent polyhedron theorem** (Koebe, Andreev, Thurston, Brightwell–Scheinerman,
Schramm), a published theorem that Mathlib does not contain. Every finite simple 3-connected planar
graph is the graph of a convex polyhedron with all edges tangent to the unit sphere, and any two
such polyhedra with the same labelled graph differ by a projective transformation that preserves the
sphere and does not send a point of the polyhedron to infinity. -/
def EdgeTangentPolyhedronTheorem : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsThreeConnected G → IsPlanar G →
    (∃ p : V → E3, IsEdgeTangentPolyhedron G p) ∧
      ∀ p p' : V → E3, IsEdgeTangentPolyhedron G p → IsEdgeTangentPolyhedron G p' →
        SphereProjectivelyEquivalent p p'

/-! ## The compared theorems -/

/-- An arrangement of `n` pseudolines, for any `n`, has finitely many vertices, every vertex has
multiplicity at least two, and `∑ r_v (r_v - 1) = n (n - 1)`. -/
theorem vertex_count {n : ℕ} (A : PseudolineArrangement n) :
    A.vertexSet.Finite ∧ (∀ v ∈ A.vertices, 2 ≤ A.mult v) ∧
      ∑ v ∈ A.vertices, (A.mult v : ℤ) * ((A.mult v : ℤ) - 1) = (n : ℤ) * ((n : ℤ) - 1) := by
  sorry

/-- For an integer `r ≥ 2` the function `A_r` is strictly increasing on `[0, π/2]`, with
`A_r(0) = 0` and `A_r(π/2) = 2π`. -/
theorem areaFn_increasing (r : ℕ) (hr : 2 ≤ r) :
    areaFn r 0 = 0 ∧ areaFn r (π / 2) = 2 * π ∧ StrictMonoOn (areaFn r) (Set.Icc 0 (π / 2)) := by
  sorry

/-- For `r ≥ 2` and `0 < R ≤ π/2` there are right spherical triangles with a leg `ab` of length
`R`, the angle `π/(2r)` at `a` between that leg and the hypotenuse `ac`, and the right angle at
`b`. The number `A_r(R)` is `4r` times the area of any such triangle. -/
theorem areaFn_eq_right_triangles (r : ℕ) (hr : 2 ≤ r) (R : ℝ) (hR : 0 < R) (hR' : R ≤ π / 2) :
    (∃ a b c : S2, InnerProductGeometry.angle (a : E3) (b : E3) = R ∧
      sphAngle a b c = π / (2 * r) ∧ sphAngle b a c = π / 2) ∧
    ∀ a b c : S2, InnerProductGeometry.angle (a : E3) (b : E3) = R →
      sphAngle a b c = π / (2 * r) → sphAngle b a c = π / 2 →
        areaFn r R = 4 * r * sphArea (sphTriangle a b c) := by
  sorry

/-- Straight lines are a special case: any `n` distinct projective lines, for any `n`, are the
curves of an arrangement of `n` pseudolines. -/
theorem exists_line_arrangement (n : ℕ) (W : Fin n → Submodule ℝ E3)
    (hW : ∀ i, Module.finrank ℝ (W i) = 2) (hinj : Function.Injective W) :
    ∃ A : PseudolineArrangement n, ∀ i, A.curve i = projLine (W i) := by
  sorry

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
  sorry

end PseudolineNOver3LowerBou
