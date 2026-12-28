# Formalization Status (`PseudolineNOver3LowerBou`)

**Remaining barriers: 0 of 5 compared theorems. External hypotheses: 1.**

All five compared theorems are proved in the library. The only axioms of these proofs are `propext`,
`Classical.choice` and `Quot.sound`, there is no `sorry` outside `Challenge.lean`, and there is no
`native_decide`.

| # | Compared theorem | Status | Module |
|---|---|---|---|
| 1 | `vertex_count` | proved (unconditional) | `Count` |
| 2 | `areaFn_increasing` | proved (unconditional) | `AreaFn` |
| 3 | `areaFn_eq_right_triangles` | proved (unconditional) | `RightTri` |
| 4 | `exists_line_arrangement` | proved (unconditional) | `Lines` |
| 5 | `radii_and_long_pseudoline` | proved from the published theorem `EdgeTangentPolyhedronTheorem` | `Main` |

## The external hypothesis `EdgeTangentPolyhedronTheorem`

*Every finite simple 3-connected planar graph is the graph of a convex polyhedron with all edges tangent
to the unit sphere, and any two such polyhedra with the same labelled graph differ by a projective
transformation that preserves the sphere and sends no point of the polyhedron to infinity.* Steinitz and Whitney identify the combinatorial type from the graph.
For combinatorial types the result is Theorem 1 in Springborn, *A unique representation of polyhedral types. Centering via Möbius transformations*
(Mathematische Zeitschrift 249, 2005), attributed there to Koebe, Andreev, Thurston, Brightwell and
Scheinerman, and Schramm. For 3-connected planar graphs it is in Brightwell and Scheinerman,
*Representations of planar graphs* (SIAM Journal on Discrete Mathematics 6, 1993). The uniqueness for
labelled graphs is that of the pattern with one circle for each vertex and each face, Theorem 1 in
Bobenko and Springborn, *[Variational principles for circle patterns and Koebe's theorem](https://arxiv.org/abs/math/0203250)*
(Transactions of the American Mathematical Society 356, 2004). The main theorem needs the labels: it
compares a polyhedron with itself after the vertices are exchanged by the antipodal symmetry.

- **Why it is not proved here.** The known proofs construct a circle packing for the graph and its dual
  and prove that it is rigid. Mathlib has no circle packing theorem, and it has no theory of planar
  graphs and their dual graphs to start from.
- **What it is used for.** Part (a) and part (b) of theorem 5 both need the polyhedron. The hypothesis
  is used once, in `CurveSystem.exists_symmetric_polyhedron` in `Main.lean`: existence gives a
  polyhedron for the lifted arrangement, and uniqueness gives its symmetry.
- **What does not depend on it.** Theorems 1 to 4, the 3-connected planar graph of the lift
  of a nonpencil arrangement of `n ≥ 3` projective pseudolines, the bound `3V - 6` for the number of edges of a convex polyhedron, all area
  computations, and the step to the long pseudoline from radii with the two sums of part (a) and the
  inequality `∑ (3 - r_v) ≥ 3`. In theorem 5 the polyhedron supplies the radii and this inequality.
- **What would remove it.** A proof of the circle packing theorem for a 3-connected planar graph and its
  dual, with uniqueness, in Lean.

No other result from the literature is assumed.

## Shared formal proofs

- Tyler B. Hughes, *[Exact Maximum Three-Vertex Line Cover in Pseudoline Arrangements with Bounded Vertices per Line](https://doi.org/10.5281/zenodo.25615313)*, Zenodo (2026). The two formalizations share the proof for straight lines in `Lines.lean` and the lifting arguments in `LogLift.lean` and `Lift.lean`. The proof here does not use the three-vertex cover theorem.

## Prior work on pseudolines

These results are earlier work on the same question. The Lean proof assumes none of them.

- Leah Wrenn Berman, *[Symmetric Simplicial Pseudoline Arrangements](https://doi.org/10.37236/737)*, Electronic Journal of Combinatorics 15 (2008), R13. We read the abstract, Section 4.2.2 and Figure 11. Berman gives the two-beam construction. Lund, Purdy and Smith use her wedge and count 18j + 7 pseudolines with at most 8j + 2 vertices on each for every integer j ≥ 1. Their count gives the upper comparison 4/9.
- Ben D. Lund, George B. Purdy, Justin W. Smith, *[A Pseudoline Counterexample to the Strong Dirac
  Conjecture](https://arxiv.org/abs/1202.3110)*, Electronic Journal of Combinatorics (2014). Theorem 2:
  some pseudoline of `n` pseudolines that do not all pass through one point has at least `cn` vertices,
  for an unspecified constant `c > 0`. Theorem 3: `18j + 7` pseudolines with at most `8j + 2` vertices on
  each. Problem 1 asks for the best constant.
- Adrian Dumitrescu, *[The Dirac–Goodman–Pollack Conjecture](https://arxiv.org/abs/2204.06101)*, Discrete
  & Computational Geometry 72 (2024), 728–742. Theorem 8: some pseudoline has at least `n/845` vertices for
  large `n`, again if the pseudolines do not all pass through one point.

## The crossing comparison

For a nonpencil arrangement of n ≥ 104 pseudolines, Proposition 4 of the paper
gives a pseudoline with more than n/9 vertices. Its written proof uses two bounds.

- Aaron Büngener and Michael Kaufmann, *[Improving the Crossing Lemma by Characterizing Dense 2-Planar and 3-Planar Graphs](https://arxiv.org/abs/2409.01733)*, Theorem 6(b). For a simple graph with x > 2 vertices and m edges the crossing number is at least 5m − (203/9)(x − 2). The paper uses this bound only in the written comparison.
- Eberhard Melchior, *[Über Vielseite der projektiven Ebene](https://zbmath.org/0025.09105)* (1941). Only reviews of the original were read. Igor Shnurnikov gives the pseudoline form in [equation (1) on page 6 of his 2012 preprint](https://arxiv.org/pdf/1203.1296#page=6). For a nonpencil arrangement, the sum of 3 − rᵥ over the vertices is at least 3. Step 5, fact (2) of the written proof derives it by counting edges in the lifted graph. In `Main.lean` the corresponding bound follows from the edge count for the polyhedron.

The edge-tangent polyhedron theorem (P) remains the sole external premise of the Lean proof.
