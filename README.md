# Vertex radii for nonpencil arrangements of n ≥ 3 projective pseudolines and a pseudoline with more than 0.321n+1 vertices (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Take `n ≥ 3` pseudolines in the real projective plane, not all through one point. Every two of them
meet in exactly one point and cross there. A vertex is a point on at least two of them, and `r_v` is
the number of pseudolines through the vertex `v`. There are radii `R_v` in `(0, π/2)`, one for each
vertex, with

- `∑ r_v R_v ≥ nπ/2`, and
- `∑ A_{r_v}(R_v) ≤ 2π`, where `A_r(R) = 4r(π/(2r) − arcsin(cos R · sin(π/(2r))))`.

Some pseudoline contains more than `0.321n + 1` vertices.

Each pseudoline is a simple closed curve in the real projective plane with connected complement.
Nothing is assumed to be straight. This package states and proves the result in Lean 4 with Mathlib,
from one published theorem that Mathlib does not have.

## Scope and Verified Claims

`Challenge.lean` states **5** theorems for comparison and `Solution.lean` proves **5 of 5**.
`Challenge.lean` also proves `finite_vertexSet`, which its definitions need. Four of the five have no
hypothesis from the literature. The main theorem has one, `EdgeTangentPolyhedronTheorem`. There is no
`sorry` outside `Challenge.lean` and no `native_decide`. The only axioms of the proved theorems are
`propext`, `Classical.choice` and `Quot.sound`.

1. `PseudolineNOver3LowerBou.vertex_count`: every arrangement of `n` pseudolines, for any `n` and
   pencils included, has finitely many vertices, every vertex has multiplicity `r_v ≥ 2`, and
   `∑ r_v (r_v - 1) = n (n - 1)`.
2. `PseudolineNOver3LowerBou.areaFn_increasing`: for every integer `r ≥ 2`, `A_r(0) = 0`,
   `A_r(π/2) = 2π`, and `A_r` is strictly increasing on `[0, π/2]`.
3. `PseudolineNOver3LowerBou.areaFn_eq_right_triangles`: for every integer `r ≥ 2` and
   `0 < R ≤ π/2` there is a right spherical triangle with a leg of length `R` and the angle `π/(2r)`
   between that leg and the hypotenuse, and `A_r(R)` is `4r` times the area of any such triangle.
4. `PseudolineNOver3LowerBou.exists_line_arrangement`: any `n` distinct straight lines of the
   projective plane, for any `n`, are the curves of an arrangement of `n` pseudolines.
5. `PseudolineNOver3LowerBou.radii_and_long_pseudoline`: the main theorem. For `n ≥ 3` and every
   arrangement of `n` pseudolines, not all through one point, (a) there are `R_v` in `(0, π/2)` with
   `∑ r_v R_v ≥ nπ/2` and `∑ A_{r_v}(R_v) ≤ 2π`, and (b) some pseudoline contains more than
   `0.321n + 1` vertices. It assumes `EdgeTangentPolyhedronTheorem`: every finite simple 3-connected
   planar graph is the graph of a convex polyhedron with all edges tangent to the unit sphere, and two
   such polyhedra with the same labelled graph differ by a projective transformation that preserves
   the sphere and sends no point of the polyhedron to infinity.

## Layout

- `Challenge.lean`: the definitions and the five compared statements, on top of Mathlib only.
- `Solution.lean`: the same five statements, proved by the library.
- `PseudolineNOver3LowerBou/Defs.lean`: the definitions.
- `Count.lean`, `AreaFn.lean`, `RightTri.lean`, `Lines.lean`: theorems 1 to 4.
- `LogLift.lean`, `Lift.lean`: lifting a pseudoline to the sphere.
- `Graph.lean`, `Enumerate.lean`: the planar, 3-connected lift for a nonpencil arrangement with `n ≥ 3`.
- `Polytope.lean`, `Tangent.lean`: convex polyhedra, and polyhedra with edges tangent to the sphere.
- `Symmetric.lean`, `Radial.lean`, `Separate.lean`, `Antipodal.lean`: a polyhedron on which the
  antipodal map acts as `x ↦ -x`.
- `Euler.lean`: a convex polyhedron with `V` vertices has at most `3V - 6` edges.
- `SphereArea.lean`, `TriArea.lean`, `PolyArea.lean`: areas on the unit sphere.
- `Radii.lean`: the radii and their two sums.
- `Numerics.lean`, `Long.lean`: from the radii to the long pseudoline.
- `Main.lean`: the main theorem.
- `Sanity.lean`: for the definitions of the statement a test that holds and one that fails, and
  witnesses for the hypotheses. `EdgeTangentPolyhedronTheorem` is the exception: it has no witness,
  and its tests say what it implies and what it excludes for the complete graph on four vertices.
- `Verify.lean`: prints the axioms of the compared theorems and of each other declaration listed in it.
- `BARRIERS.md`: the status of each theorem and of the one external hypothesis.
- `sources/lean-proof.md`: the proof that Lean checks and how it differs from the written proof.

## Reading the supporting arguments

The external results in `sources/proof.md` also include Springborn’s centred existence theorem in Step 2, spherical excess and Jensen’s inequality in Step 4, and Young’s inequality in Step 8. In `Enumerate.lean`, a turn in the projective plane advances the index by `k` and takes a lifted arc to its antipode. A full circuit on the sphere takes `2k` steps. In `PolyArea.lean`, for `r ≥ 2` and `0 < R ≤ π/2`, fix a family of at most `2r` great circles at distance `R` from the pole. The area bound assumes that the region contains the intersection of **all** their open hemispheres on the pole side.

## Prior Work and Antecedents

For straight lines more is known: the results of Han and of de Zeeuw below give, by duality, a line
with at least `n/3 + 1` vertices. They do not cover pseudolines.

- Tyler B. Hughes, *[Exact Maximum Three-Vertex Line Cover in Pseudoline Arrangements with Bounded Vertices per Line](https://doi.org/10.5281/zenodo.25615313)*, Zenodo (2026). The two formalizations share the proof for straight lines in `Lines.lean`, which gives `exists_line_arrangement`, and the lifting arguments in `LogLift.lean` and `Lift.lean`, which `radii_and_long_pseudoline` uses. The proof here does not use the three-vertex cover theorem.
- Boris A. Springborn, *[A unique representation of polyhedral types. Centering via Möbius transformations](https://arxiv.org/abs/math/0401005)*, Mathematische Zeitschrift 249 (2005), 513–517, Theorems 1 and 2. Step 2 of the written proof of `radii_and_long_pseudoline` uses Theorem 2, the centred representation. Lean does not prove the centring. It gets the symmetry of the polyhedron by its own argument, `TangentGraph.exists_symmetric`. Theorem 1 concerns combinatorial types of polyhedra. To obtain the labelled formulation assumed in `EdgeTangentPolyhedronTheorem`, Steinitz and Whitney identify the type from the graph, and the marked circle pattern of Bobenko and Springborn gives uniqueness with the labels fixed.
- Alexander I. Bobenko, Boris A. Springborn, *[Variational principles for circle patterns and Koebe's theorem](https://arxiv.org/abs/math/0203250)*, Transactions of the American Mathematical Society 356 (2004), 659–689. Theorem 1: the pattern with one circle for each vertex and each face, unique up to Möbius transformations. This gives the uniqueness for labelled graphs in `EdgeTangentPolyhedronTheorem`. Step 2 of the written proof of `radii_and_long_pseudoline` uses it to compare a polyhedron with itself after the antipodal symmetry relabels its vertices.
- Graham R. Brightwell, Edward R. Scheinerman, *[Representations of planar graphs](https://epubs.siam.org/doi/abs/10.1137/0406017)*, SIAM Journal on Discrete Mathematics 6 (1993), 214–229. The edge-tangent polyhedron theorem for 3-connected planar graphs, as quoted in Springborn (2005), Theorem 1, which states it for combinatorial types of polyhedra. Step 2 of the written proof applies it to the graph of the lifted arrangement. Of the original only the abstract was read.
- Oded Schramm, *[How to cage an egg](https://scispace.com/pdf/how-to-cage-an-egg-1kun69hec9.pdf)*, Inventiones Mathematicae 107 (1992), 543–560. Theorem 1.1: a polyhedron of every combinatorial type with edges tangent to a given smooth strictly convex body. For the unit sphere this is the existence part of the theorem used in Step 2 of the written proof.
- Paul Koebe, *[Kontaktprobleme der konformen Abbildung](https://zbmath.org/0017.21701)*, Berichte über die Verhandlungen der Sächsischen Akademie der Wissenschaften zu Leipzig, Mathematisch-Physische Klasse 88 (1936), 141–164. The edge-tangent polyhedron theorem, as quoted in Springborn (2005), Theorem 1, which credits it to Koebe, Andreev, Thurston, Brightwell and Scheinerman, and Schramm. Step 2 of the written proof of `radii_and_long_pseudoline` applies it to the graph of the lifted arrangement. The original was not read and is cited from Springborn’s reference list.
- E. M. Andreev, *[On convex polyhedra in Lobačevskiĭ spaces](https://doi.org/10.1070/SM1970v010n03ABEH001677)*, Mathematics of the USSR, Sbornik 10 (1970), 413–440. The edge-tangent polyhedron theorem, as quoted in Springborn (2005), Theorem 1, which credits it to Koebe, Andreev, Thurston, Brightwell and Scheinerman, and Schramm. Step 2 of the written proof of `radii_and_long_pseudoline` applies it to the graph of the lifted arrangement. The original was not read and is cited from Springborn’s reference list.
- E. M. Andreev, *[On convex polyhedra of finite volume in Lobačevskiĭ space](https://doi.org/10.1070/SM1970v012n02ABEH000920)*, Mathematics of the USSR, Sbornik 12 (1970), 255–259. The edge-tangent polyhedron theorem, as quoted in Springborn (2005), Theorem 1, which credits it to Koebe, Andreev, Thurston, Brightwell and Scheinerman, and Schramm. Step 2 of the written proof of `radii_and_long_pseudoline` applies it to the graph of the lifted arrangement. The original was not read and is cited from Springborn’s reference list.
- William P. Thurston, *[The geometry and topology of three-manifolds](http://www.msri.org/publications/books/gt3m/)*, Electronic version 1.1 (2002). The edge-tangent polyhedron theorem, as quoted in Springborn (2005), Theorem 1, which credits it to Koebe, Andreev, Thurston, Brightwell and Scheinerman, and Schramm. Step 2 of the written proof of `radii_and_long_pseudoline` applies it to the graph of the lifted arrangement. The original was not read and is cited from Springborn’s reference list.
- József Beck, *[On the lattice property of the plane and some problems of Dirac, Motzkin and Erdős in combinatorial geometry](https://doi.org/10.1007/BF02579184)*, Combinatorica 3 (1983), 281–297. A linear lower bound for straight lines. Only the review Zbl 0533.52004 was read.
- Endre Szemerédi, William T. Trotter, *[Extremal problems in discrete geometry](https://doi.org/10.1007/BF02579194)*, Combinatorica 3 (1983), 381–392. A linear lower bound for straight lines.
- Adrian Langer, *[Logarithmic orbifold Euler numbers of surfaces with applications](https://arxiv.org/abs/math/0012180)*, Proceedings of the London Mathematical Society 86 (2003), 358–396, Proposition 11.3.1. The inequality for complex lines behind the bounds of Han and de Zeeuw.
- Matthew E. Kroeker, Ben Lund, *[Ordinary lines, point degrees, and matroid density](https://arxiv.org/abs/2610.21415)*, Theorem 1.3. The bound of de Zeeuw for complex point sets of every affine dimension d ≥ 2.
- Rutger Campbell, Matthew E. Kroeker, Ben Lund, *[Characterizing real-representable matroids with large average hyperplane-size](https://arxiv.org/abs/2410.05513)*. Section 2 (p. 9) notes that the theorem of Langer does not apply to orientable matroids (in particular, pseudoline arrangements).
- Piotr Pokora, *[Hirzebruch-type inequalities viewed as tools in combinatorics](https://arxiv.org/abs/1808.09167)*. A survey of inequalities for straight lines. Only the abstract was read.
- Valentin E. Brimkov, *[On Guarding Line Arrangements](https://arxiv.org/abs/2611.02046)*. Guards a set of straight lines by few points. The abstract mentions Dirac-type incidence results. Only the abstract was read.
- Rom Pinchasi, *[Crossing by lines all edges of a line arrangement](https://doi.org/10.1016/j.disc.2013.07.008)*, Discrete Mathematics 313 (2013). How many lines are needed to cross all edges, also for pseudolines. Only the abstract was read.
- Zeye Han, *[A Note on Weak Dirac Conjecture](https://arxiv.org/abs/1701.06266)*, Electronic Journal of Combinatorics (2017), Theorem 9. For n points of the plane, not all on one line, a point on at least ⌈n/3⌉ + 1 of the spanned lines. By duality this is stronger than 0.321n + 1 for straight lines. It does not cover pseudolines.
- Frank de Zeeuw, *[Spanned lines and Langer's inequality](https://arxiv.org/abs/1802.08015)*, Corollary 1.2. For n points of the complex plane, not all on one line, a point on at least (n + 3)/3 spanned lines. By duality it applies to straight lines and not to pseudolines.
- Adrian Dumitrescu, *[The Dirac–Goodman–Pollack Conjecture](https://arxiv.org/abs/2204.06101)*, Discrete & Computational Geometry 72 (2024), 728–742, Theorems 2 and 8. Theorem 8: in every arrangement that is not a pencil, a pseudoline with at least cn vertices, where one may take c = 1/845 for large n. Theorem 2, due to Erdős: n points not on one line span at least n lines, with equality only if n − 1 of them are on one line.
- Ben D. Lund, George B. Purdy, Justin W. Smith, *[A Pseudoline Counterexample to the Strong Dirac Conjecture](https://arxiv.org/abs/1202.3110)*, Electronic Journal of Combinatorics (2014), Theorems 2 and 3. In every arrangement that is not a pencil, a pseudoline with Ω(n) vertices, and arrangements of 18j + 7 pseudolines with at most 8j + 2 vertices on each.
- Leah Wrenn Berman, *[Symmetric Simplicial Pseudoline Arrangements](https://doi.org/10.37236/737)*, Electronic Journal of Combinatorics 15 (2008), R13. We read the abstract, Section 4.2.2 and Figure 11. Berman gives the two-beam construction. Lund, Purdy and Smith use her wedge and count 18j + 7 pseudolines with at most 8j + 2 vertices on each for every integer j ≥ 1. Their count gives the upper comparison 4/9.
- Igor Shnurnikov, *[On the number of regions and multiplicities of vertices in plane arrangements](https://arxiv.org/abs/1203.1296)*, Russian preprint, arXiv:1203.1296v1 (2012), page 6. Equation (1) states Melchior’s inequality for nonpencil arrangements of pseudolines. Step 5, fact (2) of the written proof derives it by counting the edges of the lifted graph, and Proposition 4 of the companion paper uses it in the crossing comparison. Shnurnikov’s own inequality (3), which assumes maximum multiplicity at most n − 3, is not used. For the 2016 article A t_k Inequality for Arrangements of Pseudolines (https://doi.org/10.1007/s00454-015-9744-4), we read only the abstract.
- Hoang-Ha Pham, Tien-Cuong Phi, *[A new progress on Weak Dirac conjecture](https://arxiv.org/abs/1607.08398)*, Main theorem 1. For n points of the plane, not all on one line, a point on at least n/26 spanned lines. The theorem prints n/26 + 2, which fails for n = 3.
- Michael S. Payne, David R. Wood, *[Progress on Dirac's conjecture](https://www.combinatorics.org/v21i2p12)*, Electronic Journal of Combinatorics 21(2) (2014), P2.12, arXiv:1207.3594. For n points of the plane, not all on one line, a point on at least n/37 spanned lines. Only the abstract was read.
- Justin W. Smith, *[Problems and Results in Discrete and Computational Geometry](http://rave.ohiolink.edu/etdc/view?acc_num=ucin1352402504)*, Doctoral dissertation, University of Cincinnati (2012). A linear lower bound for the weak Dirac problem, without a constant in that passage.
- Stefan Felsner, Jacob E. Goodman, *[Pseudoline arrangements](https://page.math.tu-berlin.de/~felsner/Paper/pseudol.pdf)*, Handbook of Discrete and Computational Geometry. A survey. Theorem 5.1.4: every arrangement of pseudolines is isomorphic to a wiring diagram. So in an arrangement of n pseudolines with no three through a point each has n − 1 vertices. The Lean proof does not use this.
- Eberhard Melchior, *[Über Vielseite der projektiven Ebene](https://zbmath.org/0025.09105)*, Deutsche Mathematik 5 (1941), 461–475. Melchior’s inequality, as quoted in Shnurnikov (2012), equation (1), on page 6 of the Russian preprint arXiv:1203.1296v1, is fact (2) in Step 5 of the written proof. That step derives it by counting the edges of the lifted graph. Only reviews of Melchior’s original paper were read.
- Marcus Schaefer, *[A Proof of Levi's Extension Lemma](https://arxiv.org/abs/1910.05388)*. An arrangement of pseudolines can be extended through two points that are not on one pseudoline.
- Martin de Borbon, Dmitri Panov, *[A Miyaoka–Yau inequality for hyperplane arrangements in CP^n](https://arxiv.org/abs/2411.09573)*, Conjecture 7.42. A conjectured inequality for pseudoline matroids.
- Aaron Büngener, Michael Kaufmann, *[Improving the Crossing Lemma by Characterizing Dense 2-Planar and 3-Planar Graphs](https://arxiv.org/abs/2409.01733)*, Theorem 6(b). The paper’s Proposition 4 uses this crossing bound together with Melchior’s inequality to obtain more than n/9 vertices on one pseudoline for n ≥ 104 in a nonpencil arrangement. The crossing bound is used only in the written comparison.
- David Geis, *[Combinatorics of free and simplicial line arrangements](https://arxiv.org/abs/1809.09362)*. Double points of simplicial pseudoline arrangements.
- Michel Hua, *[A bigon-free dichotomy for pseudoline arrangements, after a note of Grothendieck](https://hexagonmath.org/abs/2611.00188v3)*, Abstract. Arrangements that avoid three given configurations. Only the abstract was read.
- Yan Alves Radtke, Balázs Keszegh, Robert Lauff, *[On Triangles in Colored Pseudoline Arrangements](https://arxiv.org/abs/2601.20574)*, Abstract. Two-coloured triangles and quadrangles in coloured arrangements. Only the abstract was read.

## Verification

```sh
lake build PseudolineNOver3LowerBou PseudolineNOver3LowerBou.Sanity Solution
lake env lean PseudolineNOver3LowerBou/Verify.lean
```

Companion archive page:
https://mathdiscoveries.org/results/pseudoline-with-more-than-0-321n-1-vertices

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
