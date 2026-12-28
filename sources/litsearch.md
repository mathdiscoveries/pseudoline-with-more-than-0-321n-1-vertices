# Search log

> This package omits the external script described here.

Claim: Vertex radii for pseudoline arrangements and a pseudoline with more than 0.321n+1 vertices
Role: novelty.
Written with the external script (the literature-search skill).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-23T08:04:33Z | hexagon |  |  | pseudoline arrangements Dirac conjecture | 0 | 0 | records/20261223T080433Z-hexagon-pseudoline-arrangements-dirac-conjecture.json |
| 2026-12-23T08:04:46Z | datacite |  |  | Lund AND (conjecture OR pseudoline) | 36 | 10 | records/20261223T080446Z-datacite-lund-and-conjecture-or-pseudoline.json |
| 2026-12-23T08:04:58Z | oeis |  |  | pseudoline arrangements | 10+ | 10 | records/20261223T080458Z-oeis-pseudoline-arrangements.json |
| 2026-12-23T08:05:07Z | scholar |  | novelty | rank three oriented matroids rank two flats weak Dirac conjecture |  | 10 | records/20261223T080506Z-scholar-rank-three-oriented-matroids-rank-two-fl.json |
| 2026-12-23T08:05:21Z | core |  | novelty | separable resource allocation spherical area incidence matrix pseudolines | 14829933 | 10 | records/20261223T080520Z-core-separable-resource-allocation-spherical.json |
| 2026-12-23T08:06:20Z | hexagon |  |  | near-pencil pseudoline arrangements vertices | 1 | 1 | records/20261223T080620Z-hexagon-near-pencil-pseudoline-arrangements-vert.json |
| 2026-12-23T08:06:37Z | hexagon |  |  | straight lines weak Dirac conjecture Han | 0 | 0 | records/20261223T080637Z-hexagon-straight-lines-weak-dirac-conjecture-han.json |
| 2026-12-23T08:06:49Z | oeis |  |  | simple arrangements of pseudolines | 10+ | 10 | records/20261223T080649Z-oeis-simple-arrangements-of-pseudolines.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | web | https://arxiv.org/pdf/2204.06101 | A. Dumitrescu, The Dirac–Goodman–Pollack Conjecture, Discrete & Computational Geometry 72 (2024), 728–742, doi:10.1007/s00454-023-00487-z, arXiv:2204.06101 | relative | Theorem 8. Dumitrescu gives “one may take c = 1/845 for large n” for nontrivial pseudolines, weaker in constant and range and without the radius budgets. Theorem 2 also gives exactly n connecting lines for the near-pencil dual configuration. |
| C2 | web | https://arxiv.org/pdf/1202.3110 | B. Lund, G. B. Purdy, J. W. Smith, A Pseudoline Counterexample to the Strong Dirac Conjecture, Electronic Journal of Combinatorics (2014), arXiv:1202.3110 | relative | Theorems 2 and 3. Lund, Purdy and Smith give r(L)=Ω(n) and examples on 18j+7 pseudolines with “no pseudoline is incident to more than 8j + 2 vertices” for j≥1. This ceiling exceeds the proposed threshold even at j=1 and grows faster. Neither result supplies the claimed constant or radii. |
| C3 | web | https://arxiv.org/pdf/math/0401005 | B. A. Springborn, A unique representation of polyhedral types. Centering via Möbius transformations, Mathematische Zeitschrift 249 (2005), 513–517, arXiv:math/0401005 | relative | Theorem 2. Springborn gives a unique centered convex polyhedron up to isometry with “edges tangent to the unit sphere” for each combinatorial type. Tangency and centering give no stated length or area bound for tracks through arrangement vertices. |
| C4 | web | https://epubs.siam.org/doi/abs/10.1137/0406017 | G. R. Brightwell, E. R. Scheinerman, Representations of planar graphs, SIAM Journal on Discrete Mathematics 6 (1993), 214–229 | relative | Brightwell and Scheinerman (abstract only) represent every 3-connected planar graph with circles where “the vertex-circles cross the face-circles at right angles”, with no arrangement radius sums or line degree guarantee stated. |
| C5 | web | https://scispace.com/pdf/how-to-cage-an-egg-1kun69hec9.pdf | O. Schramm, How to cage an egg, Inventiones Mathematicae 107 (1992), 543–560 | relative | Theorem 1.1. Schramm gives a combinatorially equivalent polyhedron “which midscribes K” for a smooth strictly convex body K. Taking the sphere gives edge tangency without the two arrangement budgets or a vertex count per curve. |
| C6 | web | https://arxiv.org/pdf/1203.1296 | I. N. Shnurnikov, A t_k Inequality for Arrangements of Pseudolines, Discrete & Computational Geometry 55(2) (2016), 284–295, doi:10.1007/s00454-015-9744-4, arXiv:1203.1296 | relative | Shnurnikov’s published article (abstract only, https://doi.org/10.1007/s00454-015-9744-4) gives t₂+1.5t₃≥8+Σ(k≥4)(2k−7.5)t_k where “no more than n−3 pseudolines intersect at one point”, excluding near-pencils and bounding multiplicity counts rather than the two budgets or maximum degree. The linked full preprint under a different title also states the restriction on p. 1. |
| C7 | web | https://arxiv.org/pdf/1701.06266 | Z. Han, A Note on Weak Dirac Conjecture, Electronic Journal of Combinatorics (2017), arXiv:1701.06266 | relative | Theorem 9. Han gives at least ⌈n/3⌉+1 spanned lines through a point of a noncollinear planar set. Projective duality proves (b) for straight lines only and gives no radii. |
| C8 | web | https://arxiv.org/pdf/1802.08015 | F. de Zeeuw, Spanned lines and Langer's inequality, arXiv:1802.08015 | relative | Corollary 1.2. De Zeeuw gives “at least (n + 3)/3 lines spanned by P” through some point of a noncollinear complex planar set. Duality includes real lines, with no transfer to all topological arrangements or to (a). |
| C9 | web | https://arxiv.org/pdf/1607.08398 | A new progress on Weak Dirac conjecture, arXiv:1607.08398 | relative | Main theorem 1. Pham and Phi give n/26+2 for noncollinear Euclidean points. Duality requires straight lines and the slope is smaller, with no radius statement. |
| C10 | web | https://www.combinatorics.org/v21i2p12 | M. S. Payne, D. R. Wood, Progress on Dirac's conjecture, Zbl 1297.52005 | relative | Payne and Wood (abstract only) state “We prove this result with c′=37” for n/c′ spanned lines through one point in a noncollinear planar set, a weaker slope restricted to straight-line duals with no stated radius guarantee. |
| C11 | web | https://page.math.tu-berlin.de/~felsner/Paper/pseudol.pdf | S. Felsner, J. E. Goodman, Pseudoline Arrangements, Handbook of Discrete and Computational Geometry, chapter 5 | relative | Theorem 5.1.4 and §5.2 glossary. Felsner and Goodman give “Every arrangement of pseudolines is isomorphic to a wiring diagram.” Grouped switches encode coincident crossings without a quantitative minimum number of groups on one wire or spherical cost estimate. |
| C12 | web | https://zbmath.org/0025.09105 | E. Melchior, Über Vielseite der projektiven Ebene, Deutsche Mathematik 5 (1941), 461–475 | relative | Melchior (abstract only, Kneser’s JFM 67.0733.04 abstract alongside Zbl 0025.09105) studies “(reellen) Geraden in der projektiven Ebene” and after preliminaries restricts to arrangements dividing the plane “in lauter Dreiecke”, so the reported classification does not give either assertion for arbitrary pseudolines. |
| C13 | web | https://arxiv.org/pdf/1910.05388 | Levi's extension lemma, Theorem 1.1 of arXiv:1910.05388 | relative | Theorem 1.1. Levi permits extending the arrangement through two points “not lying on the same pseudoline”. An extra curve through prescribed points does not bound vertices on an existing member or allocate radii. |
| C14 | web | https://arxiv.org/pdf/2411.09573 | de Borbon, Panov, Conjecture 7.42 of arXiv:2411.09573 | relative | Conjecture 7.42. De Borbon and Panov propose that Q is “non-positive on the semistable cone” for essential pseudoline matroids with interior equality forcing stretchability. The general extension is conjectural and gives no proved radius assignment or degree bound here. |
| C15 | web | https://arxiv.org/pdf/2409.01733 | Büngener, Kaufmann, Theorem 6(b) of arXiv:2409.01733 | relative | Theorem 6(b). Büngener and Kaufmann give cr(G)≥5m−203(n−2)/9 for graphs with n>2 vertices and m edges. Graph vertices are not the n curves, and the crossing bound alone gives neither arrangement assertion. |
| C16 | web | https://arxiv.org/pdf/1809.09362 | Geis, Lemma 2 of arXiv:1809.09362 | relative | Lemma 2(a,b). Geis gives at most one double point per chamber closure and 4t₂≤f₂ for simplicial pseudoline arrangements. Triangular chambers are an extra hypothesis and this controls faces rather than maximum line degree or radii. |
| C17 | hexagon | https://hexagonmath.org/abs/2611.00188v3 | Michel Hua, A bigon-free dichotomy for pseudoline arrangements, after a note of Grothendieck | relative | Hua (abstract only) says for n≥6 “near-pencils are the only arrangements” avoiding three specified configurations. This classification states neither degree nor radius budgets. |
| C18 | web | https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=ucin1352402504&disposition=inline | Problems and Results in Discrete and Computational Geometry | relative | Theorem 1.2.2. The Cincinnati dissertation gives r*(n)=Ω(n) for weak Dirac, leaving the required explicit slope, additive term and spherical allocation unspecified in that passage. |
| C19 | web | https://arxiv.org/abs/2601.20574 | On Triangles in Colored Pseudoline Arrangements | irrelevant | On Triangles in Colored Pseudoline Arrangements (abstract only) guarantees “a two-colored triangle or quadrangle” for nontrivial two-colorings, a face condition without either quantitative assertion. |

## Unavailable

## Not searched

- export.arxiv.org API omitted during cooldown ending 2026-12-23T08:43:38Z. Used arXiv web fallback.
- Melchior full article unavailable. Read the two contemporary abstracting journal accounts at C12, including Kneser’s JFM abstract. Neither is an author abstract.
- Unindexed seminar notes and print-only literature not searched. Brightwell–Scheinerman, Payne–Wood and Shnurnikov journal version compared at abstract level.

<!-- every source not reached: books in print, paywalled sources, sites that refused -->

## Restatements

A. For every simple rank-three oriented matroid on n≥3 elements represented by the given projective pseudolines (rank excludes pencils), some element lies in >0.321n+1 rank-two flats. Flats F are vertices and sizes r are multiplicities. Assign each flat a radius in (0,π/2) with ΣrR ≥ nπ/2 and ΣA_r(R) ≤ 2π using the given spherical cost.
B. In separable resource allocation, for every nonpencil projective arrangement incidence matrix (n≥3 rows for curves, one column per vertex of sum r), some row sum exceeds 0.321n+1 and positive allocations x<rπ/2 per column can total ≥ nπ/2 with total cost ≤2π at cost 4r(π/(2r)−arcsin(cos(x/r)sin(π/(2r)))) per column, x=rR. General matrix extensions are search leads only.

A. Scholar query `rank three oriented matroids rank two flats weak Dirac conjecture` returned ten records including C18. Average hyperplane size for real-representable matroids does not address all oriented matroids. C14 states the proposed extension as a conjecture.
B. CORE query `separable resource allocation spherical area incidence matrix pseudolines` returned ten records, including allocation algorithms and radio networks. No returned statement certified this cost budget on the arrangement class.

## arXiv (web search fallback)

| time_utc | query | returned | outcome |
|---|---|---|---|
| 2026-12-23T08:10:47Z | site:arxiv.org pseudoline weak Dirac conjecture 0.321 vertices | 7 | ok |
| 2026-12-23T08:10:49Z | site:arxiv.org pseudoline arrangements spherical radii Dirac circle packing | 8 | ok |
| 2026-12-23T08:10:50Z | site:arxiv.org near-pencil pseudoline arrangements vertices | 8 | ok |
| 2026-12-23T08:10:51Z | site:arxiv.org straight lines weak Dirac conjecture Han | 10 | ok |
| 2026-12-23T08:10:52Z | site:arxiv.org simple arrangements of pseudolines vertices per pseudoline | 9 | ok |

## Special cases

Only (b) has the following incidence comparisons. None of the cited special-case passages asserts (a). Each case uses n≥3 and excludes a full pencil.

- `straight lines weak Dirac conjecture Han` — agrees for (b). For straight lines, Han, arXiv:1701.06266, Theorem 9 (C7), applied to the noncollinear projective dual points in an affine chart avoiding infinity on that finite set, gives at least ⌈n/3⌉+1 distinct vertices on one member, strictly above 0.321n+1 even at n=3.
- `near-pencil pseudoline arrangements vertices` — agrees for (b) by specialization. For a near-pencil, Dumitrescu, arXiv:2204.06101, Theorem 2 (C1), gives exactly n connecting lines in the straight dual, one through the n−1 collinear points and n−1 through the remaining point, hence the transversal has n−1 vertices, exceeding 0.321n+1 from n=3 onward. The same incidence pattern holds for curved members since two coincident transversal crossings would force a full pencil. C17 only classifies avoidance for n≥6.
- `simple arrangements of pseudolines` — agrees for (b) by specialization. For simple arrangements of pseudolines, Felsner and Goodman, Handbook chapter 5, Theorem 5.1.4 (C11) and the local sequence definition give n−1 entries per wire since each other wire crosses once and no entries are grouped, exceeding 0.321n+1 for every n≥3. The OEIS counts themselves enumerate types, not degrees.

## Access limitation

C12 uses the scope reported in the Zentralblatt and Jahrbuch abstracts only. For the multiplicity inequality separately see Shnurnikov (C6), p. 6, equation (1), https://arxiv.org/pdf/1203.1296#page=6. The reproduced bound t₂≥3+Σ(i≥4)(i−3)t_i counts ordinary vertices globally and states neither budget nor a maximum degree bound.
