# Proof

> This package omits the external scripts described here. It includes `paper/compute.py`.

Notation is that of `target.md`. Throughout κ = 0.321, k_L is the number of vertices on the pseudoline L, M is the largest multiplicity, and t_r is the number of vertices of multiplicity r.

External theorems used: Euler's formula, the Schoenflies and Brouwer theorems, Whitney's theorem (the facial cycles of a 3-connected planar graph depend only on the graph), and the edge-tangent polyhedron theorem quoted in Step 2. We also use Springborn's centring theorem, which gives the existence of the centred realisation in Step 2 and is cited there without proof, and standard results such as spherical excess (the area formula for spherical triangles), Jensen's inequality and Young's inequality. The external script in the Mathdisc repository recomputes the numerical inequalities marked [A1]–[A9] and [B1] with outward-rounded intervals or exact rationals.

This is a separate account of the proof, written before the paper. Step 10 bounds T(h) by the linear function T̄(h) = 0.08873 + 0.045h. The paper bounds the same quantity for n ≥ 20 by the constant T = 0.0906 (its Lemma 13), and its program `paper/compute.py` uses that constant. So `paper/numbers.json` holds the numbers printed in the paper, not the polynomial coefficients marked [A9] below; those come from the external script.

## Part (a)

### Step 1. The lifted graph is simple and 3-connected

Every pseudoline L has k_L ≥ 2: if L had one vertex, every other pseudoline would cross L there and all would be concurrent.

Let S² → RP² be the double cover and τ its deck transformation, a fixed-point-free involution. A pseudoline has connected complement, so it is not contractible, and it lifts to one τ-invariant simple closed curve. The lifts of two pseudolines meet exactly in the two lifts of their common point. The lifted curves form a graph G drawn on S². A vertex v gives two vertices ṽ, τṽ of G, each of degree 2r_v ≥ 4. The lift of L is a cycle C_L with 2k_L ≥ 4 vertices. Going once along L from v leads from ṽ to τṽ through k_L edges.

*Simple.* A cycle with at least 4 vertices has no loops or repeated edges. Suppose edges of two different cycles C_L, C_{L'} have the same ends a, b. Then a, b both lie on C_L ∩ C_{L'}, so b = τa. But an edge of C_L from a to τa would give k_L = 1. So G is simple, and no edge joins a vertex to its τ-image.

*3-connected.* Remove a set S = {a, b} of two vertices (removing fewer is covered by the same argument).

Case b ≠ τa. At most one cycle C_0 contains both a and b, since two cycles share only a pair {x, τx}. Every other cycle loses at most one vertex, so it stays connected. Two of these other cycles share a pair {x, τx} ≠ S, so they still meet. Hence all the other cycles lie in one component. Every remaining vertex lies on at least two cycles, so on one different from C_0. So G − S is connected.

Case b = τa. A cycle contains a if and only if it contains τa. Since the pseudolines are not concurrent, some cycle D avoids S. Any two cycles avoiding S meet outside S, so all of them lie in one component. A cycle C through a and τa splits into two open arcs exchanged by τ. D meets C in a pair {x, τx} with x ∉ S, so D meets both arcs. So G − S is connected.

This argument is uniform: n = 3 (the octahedron) and n−1 pseudolines through one point (a bipyramid) need no separate treatment. In particular G is connected, so its faces are open discs, and by 3-connectivity each face is bounded by a cycle and has a closed disc as closure.

### Step 2. An edge-tangent polyhedron on which τ acts as −I

**Theorem (Koebe–Andreev–Thurston; Brightwell–Scheinerman 1993; Schramm 1992).** A 3-connected planar graph G is the 1-skeleton of a convex polyhedron all of whose edges are tangent to the unit sphere S². If v ↦ p_v and v ↦ p'_v are two such realisations of the same labelled graph, some projective map preserving S² takes p_v to p'_v for every v.

**Centering (Springborn 2005).** The realisation can be chosen so that the tangency points have centroid 0, and it is then unique up to an orthogonal map. The existence of such a realisation is Theorem 2 of B. A. Springborn, A unique representation of polyhedral types. Centering via Möbius transformations, Mathematische Zeitschrift 249 (2005), 513–517; it is used here as a cited theorem. Only the uniqueness is proved below. *Uniqueness, for completeness.* A projective map preserving S² is a Lorentz map Λ preserving the future cone, with Λ(t_i,1) = λ_i(t'_i,1), λ_i > 0, on tangency points. On hyperbolic space put F(x) = Σ_i log(−⟨x,(t_i,1)⟩). Along a unit-speed geodesic each summand is log(α cosh s + β sinh s) with α > 0 and |β| ≤ α. Its second derivative is (α²−β²)/(α cosh s + β sinh s)² ≥ 0, and it vanishes only if (t_i,1) is an end of the geodesic. There are more than two tangency points, so F is strictly convex along geodesics and has at most one critical point. The point e = (0,1) is critical if and only if Σ t_i = 0. Since F'(Λx) = F(x) + const, Λ takes the critical point of F to that of F'. If both realisations are centered, Λe = e, so Λ is orthogonal.

Fix a centered realisation P with vertices p_v, v ∈ V(G), and tangency points t_e.

*Tangency points are interior to edges, and |p_v| > 1.* p_v is on a line tangent to S², so |p_v| ≥ 1. If |p_v| = 1, all edges at p_v would touch S² at p_v and lie in its tangent plane there, which is impossible at a vertex of a polyhedron. So |p_v| > 1, and t_e is not an end of e.

*0 is interior to P.* Let f be a face with plane Π_f. The tangency points of its edges are at least 3 distinct points of the circle Π_f ∩ S². If all tangency points of P were in one plane Π, then Π would contain 3 non-collinear points of each Π_f, so all faces would be coplanar. So the tangency points are not coplanar. Their centroid 0 is then interior to their convex hull, which lies in P.

*The map T.* τ is an automorphism of G, so v ↦ p_{τv} is another centered realisation of the labelled graph G. By uniqueness there is an orthogonal T with T p_v = p_{τv} for all v. Then T²p_v = p_v, and the p_v span R³, so T² = I.

*T has no fixed direction.* Suppose Tu = u, |u| = 1. The ray from 0 through u meets ∂P in one point x, and Tx = x. Let F be the vertex, edge or 2-face of P with x in its relative interior; then TF = F.

- F = p_v: then τv = v, impossible.
- F an edge vw: τ preserves {v,w}. So τv = v, impossible, or w = τv, excluded in Step 1.
- F a 2-face: by Whitney's theorem its boundary corresponds to the boundary cycle of a face D of G on S², and τ preserves this cycle. Two different faces of G with the same boundary cycle would make G equal to that cycle, contrary to degrees ≥ 4. So τD = D. The closure of D is a closed disc mapped to itself by τ, so by Brouwer τ has a fixed point, impossible.

So 1 is not an eigenvalue of T. As T² = I, T = −I. This excludes reflections and half-turns, and **p_{τv} = −p_v** for every v.

### Step 3. The length inequality

For v ∈ V(G) let p̂_v = p_v/|p_v|, and let R_v ∈ (0, π/2) be given by cos R_v = 1/|p_v|. For an edge e at v the triangle 0, t_e, p_v has a right angle at t_e and |t_e| = 1. So R_v is the angular distance from p̂_v to t_e, the same for all edges at v. By Step 2, R_{τv} = R_v, so R_v is defined for each vertex v of the arrangement.

An edge e = vw contains t_e in its interior, so its radial projection to S² is a great-circle arc of length R_v + R_w. Let v be on L. The k_L edges of C_L from ṽ to τṽ project to a path from p̂_v to −p̂_v, which has length at least π. Each vertex of L other than v is an end of two of these edges, and ṽ and τṽ are each an end of one. So the length is 2 Σ_{u∈L} R_u. Hence Σ_{u∈L} R_u ≥ π/2. Summing over the n pseudolines,

Σ_v r_v R_v ≥ nπ/2.

### Step 4. The area inequality

Let f be a face of P and c_f the foot of the perpendicular from 0 to Π_f; it is the centre of the circle Π_f ∩ S². This circle touches the line of each edge e of f at t_e. It lies on the same side of that line as f, because it contains the tangency points of the other edges of f. So its disc is in f and c_f is interior to f. The segments from c_f to the vertices and tangency points cut f into triangles (p_v, t_e, c_f). Project radially from 0. Since 0 is interior to P, all these triangles, over all faces, tile S², so their areas add to 4π.

The direction of e is perpendicular to t_e and to c_f, and lies in Π_f. So the plane through 0, t_e, c_f is perpendicular to e, and the spherical triangle has a right angle at t_e. One leg is R_v. The other is less than π/2, because 0 < |c_f| < 1. So the angle α at p̂_v is in (0, π/2).

If β is the third angle, cos β = cos R_v sin α, so the area is α + β − π/2 = a_α(R_v), where

a_α(R) = α − arcsin(cos R sin α).

*Convexity in α.* For 0 < c < 1,

d²/dα² arcsin(c sin α) = −c(1−c²) sin α / (1 − c² sin²α)^{3/2} < 0 on (0, π).

So a_α(R) is convex in α for fixed R ∈ (0, π/2).

At p̂_v there are 2r_v face corners, each split into two triangles, so 4r_v triangles whose angles add to 2π. Their mean angle is π/(2r_v). By Jensen, their total area is at least 4r_v a_{π/(2r_v)}(R_v) = A_{r_v}(R_v). Summing over V(G), where each v occurs twice, 2 Σ_v A_{r_v}(R_v) ≤ 4π. So

Σ_v A_{r_v}(R_v) ≤ 2π. **This proves (a).** ∎

*Remark (A_r(R) as an area; not used below).* Let r ≥ 2, α = π/(2r) and 0 < R ≤ π/2. Up to congruence there is exactly one right spherical triangle with a leg of length R and angle α between that leg and the hypotenuse, and its area is a_α(R). So A_r(R) = 4r a_α(R) is the area of 4r congruent triangles of this kind. *Proof.* Let e₁, e₂, e₃ be an orthonormal basis. Put the right angle at t = e₁ and the other end of the leg at p = cos R e₁ + sin R e₂. As R > 0, the leg has the unit direction a = sin R e₁ − cos R e₂ at p. By reflection we may take the third vertex q on the side e₃ > 0. Then q = cos c p + sin c (cos α a + sin α e₃) with 0 < c < π, and q is orthogonal to e₂, because the leg tq is perpendicular to tp. This says cos c sin R = sin c cos α cos R, that is cot c = cos α cot R, which has exactly one solution c, and it lies in (0, π/2]. The e₁- and e₃-components of q are then positive, so q is at a distance in (0, π/2) from t, and the triangle exists. Its third angle β has cos β = cos R sin α, so β = π/2 − arcsin(cos R sin α), and the area is α + β − π/2 = a_α(R). For R = π/2 this gives β = π/2 and area α, in agreement with A_r(π/2) = 2π. For R = 0 the points p and t coincide, the leg has no direction and there is no such triangle; there A_r(0) = 0 comes from the formula alone.

*Remark (equality; not used below).* For the line arrangements of the reflection groups A_1×I_2(n−1) (the near-pencils with equally spaced lines), A_3, B_3 and H_3, let R_v be the distance from v to the tangency points of the incircles of the chambers. All lines are great circles and all triangle angles at a vertex are equal, so both inequalities are equalities. For n = 3 all R_v = π/4.

## Part (b)

Suppose, for a contradiction, that k_L ≤ K for all L, where either K = κn+1 or K = ⌊κn+1⌋.

### Step 5. Counting facts

Put P = n(n−1) and I = Σ_v r_v. Then

(1) Σ r_v(r_v−1) = P, and I = Σ_L k_L ≤ nK.

(2) Σ(3−r_v) ≥ 3. *Proof.* The simple connected planar graph G has V = 2Σ_v 1 vertices and E = 2I edges, and all its faces have length at least 3. So 3(2 − V + E) ≤ 2E, that is 3V − E ≥ 6, which is twice (2).

(3) M ≤ K: a pseudoline that misses a vertex c of multiplicity M meets the M pseudolines through c in M different points.

Let c be a vertex of multiplicity M, and N = n − M. Call a vertex u ≠ c *on* if it lies on a pseudoline through c (then on exactly one), and *off* otherwise.

- There are at most M(K−1) on-vertices.
- Σ_on(r_u − 1) = MN: each of the N pseudolines missing c meets each of the M through c once, away from c.
- Each of these N pseudolines has exactly M on-vertices, so at most K−M off-vertices. So Σ_off r_u ≤ N(K−M).

By (2), 3 ≤ (3−M) + Σ_on(2−(r_u−1)) + Σ_off(3−r_u), so

(4) Σ_off(3−r_u) ≥ M + MN − 2M(K−1) = M(n+3−M−2K).

Since 3−r ≤ 1 for r = 2, 3−r ≤ 0 for r ≥ 3, and 3−r ≤ r/2 for r ≥ 2, (4) gives

(5) t_2 ≥ M(n+3−M−2K),

(6) M(n+3−M−2K) ≤ (n−M)(K−M)/2.

### Step 6. The case 3 ≤ n ≤ 24

Let K = ⌊κn+1⌋. For n = 3, K = 1, but k_L ≥ 2. For n ≥ 4 let M₀ be the largest element of {3} ∪ S, where S is the set of integers j in [2,K] with j(n+3−j−2K) ≤ (n−j)(K−j)/2, that is, those that satisfy (6) in place of M. By (3) and (6) the largest multiplicity M lies in S, so all multiplicities are at most M₀. For 4 ≤ n ≤ 9 the set S is empty, which already contradicts M ∈ S; there M₀ = 3, and the estimate below gives a second contradiction. For 10 ≤ n ≤ 24 the set S is not empty. On integers 2 ≤ r ≤ M₀ the convex function r(r−1) is at most its chord:

r(r−1) ≤ (M₀+1)r − 2M₀ = ((M₀+3)/3) r + (2M₀/3)(r−3).

Summing and using (1), (2): n(n−1) ≤ (M₀+3)nK/3 − 2M₀. This is false in every case [B1]:

| n | K | M₀ | n(n−1) | right side, rounded down |
|---|---|---|---|---|
| 4, 5, 6 | 2 | 3 | 12, 20, 30 | 10, 14, 18 |
| 7, 8, 9 | 3 | 3 | 42, 56, 72 | 36, 42, 48 |
| 10, 11, 12 | 4 | 3 | 90, 110, 132 | 74, 82, 90 |
| 13, 14, 15 | 5 | 3 | 156, 182, 210 | 124, 134, 144 |
| 16 | 6 | 4 | 240 | 216 |
| 17, 18 | 6 | 3 | 272, 306 | 198, 210 |
| 19, 20, 21 | 7 | 4 | 342, 380, 420 | 302, 318, 335 |
| 22, 23 | 8 | 5 | 462, 506 | 459, 480 |
| 24 | 8 | 4 | 552 | 440 |

So (b) holds for 3 ≤ n ≤ 24. No cited small-n bound is needed.

### Step 7. The largest multiplicity when n ≥ 20

From now on n ≥ 20 and K = κn+1. Put h = 1/n ≤ 1/20 and m = M/n. Now n+3−M−2K = 0.358n+1−M, and (6) reads q(M) ≥ 0 with

q(M) = 3M² − 3M(0.679n+1) + 0.321n² + n.

q is convex in M. At the two ends of [0.249n+½, 0.321n+1] it equals [A1]

- q(0.249n+½) = −0.00021n² − 0.0185n − 0.75 < 0,
- q(0.321n+1) = −0.023754n² − 0.074n < 0.

So q < 0 on the whole interval. By (3) M ≤ 0.321n+1, so M cannot lie at or beyond the larger root of q either. Hence

(7) M < 0.249n + ½, that is m < 0.249 + h/2.

In particular M < n/2, and (5) gives t_2 ≥ M(0.358n+1−M) > 0.

### Step 8. Upper bound for rR − (n/8)A_r(R)

Let 2 ≤ r ≤ M, α = π/(2r), β_r = r cot α, y = 2/n, λ = (1−y²)^{−1/2}, and G_r = max_{0≤R≤π/2} (rR − (n/8)A_r(R)). Since A_r = 4r a_α, we have G_r = (nr/2) max_R (yR − a_α(R)).

The derivative a_α'(R) = sin R sin α/√(1 − cos²R sin²α) increases from 0 to sin α on [0, π/2]. Its inverse is t ↦ arcsin(t cot α/√(1−t²)). Also sin α ≥ (2/π)α = 1/r ≥ 1/M > y, so y is in the range of a_α' and the maximiser is interior. By Young's inequality, with Q = λ cot α,

yR − a_α(R) ≤ ∫_0^y arcsin(t cot α/√(1−t²)) dt ≤ ∫_0^y arcsin(Qt) dt = Ψ(Qy)/Q,

where Ψ(s) = s arcsin s − 1 + √(1−s²) = s²/2 + s⁴/24 + s⁶/80 + 5s⁸/896 + …, with all coefficients positive and decreasing. Since cot α ≤ 1/α = 2r/π, (7) gives

Qy ≤ s₀ := (4λ/π)(0.249 + h/2) < 1.

Put w = (Ψ(s₀) − s₀²/2)/s₀⁴. Since (Ψ(s) − s²/2)/s⁴ increases with s, Ψ(Qy) ≤ (Qy)²/2 + w(Qy)⁴. So nG_r ≤ rQ + 8wrQ³/n², and with cot α ≤ 2r/π again,

(8) nG_r ≤ λ(β_r + θr⁴), θ = T/n², T = T(h) = 64wλ²/π³.

By part (a), Σ_v (r_vR_v − (n/8)A_{r_v}(R_v)) ≥ nπ/2 − nπ/4 = nπ/4. Hence

(9) πn²/4 ≤ λ Σ_v (β_{r_v} + θ r_v⁴).

(With all 4r triangles counted in A_r, the multiplier in rR − A_r(R)/x is x = 8/n; it is 2/n if A_r is replaced by A_r/4.)

### Step 9. A pointwise bound

Put a₀ = 2/π, b₁ = √3 − 4/π, μ₁ = 0.1822, σ₁ = 0.0086. For every integer r ≥ 2,

(10) β_r ≤ a₀r(r−1) + b₁r + μ₁(r−3) − σ₁·[r=2]. [A3]

- r = 2: β_2 = 2, and the right side minus 2 is 2√3 − 2 − 4/π − μ₁ − σ₁ = 0.19086… − 0.1908 > 0.
- r = 3: equality, β_3 = 3√3.
- r = 4: β_4 = 4(1+√2) = 9.656854… < 8/π + 4√3 + 0.1822 = 9.656882….
- r = 5: β_5 = 5 cot 18° = 15.3884… < 15.3908….
- r ≥ 6: cot x ≤ 1/x − x/3 gives β_r ≤ 2r²/π − π/6. The right side of (10) minus 2r²/π is (b₁+μ₁−2/π)r − 3μ₁, with slope 0.00439… > 0. At r = 6 it is −0.52025… > −π/6 = −0.52359….

*The fourth power.* We have the identity

r⁴ = (r−3)(r−4)(r²+7r+37) + 27r + 148(r−3). [A2]

Put ε = θ(M²+7M+37). Since (r−3)(r−4) ≥ 0 at integers and r²+7r+37 ≤ M²+7M+37,

θr⁴ ≤ ε(r−3)(r−4) + 27θr + 148θ(r−3).

At r = 2 this can be sharpened: there θr⁴ − 27θr − 148θ(r−3) = 110θ, while ε(r−3)(r−4) = 2ε, so 2ε − 110θ is unused. With (r−3)(r−4) = r(r−1) − 2r − 4(r−3), for all integers 2 ≤ r ≤ M,

(11) β_r + θr⁴ ≤ a r(r−1) + b r + μ(r−3) − σ·[r=2],

a = a₀+ε, b = b₁−2ε+27θ, μ = μ₁−4ε+148θ, σ = σ₁+2ε−110θ.

All four are positive. Indeed ε = T(m²+7mh+37h²) < 0.0422 even with h = 1/13 (using T < 0.0923, Step 10), so 4ε < μ₁ and 2ε < b₁ = 0.4588… [A5]. Also 2ε − 110θ = 2θ(M+9)(M−2) ≥ 0.

Sum (11) over v, using Σr_v(r_v−1) = n(n−1), I ≤ n(κn+1), Σ(r_v−3) ≤ −3 and t_2 ≥ M(0.358n+1−M). With (9), after dividing by λn²:

(12) (π/4)√(1−4h²) ≤ a₀(1−h) + b₁(κ+h) + ε(0.358−3h+12h²) + 27Th²(κ+h) − 3μ₁h² − 444Th⁴ − (σ₁+2ε−110Th²)·m(0.358+h−m).

(The coefficient of ε collects (1−h) − 2(κ+h) + 12h².) We show that (12) is false.

### Step 10. The final inequality for every real h in (0, 1/20]

Since m(0.358+h−m) ≤ (0.358+h)²/4, the right side of (12) is at most

Φ(m,h,T) = a₀(1−h) + b₁(κ+h) + T·g(m,h) + 27Th²(κ+h) + (110/4)Th²(0.358+h)² − 444Th⁴ − 3μ₁h² − σ₁m(0.358+h−m),

g(m,h) = (m²+7hm+37h²)(2m² − 2(0.358+h)m + 0.358 − 3h + 12h²).

*Bound for T.* Here λ² = Σ(4h²)^j, s₀² = (16/π²)λ²(0.249+h/2)², and w is a power series in s₀² with nonnegative coefficients. So T(h) has nonnegative Taylor coefficients, and it is convex on [0, 1/13]. There T(0) < 0.08873 and T(1/13) < 0.09198 < 0.08873 + 0.045/13 [A4]. So T(h) ≤ T̄(h) := 0.08873 + 0.045h.

*Φ increases with T.* 0.358−3h+12h² ≥ 0.358 − 9/48 = 0.1705, while 2m(0.358+h−m) ≤ (0.358+h)²/2 < 0.095. So g ≥ 0 [A6]. Also 27κh² ≥ 444h⁴ for h ≤ 1/13. So we may replace T by T̄.

*Φ is convex in m.* We have [A8]

∂²g/∂m² = 24m² − (4.296−72h)m + 0.716 − 16.024h + 144h².

Its discriminant in m is −50.2803… + 919.68h − 8640h², which is negative for all real h because 919.68² < 4·8640·50.28 [A7]. The term −σ₁m(0.358+h−m) is also convex in m. So on [0, 0.249+h/2], which contains m by (7), Φ is at most the larger of its two end values.

*The two ends.* We have √(1−4h²) ≥ 1 − 2h² − (16/7)h⁴ for 0 ≤ h ≤ 1/13: with u = 4h², (1−u/2−u²/7)² = 1 − u − u²/28 + u³/7 + u⁴/49 ≤ 1 − u, because u < 0.024. Put

p(h) = (π/4)(1 − 2h² − (16/7)h⁴) − Φ(m, h, T̄(h)).

This is a polynomial in h for m = 0 and for m = 0.249+h/2. Its coefficients, rounded to the digits shown, are [A9]

- m = 0: 0.00149998 + 0.177809h − 3.281267h² + 4.561538h³ − 1.341321h⁴ − 1.2375h⁵;
- m = 0.249+h/2: 0.00006253 + 0.143292h − 2.689561h² + 5.129614h³ − 3.394425h⁴ − 2.345625h⁵.

On [0, 1/20] the second derivatives are at most −6.56 + 27.37/20 < 0 and −5.37 + 30.78/20 < 0. So both polynomials are concave there, and it is enough to look at the ends of [0, 1/20]:

- m = 0: p(0) > 0.00149 and p(1/20) > 0.0027;
- m = 0.249+h/2: p(0) > 0.0000625 and p(1/20) > 0.0011.

So p(h) > 0 for every real h in [0, 1/20], which contradicts (12) for every n ≥ 20. With Step 6, which covers 3 ≤ n ≤ 24, **this proves (b)**. ∎

## Remarks

1. The lower bound (5) for t_2 matters in this computation. Without the term containing σ, the same estimate at m = 0.249 and h → 0 gives about 0.00150 − 0.00197 = −0.00047, so it misses the constant 0.321. With (5) it gives +0.00006.
2. The finite tests in sections C–F of the external script (area convexity, the bound (8), named reflection arrangements, random pseudoline arrangements, multiplicity lists with n ≤ 60) are checks of the argument and not steps in it. For (8) the program takes 116 pairs (r,n) with 2 ≤ r ≤ 30, n ≥ 13 and r < 0.249n+½. It encloses T(h) in an interval, computed from the closed form of Ψ in Step 8 and not from an upper bound for w. It then compares an upper bound for G_r on the whole of [0,π/2] with the lower end of an interval that contains λ(β_r + θr⁴)/n.
