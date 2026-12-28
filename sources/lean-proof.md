# The proof that Lean checks

The Lean proof has the same plan as `proof.md`: lift the arrangement to the sphere, take a polyhedron
with edges tangent to the unit sphere on which the antipodal map acts as `x ↦ -x`, read off the radii,
and use the two sums to find a long pseudoline. Several steps are done in another way. The only cited
theorem is the edge-tangent polyhedron theorem of Step 2, the hypothesis `EdgeTangentPolyhedronTheorem`.
The theorems of Whitney, Brouwer and Schoenflies, Springborn's centring and Euler's formula are not
used.

## Correspondence with `proof.md`

| `proof.md` | Lean | Difference |
|---|---|---|
| Step 1, the lift of a pseudoline | `LogLift.lean`, `Lift.lean` | continuous logarithms instead of contractibility |
| Step 1, simple and 3-connected | `Graph.lean`, `Enumerate.lean` | same argument, for the order of the vertices along each curve |
| Step 2, centring | `Symmetric.lean` | the symmetry fixes a point inside the sphere, which is moved to the centre |
| Step 2, `T = -I` | `Radial.lean`, `Separate.lean`, `Antipodal.lean` | a winding argument and an order of the curves, with no faces |
| Step 3, lengths | `Tangent.lean`, `Radii.lean` | same argument, with the triangle inequality for angles |
| Step 4, areas | `SphereArea.lean`, `TriArea.lean`, `PolyArea.lean`, `Radii.lean` | disjoint regions around the vertices, with no faces and no Jensen |
| Remark after Step 4, `A_r(R)` as an area | `TriArea.lean`, `RightTri.lean` | replaced: such a triangle exists and every one has the area `a_α(R)`, without uniqueness up to congruence |
| Step 5, counting | `Count.lean`, `Euler.lean`, `Long.lean` | edges of the polyhedron are counted instead of faces of the graph |
| Step 6, `n ≤ 24` | `Long.lean` | the same two bounds, checked for each possible largest multiplicity `M` instead of with `M₀` |
| Steps 7 to 10, `n ≥ 20` | `Numerics.lean`, `Long.lean` | constants instead of power series |

## 1. Lifting a pseudoline (`LogLift.lean`, `Lift.lean`)

The map from the sphere to the projective plane is a covering map. So a pseudoline `L` lifts to a
path `Γ : ℝ → S²`, and `Γ(s+1)` is `Γ(s)` for all `s` or `-Γ(s)` for all `s`.

The first case is impossible when another pseudoline `L'` crosses `L` in one point. Suppose
`Γ(s+1) = Γ(s)`, and let `Δ` be a lift of `L'` that starts at the same point of the sphere over the
crossing. `Δ` is closed with period 1 or 2, and in both cases the closed curves `Γ` and `Δ` meet in that
one point of the sphere only: `Γ` does not pass through the opposite point, because it is injective
modulo its period after projection to the plane. Project from a point of the sphere that is on neither
curve. This gives two closed curves in the plane that meet in one point and cross there.
`no_single_crossing` excludes that. The difference `Γ(s) - Δ(t)` vanishes only at the translates of one
pair of parameters. Around such a pair the crossing makes its continuous logarithm change by a nonzero
multiple of `2πi`, while periodicity makes the total change along the boundary of a period cell zero.

So `Γ(s+1) = -Γ(s)`.

## 2. The graph (`Enumerate.lean`, `Graph.lean`)

The parameters at which `Γ` passes through a vertex are listed in increasing order by the integers.
If `L_i` contains `k_i` vertices, the list `P_i(j)` satisfies `P_i(j + k_i) = -P_i(j)`. The structure
`CurveSystem` keeps only these lists. Its graph joins `P_i(j)` to `P_i(j+1)`. The arcs of the lifted
curves draw it on the sphere, so it is planar. That it is 3-connected, and that a vertex on `r` curves
has degree `2r`, follows from the lists alone, with the case distinction of Step 1.

## 3. A symmetric polyhedron (`Symmetric.lean`)

Let `p` be an edge-tangent polyhedron for this graph. Then `v ↦ p(-v)` is another one, so the
uniqueness part of the hypothesis gives a linear map `Λ` of `ℝ³ × ℝ` that preserves `‖x‖² - t²` and
takes `(p(v), 1)` to a positive multiple of `(p(-v), 1)`. The vertices determine a linear map, so `Λ`
is an involution, and `Λ` fixes the vector `e = z + Λz` with `z = (0, 1)`. Lean shows that `e` is in
the cone `t > ‖x‖` and that `⟨p(v), x⟩ < t` for `e = (x, t)` and every vertex `v`. Lean takes
a linear map that preserves the form and sends `e` to a positive multiple of `(0, 1)`. This map takes
each `(p(v), 1)` to a positive multiple of some `(p'(v), 1)`. The points `p'(v)` form another
edge-tangent polyhedron, and the conjugate of `Λ` by this map gives a linear isometry `T` of `ℝ³`
with `T p'(v) = p'(-v)`. From here on, `p` stands for `p'`.

## 4. The symmetry is `x ↦ -x` (`Radial.lean`, `Separate.lean`, `Antipodal.lean`)

`T` is an involution. If it is not `-1`, it fixes a unit vector `u`. Each curve `i` runs along a closed
path `Q_i` of edges of the polyhedron. `T` moves `Q_i` half a period along itself, so it fixes no
direction on `Q_i`. The identity would fix every direction on `Q_i`. For a reflection, the coordinate
of `Q_i` normal to the fixed plane changes sign after half a period, so `Q_i` would meet that plane.
So `T` is the half-turn about `u`.

The horizontal part of `Q_i`, written as a complex number, changes sign after half a period. Following
a continuous logarithm shows that the poles `u` and `-u` are not joined by a path of directions off
`Q_i`. If one point of `Q_i` off `Q_j` can be reached from `u` by a path of directions off `Q_j`, then
every such point can, because `Q_i` meets `Q_j` in two opposite vertices that `T` exchanges, and `T`
fixes `u`. For two different curves, take a half great circle from `u` to `-u` that avoids their two
common directions. It meets one of the two curves first, so this curve can be reached from `u` off the
other. The same holds from `-u`. No curve can be reached from both `u` and `-u` off the other, so for
two different curves exactly one can be reached from `u` off the other. This ranks the curves.
Since the curves are not all through one vertex, there are three curves without a common
vertex, and for these the ranking is contradictory (`no_ranking`). So `T = -1`.

## 5. The radii (`Tangent.lean`, `Radii.lean`)

Put `cos R_v = 1/‖p(v)‖`. All vertices are outside the unit sphere, so `0 < R_v < π/2`. Two adjacent
vertices are seen from the origin at an angle of at most `R_v + R_w`. Half a turn along curve `i` leads
from `p(v)` to `-p(v)`, so the triangle inequality for angles gives `∑_{u ∈ L_i} R_u ≥ π/2`. Summing
over the curves gives the first sum of part (a).

## 6. The areas (`SphereArea.lean`, `TriArea.lean`, `PolyArea.lean`, `Radii.lean`)

Let `N_v` be the set of unit vectors `x` with `⟨x, p(w)⟩ < ⟨x, p(v)⟩` for all neighbours `w` of `v`. On
a convex polyhedron a linear function that is largest at `v` among the neighbours of `v` is largest
there among all vertices. So the sets `N_v` are disjoint, and their areas add up to at most `4π`.

The condition for one neighbour says that `x` is on the inner side of a great circle at distance `R_v`
from the direction of `p(v)`. There are `2r_v` neighbours. In polar coordinates around `p(v)` let
`g(φ)` be the density of the area on the inner side of one great circle, and let `g₀` be its value at
the angle `α = π/(2r)` from the foot of the perpendicular. The density of the area of `N_v` in the
direction `φ` is at least `g₀ - ∑_j max(0, g₀ - g(φ - φ_j))`, where `φ_j` is the direction of the
`j`-th neighbour. Each term of the sum is supported on `|φ - φ_j| < α`. Integrating over the circle
gives exactly `A_r(R)`, since `2r · 2α = 2π`. This replaces the convexity of `a_α(R)` in `α` and
Jensen's inequality. Every vertex of the arrangement has two points over it, which gives
`∑ A_{r_v}(R_v) ≤ 2π`.

In place of the remark after Step 4, for integers `r ≥ 2` and `0 < R ≤ π/2`, Lean proves
`areaFn_eq_right_triangles`.
`exists_right_triangle` gives coordinates of one right spherical triangle with a leg of length `R` and
the angle `α = π/(2r)` between that leg and the hypotenuse. `sphArea_triangle` shows that every such
triangle has the area `a_α(R)`. It integrates in polar coordinates around the corner with the angle `α`
and uses neither the third angle nor the formula `α + β - π/2`. That any two such triangles are
congruent is not proved, and the theorem does not need it.

## 7. The number of edges (`Euler.lean`)

A convex polyhedron with `V` vertices has at most `3V - 6` edges. Every directed edge has a supporting
plane on its left. Take a linear function that is different at the two ends of every edge. Every
edge has one upward direction. If the lower end of an upward edge is the lowest vertex of the face on
its left, the face determines the edge, so there are at most `F` such edges. Every other upward edge is
determined by its lower end, which is neither the lowest nor the highest vertex, so there are at most
`V - 2` of these. So `E ≤ F + V - 2`, and `3F ≤ 2E` gives the bound. Only this inequality is proved, not
Euler's formula. For the lifted arrangement, `V` is twice
the number of vertices and the number of edges is `2 ∑ r_v`, so `∑ (3 - r_v) ≥ 3`.

## 8. The long pseudoline (`Numerics.lean`, `Long.lean`)

Suppose every pseudoline has at most `K = 0.321n + 1` vertices.

- **At most 24 pseudolines.** As in Step 6, the bound (6) for the largest multiplicity and the chord
  of `r(r-1)` contradict `∑ r_v(r_v-1) = n(n-1)`. Lean uses this for `n < 20`.
- **At least 20 pseudolines.** With `y = 2/n`, Young's inequality bounds `r R - (n/8) A_r(R)` as in
  Step 8. On the range that occurs, `ρ sin ρ - 1 + cos ρ ≤ s²/2 + 0.0434 s⁴` with `s = sin ρ` and
  `s² ≤ 0.1231`. So the number `T` of Step 8 can be replaced by the constant `0.0906`, and no bound
  that depends on `n` is needed. The pointwise bound (11) is used with decimal constants for `2/π` and
  `√3 - 4/π`. The final inequality (12) becomes a polynomial inequality in `h = 1/n ≤ 1/20` and
  `m = M/n ≤ 0.249 + h/2`, which is `final_lt`.
