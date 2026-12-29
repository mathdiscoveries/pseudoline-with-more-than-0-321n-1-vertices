"""Recompute the numbers of the paper.

The numerical inequalities of Sections 6 and 7 and of Proposition 4, and the
sizes in Corollary 3, are checked in exact rational arithmetic, with rational
bounds for pi and square roots.  The other steps of the proofs are not checked
here.  Floating point is used only to round results for display.
"""

# Standard Library
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, comb, floor, isqrt

# First Party
from ouropen_emit import Emitter

KAPPA = Q('0.321')
MU, SIGMA, T = Q('0.1822'), Q('0.0086'), Q('0.0906')


def arctan(x, terms):
    return sum((-1)**i * x**(2*i + 1) / (2*i + 1) for i in range(terms))


def root(x, digits=40):
    """Rational bounds for the square root of a rational number."""
    scale = 10**digits
    low = Q(isqrt(floor(x*scale*scale)), scale)
    high = low + Q(1, scale)
    assert low*low <= x < high*high
    return low, high


PI = (16*arctan(Q(1, 5), 14) - 4*arctan(Q(1, 239), 5),
      16*arctan(Q(1, 5), 15) - 4*arctan(Q(1, 239), 6))
ROOT3 = root(Q(3))


def up(x, digits):
    """Decimal upper bound."""
    return Q(ceil(x*10**digits), 10**digits)


def down(x, digits):
    """Decimal lower bound."""
    return Q(floor(x*10**digits), 10**digits)


def small_case():
    """Sizes 4 to 19: no valid multiplicity for n <= 9, and the pair bound is less than the pairs for 10 <= n <= 19."""
    rows = []
    for n in range(4, 20):
        k = floor(KAPPA*n + 1)
        allowed = [j for j in range(2, k + 1)
                   if 2*j*(n + 3 - j - 2*k) <= (n - j)*(k - j)]
        if n < 10:
            assert not allowed
            continue
        m = max(allowed)
        for r in range(2, m + 1):
            assert r*(r - 1) <= Q(m + 3, 3)*r + Q(2*m, 3)*(r - 3)
        right = Q((m + 3)*n*k, 3) - 2*m
        assert right < n*(n - 1)
        rows.append((n, k, m, n*(n - 1), up(right, 1)))
    return rows


def largest_multiplicity():
    """The two values of q in the proof of Lemma 12."""
    def q(x1, x0):
        """Coefficients in n of q(x1*n + x0)."""
        c = 3*(1 - KAPPA)
        return (3*x1*x1 - c*x1 + KAPPA, 6*x1*x0 - c*x0 - 3*x1 + 1,
                3*x0*x0 - 3*x0)

    left = q(Q('0.249'), Q(1, 2))
    right = q(KAPPA, Q(1))
    assert max(left) < 0 and max(right) <= 0 and right[0] < 0
    return left, right


def series_constant():
    """The number T = 0.0906 of Lemma 13 for n >= 20."""
    lam2 = 1/(1 - 4*Q(1, 400))
    s2 = 16/PI[0]**2*lam2*(Q('0.249') + Q(1, 40))**2
    assert s2 < Q('0.1231')
    # coefficients 1/24, 1/80, 5/896 and then decreasing
    w = Q(1, 24) + s2/80 + Q(5, 896)*s2**2/(1 - s2)
    assert w < Q('0.0434')
    value = 64*Q('0.0434')*lam2/PI[0]**3
    assert value < T
    m = Q('0.249') + Q(1, 40)
    eps = T*(m*m + 7*m/20 + Q(37, 400))
    assert eps < Q('0.024') and 4*eps < MU
    assert 2*eps < ROOT3[0] - 4/PI[0]
    return s2, w, value, eps


def cotangents():
    """Inequality (beta) for r = 2, 3, 4, 5 and the slope for r >= 6."""
    r2, r5 = root(Q(2)), root(Q(5))
    # cot 18 degrees = sqrt(5 + 2 sqrt 5)
    cot18 = root(5 + 2*r5[1])[1]
    b1 = (ROOT3[0] - 4/PI[0], ROOT3[1] - 4/PI[1])

    def right(r):
        return (2*Q(r*(r - 1))/PI[1] + b1[0]*r + MU*(r - 3)
                - (SIGMA if r == 2 else 0))

    assert right(2) > 2 and right(4) > 4*(1 + r2[1])
    assert right(5) > 5*cot18
    # at r = 3 both sides are 3 sqrt 3: 12/pi + 3(sqrt 3 - 4/pi)
    slope = b1[0] + MU - 2/PI[0]
    at6 = 6*slope - 3*MU
    assert slope > 0 and at6 > -PI[0]/6
    return slope, at6


def quartic():
    for r in range(-3, 9):
        assert r**4 == ((r - 3)*(r - 4)*(r*r + 7*r + 37) + 27*r
                        + 148*(r - 3))
    return True


def excess(r):
    """r^4 - 27 r - 148 (r - 3), the product (r^2 + 7r + 37)(r - 3)(r - 4)."""
    value = r**4 - 27*r - 148*(r - 3)
    assert value == (r*r + 7*r + 37)*(r - 3)*(r - 4)
    return value


def times(a, b):
    out = [Q(0)]*(len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x*y
    return out


def plus(*terms):
    size = max(map(len, terms))
    return [sum((p[i] for p in terms if i < len(p)), Q(0))
            for i in range(size)]


def scale(c, p):
    return [c*x for x in p]


def slack(m):
    """Bounds for the coefficients in h of left side minus right side.

    The polynomial is pi*A + (1/pi)*B + sqrt(3)*C + D with rational
    polynomials A, B, C, D.  Each term of a coefficient is bounded with
    both ends of the interval for its irrational factor, so the two lists
    returned are a lower and an upper bound for every coefficient.
    """
    c = [1 - 2*KAPPA, Q(1)]
    square = [Q(0), Q(0), Q(1)]
    g = times(plus(times(m, m), times([Q(0), Q(7)], m), scale(37, square)),
              plus(scale(2, times(m, m)), scale(-2, times(c, m)),
                   [1 - 2*KAPPA, Q(-3), Q(12)]))
    part_a = scale(Q(1, 4), [Q(1), Q(0), Q(-2), Q(0), Q(-16, 7)])
    # a_0 = 2/pi and b_0 = sqrt(3) - 4/pi
    part_b = plus([Q(-2), Q(2)], [4*KAPPA, Q(4)])
    part_c = [-KAPPA, Q(-1)]
    part_d = scale(-1, plus(
        scale(T, g), scale(27*T, times(square, [KAPPA, Q(1)])),
        scale(Q(excess(2), 4)*T, times(square, times(c, c))),
        [Q(0)]*4 + [-444*T], scale(-3*MU, square),
        scale(-SIGMA, times(m, plus(c, scale(-1, m))))))
    factors = ((part_a, PI), (part_b, (1/PI[1], 1/PI[0])),
               (part_c, ROOT3))
    low = plus(part_d, *([min(x*f[0], x*f[1]) for x in p]
                         for p, f in factors))
    high = plus(part_d, *([max(x*f[0], x*f[1]) for x in p]
                          for p, f in factors))
    return low, high


def at(p, h):
    return sum(c*h**i for i, c in enumerate(p))


def end_polynomials():
    """Signs of the two polynomials, and their concavity on [0, 1/20].

    For h >= 0 the lower bounds of the coefficients give a lower bound for
    the value, and the upper bounds give one for the second derivative.
    """
    out = []
    for m in ([Q(0)], [Q('0.249'), Q(1, 2)]):
        low, high = slack(m)
        assert len(low) == len(high)
        # the bounds for a coefficient differ by less than 10^-20
        assert all(0 <= y - x < Q(1, 10**20) for x, y in zip(low, high))
        assert all((x > 0) == (y > 0) for x, y in zip(low[:5], high[:5]))
        ends = [at(low, h) for h in (Q(0), Q(1, 20))]
        assert min(ends) > 0
        # second derivative 2 c2 + 6 c3 h + 12 c4 h^2 with c4 < 0
        assert all(x == 0 for x in low[5:] + high[5:]) and high[4] < 0
        bend = 2*high[2] + 6*max(high[3], 0)/20
        assert bend < 0
        out.append((low, ends, bend))
    # discriminant in m of the second derivative of g, a polynomial in h
    disc = plus(times([Q('4.296'), Q(-72)], [Q('4.296'), Q(-72)]),
                scale(-96, [Q('0.716'), Q('-16.024'), Q(144)]))
    assert disc[2] < 0 and disc[1]**2 < 4*disc[0]*disc[2]
    return out


def square_root_bound():
    """sqrt(1 - 4h^2) >= 1 - 2h^2 - (16/7)h^4 for 0 <= h <= 1/20."""
    p = [Q(1), Q(0), Q(-2), Q(0), Q(-16, 7)]
    gap = plus([Q(1), Q(0), Q(-4)], scale(-1, times(p, p)))
    # gap = 4 h^4 (7 - 112 h^2 - 64 h^4)/49, and the bracket decreases
    assert gap == [Q(c)*Q(4, 49) for c in (0, 0, 0, 0, 7, 0, -112, 0, -64)]
    assert 7 - Q(112, 400) - Q(64, 160000) > 0
    return True


def second_derivative():
    """The stated second derivative of g in m, by exact differences."""
    def g(m, h):
        return ((m*m + 7*h*m + 37*h*h)
                * (2*m*m - 2*(1 - 2*KAPPA + h)*m + 1 - 2*KAPPA - 3*h
                   + 12*h*h))

    for m in (Q(0), Q(1, 5), Q(1, 3)):
        for h in (Q(0), Q(1, 20), Q(1, 7), Q(1, 2)):
            # a quartic: central differences with two steps are exact
            d1 = (g(m + 1, h) - 2*g(m, h) + g(m - 1, h))
            d2 = (g(m + 2, h) - 2*g(m, h) + g(m - 2, h))/4
            value = (4*d1 - d2)/3
            assert value == (24*m*m - (Q('4.296') - 72*h)*m + Q('0.716')
                             - Q('16.024')*h + 144*h*h)
    return True


def without_double_points():
    """The value at m = 0.249, h = 0 if the term with sigma is left out."""
    m = Q('0.249')
    phi = (2/PI[1] + (ROOT3[0] - 4/PI[0])*KAPPA
           + T*m*m*(1 - 2*KAPPA))
    return PI[1]/4 - phi


def next_constant():
    """At h = 0 the last inequality no longer fails for 0.3212."""
    kappa = Q('0.3212')
    c = 1 - 2*kappa
    m = Q('0.2492')     # allowed: below the root of (8) for large n
    assert 3*m*m - 3*(1 - kappa)*m + kappa > 0
    # leading coefficient T = 64 w / pi^3 at h = 0, with w >= 1/24 + s^2/80
    s2 = 16*m*m/PI[1]**2
    low = 64*(Q(1, 24) + s2/80 + 5*s2**2/896)/PI[1]**3
    phi = (2/PI[1] + (ROOT3[0] - 4/PI[0])*kappa
           + low*m*m*(2*m*m - 2*c*m + c) - SIGMA*m*(c - m))
    return phi > PI[1]/4


def crossings():
    """The counting certificate of Proposition 4, for all multiplicities."""
    f = Q(203, 9)

    def rest(r, top):
        """Right side minus left side for a vertex of multiplicity r.

        top is the largest power of two that is at most r (at least 4).
        """
        tail = Q('3.1')/top
        value = Q('2.6')*(2*r - 3)
        if r < 4:
            return value - comb(r, 2)*(1 + Q(3, 4) + Q('3.1')/4)
        value += Q(3, 4)*(5*r - f)
        k = 8
        while k <= top:
            p = Q(9, 2*k)
            value += Q('3.1')/k*(5*r/p**2 - f/p**3)
            k *= 2
        return value - Q(r*(r - 1), 2)*(1 + tail)

    assert all(rest(r, 4) > 0 for r in range(2, 8))
    # For top = K >= 8 the difference is concave in r on [K, 2K].  Its
    # values at both ends are quadratic in K, found here from three values.
    # At r = 2K the polynomial for the level K is continued, and the next
    # level is not used.
    for end in (1, 2):
        x = [Q(8), Q(16), Q(32)]
        y = [rest(end*int(k), int(k)) for k in x]
        d1 = (y[1] - y[0])/(x[1] - x[0])
        d2 = (y[2] - y[1])/(x[2] - x[1])
        lead = (d2 - d1)/(x[2] - x[0])
        line = d1 - lead*(x[0] + x[1])
        const = y[0] - lead*64 - line*8
        for k in (64, 128, 1024):
            assert rest(end*k, k) == lead*k*k + line*k + const
        assert lead > 0 and line > 0 and y[0] > 0
    assert all(rest(r, 2**(r.bit_length() - 1)) > 0
               for r in range(4, 1000))
    # cost of the levels k = 4 and k = 8, 16, ... up to M
    first = 5*Q(3, 4)
    others = 5*Q('3.1')*Q(4, 81)*2
    slope = 2*(Q('2.6') + others)
    # (n - 1)/2 <= (2.6 + others) K + first
    start = next(n for n in range(2, 10**4)
                 if all((Q(j - 1) - 2*first)/slope > Q(j, 9)
                        for j in (n, n + 1)) and 1/slope > Q(1, 9))
    return first, others, slope, start


def sizes():
    """Sizes at which more than 0.321n + 1 means at least ceil(n/3) + 1."""
    good = [n for n in range(3, 400)
            if floor(KAPPA*n) + 2 >= ceil(Q(n, 3)) + 1]
    # beyond 400 the gap n/3 - 0.321n is more than 1
    assert Q(1, 3)*400 - KAPPA*400 > 1
    return good


class Gold:
    """Numbers a + b*sqrt(5) with rational a, b."""

    def __init__(self, a, b=0):
        self.a, self.b = Q(a), Q(b)

    def __add__(self, o):
        return Gold(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return Gold(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        return Gold(self.a*o.a + 5*self.b*o.b, self.a*o.b + self.b*o.a)

    def zero(self):
        return self.a == 0 and self.b == 0


def mirrors(name):
    """Normals of the mirrors of the groups A3, B3 and H3."""
    one, nil = Gold(1), Gold(0)
    minus = Gold(-1)
    axes = [(one, nil, nil), (nil, one, nil), (nil, nil, one)]
    pairs = []
    for i, j in combinations(range(3), 2):
        for sign in (one, minus):
            v = [nil, nil, nil]
            v[i], v[j] = one, sign
            pairs.append(tuple(v))
    if name == 'A3':
        return pairs
    if name == 'B3':
        return axes + pairs
    phi, inverse = Gold(Q(1, 2), Q(1, 2)), Gold(Q(-1, 2), Q(1, 2))
    out = list(axes)
    for s in (one, minus):
        for t in (one, minus):
            v = (one, s*phi, t*inverse)
            out += [v, v[1:] + v[:1], v[2:] + v[:2]]
    return out


def most_vertices(normals):
    """Number of lines and largest number of vertices on a line."""
    def det(a, b, c):
        return (a[0]*(b[1]*c[2] - b[2]*c[1]) - a[1]*(b[0]*c[2] - b[2]*c[0])
                + a[2]*(b[0]*c[1] - b[1]*c[0]))

    size = len(normals)
    points = set()
    for i, j in combinations(range(size), 2):
        points.add(frozenset(k for k in range(size) if k in (i, j) or
                             det(normals[i], normals[j],
                                 normals[k]).zero()))
    assert sum(len(p)*(len(p) - 1) for p in points) == size*(size - 1)
    return size, max(sum(i in p for p in points) for i in range(size))


def main():
    out = Emitter()
    out.emit('hook', floor(KAPPA*100 + 1) + 1, note='Vertices for n = 100')
    rows = small_case()
    out.check('small_sizes', [r[0] for r in rows] == list(range(10, 20)))
    for n, most_on, m, pairs, right in rows:
        out.emit(f'k_{n}', most_on, note=f'Largest K for n = {n}')
        out.emit(f'm_{n}', m, note=f'Bound for the multiplicity, n = {n}')
        out.emit(f'pairs_{n}', pairs, note=f'n(n - 1) for n = {n}')
        out.emit(f'right_{n}', float(right), tex=f'{float(right):.1f}',
                 note=f'Bound for the same number, rounded up, n = {n}')
    left, right = largest_multiplicity()
    out.check('q_left', left == (Q('-0.00021'), Q('-0.0185'), Q('-0.75')))
    out.check('q_right', right == (Q('-0.023754'), Q('-0.074'), 0))
    s2, w, value, eps = series_constant()
    out.emit('s_square', float(up(s2, 4)), tex=f'{float(up(s2, 4)):.4f}',
             note='Upper bound for the square of s_0')
    out.emit('w_bound', float(up(w, 4)), tex=f'{float(up(w, 4)):.4f}',
             note='Upper bound for w')
    out.emit('t_bound', float(up(value, 4)),
             tex=f'{float(up(value, 4)):.4f}',
             note='Upper bound for 64 w lambda^2/pi^3, less than T')
    out.check('t_constant', value < T)
    out.emit('eps_bound', float(up(eps, 3)), tex=f'{float(up(eps, 3)):.3f}',
             note='Upper bound for epsilon')
    slope, at6 = cotangents()
    out.emit('slope', float(down(slope, 4)),
             tex=f'{float(down(slope, 4)):.4f}', note='Slope for r >= 6')
    out.check('at_six', at6 > Q('-0.5203') and PI[0]/6 > Q('0.5235'))
    out.check('quartic', quartic())
    gap = excess(2)
    out.emit('double_gap', gap,
             note='Residual of r^4 after subtracting 27r + 148(r - 3) at r = 2')
    out.check('square_root_bound', square_root_bound())
    out.check('second_derivative', second_derivative())
    for name, (p, ends, bend) in zip(('zero', 'top'), end_polynomials()):
        for i, c in enumerate(p[:5]):
            size = abs(float(c))
            digits = 7 if i == 0 else 4
            out.emit(f'{name}_c{i}', float(c), tex=f'{size:.{digits}f}',
                     note=f'Coefficient {i} with its sign in raw. The tex form '
                     'is its absolute value. The formula in the paper has '
                     'the sign.')
        out.check(f'{name}_signs', [c > 0 for c in p[:5]]
                  == [True, True, False, True, False])
        for i, e in enumerate(ends):
            digits = 7 if i == 0 else 4
            out.emit(f'{name}_end{i}', float(down(e, digits)),
                     tex=f'{float(down(e, digits)):.{digits}f}',
                     note='Lower bound for the value at an end')
        out.emit(f'{name}_bend', float(up(bend, 1)),
                 tex=f'{float(up(bend, 1)):.1f}',
                 note='Upper bound for the second derivative')
    out.check('double_points_needed', without_double_points() < 0)
    out.check('next_constant', next_constant())
    first, others, slope, start = crossings()
    out.emit('cross_first', float(first), tex=f'{float(first):.2f}',
             note='Linear cost of the first level')
    out.check('cross_others', others == Q(124, 81))
    out.emit('cross_slope', float(up(slope, 3)),
             tex=f'{float(up(slope, 3)):.3f}', auxiliary=True,
             note='Upper bound for twice the coefficient of K in '
                  'Proposition 4. The text uses the exact expression.')
    out.emit('cross_num', others.numerator, note='Cost of the other levels')
    out.emit('cross_den', others.denominator, note='Its denominator')
    out.emit('cross_start', start,
             note='First n for which the final real linear inequality of '
                  'Proposition 4 forces K > n/9')
    good = sizes()
    out.emit('good_count', len(good), note='Sizes in Corollary 3')
    for rest in range(3):
        top = max(n for n in good if n % 3 == rest)
        out.check(f'good_all_{rest}', all(
            n in good for n in range(3, top + 1) if n % 3 == rest))
        out.emit(f'good_{rest}', top, note=f'Largest with remainder {rest}')
    for name, size, most in (('A3', 6, 3), ('B3', 9, 4), ('H3', 15, 6)):
        out.check(f'mirrors_{name}',
                  most_vertices(mirrors(name)) == (size, most))
        out.check(f'attained_{name}',
                  most == ceil(Q(size, 3)) + 1 and size in good)
    out.save()


if __name__ == '__main__':
    main()
