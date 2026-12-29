"""Draw the figures of the paper: floating-point renderings of explicit
coordinate formulas. Coincident vertices and incidences are found
numerically, with a tolerance of 1e-9."""

# Standard Library
from itertools import combinations
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import Circle, Polygon, Rectangle

NAVY, ORANGE, GREY = '#1f3a5f', '#c8641b', '#8b95a3'
LIGHT, PALE = '#dce6f2', '#f6e3d3'
OUT = Path(__file__).resolve().parent
plt.rcParams.update({'font.family': 'serif', 'mathtext.fontset': 'cm',
                     'font.size': 9})


def icosahedron():
    """Unit normals of the 15 mirrors of the icosahedron."""
    out = [np.eye(3)[i] for i in range(3)]
    phi = (1 + 5**.5)/2
    for s in (1, -1):
        for t in (1, -1):
            v = np.array([1, s*phi, t/phi])/2
            out += [np.roll(v, k) for k in range(3)]
    return out


def cube():
    """Unit normals of the 9 mirrors of the cube."""
    out = [np.eye(3)[i] for i in range(3)]
    for i, j in combinations(range(3), 2):
        for sign in (1, -1):
            v = np.zeros(3)
            v[i], v[j] = 1, sign
            out.append(v / 2**.5)
    return out


def vertices(normals):
    """Intersection points up to sign, with the lines through each."""
    out = []
    for a, b in combinations(normals, 2):
        p = np.cross(a, b)
        p /= np.linalg.norm(p)
        if not any(abs(abs(p @ q) - 1) < 1e-9 for q, _ in out):
            on = [i for i, m in enumerate(normals) if abs(m @ p) < 1e-9]
            out.append((p, on))
    return out


def view(axis, spin=0.):
    z = np.array(axis, float) / np.linalg.norm(axis)
    x = np.cross([.3, .5, .8], z)
    x /= np.linalg.norm(x)
    y = np.cross(z, x)
    c, s = np.cos(spin), np.sin(spin)
    return np.array([c*x + s*y, c*y - s*x, z])


def circle3(centre, radius, count=361):
    """Points of the spherical circle about a unit vector."""
    frame = view(centre)
    a = np.linspace(0, 2*np.pi, count)[:, None]
    return (np.cos(radius)*frame[2] + np.sin(radius)
            * (np.cos(a)*frame[0] + np.sin(a)*frame[1]))


def front(ax, pts, **kw):
    pts = np.where(pts[:, 2:] < -1e-9, np.nan, pts)
    ax.plot(pts[:, 0], pts[:, 1], **kw)


def label(ax, x, y, text, **kw):
    ax.text(x, y, text, ha='center', va='center', **kw)


def side(a, b, c):
    """Side between the angles pi/a and pi/b, opposite the angle pi/c."""
    a, b, c = np.pi/a, np.pi/b, np.pi/c
    return np.arccos((np.cos(c) + np.cos(a)*np.cos(b))
                     / (np.sin(a)*np.sin(b)))


def draw_packing(ax, normals, top, expected, axis):
    """Vertex circles of the edge-tangent polyhedron of the mirrors.

    The mirrors cut the sphere into triangles with the angles pi/2, pi/3 and
    pi/top.  The radii are the distances from the corners of a triangle to
    the points where its inscribed circle touches the sides.
    """
    found = vertices(normals)
    counts = [sum(len(on) == r for _, on in found) for r in (2, 3, top)]
    assert counts == expected and sum(counts) == len(found)
    turn = view(axis, .3)
    radius = {a: (side(a, b, c) + side(a, c, b) - side(b, c, a))/2
              for a, b, c in ((2, 3, top), (3, 2, top), (top, 2, 3))}
    # both sums of Theorem 1 are equalities here
    total = sum(len(on)*radius[len(on)] for _, on in found)
    area = sum(4*len(on)*(np.pi/(2*len(on)) - np.arcsin(
        np.cos(radius[len(on)])*np.sin(np.pi/(2*len(on)))))
        for _, on in found)
    assert abs(total - len(normals)*np.pi/2) < 1e-12 and abs(area - 2*np.pi) < 1e-12
    ax.add_patch(Circle((0, 0), 1, fc='white', ec=NAVY, lw=1))
    for m in normals:
        front(ax, circle3(m, np.pi/2) @ turn.T, color=NAVY, lw=.8, zorder=4)
    fill = {top: PALE, 3: LIGHT, 2: '#e9ecef'}
    edge = {top: ORANGE, 3: NAVY, 2: GREY}
    for p, on in found:
        for q in (p, -p):
            pts = circle3(q, radius[len(on)]) @ turn.T
            if (pts[:, 2] < 0).any():
                continue
            ax.fill(pts[:, 0], pts[:, 1], zorder=2, lw=0,
                    color=fill[len(on)])
            front(ax, pts, zorder=3, lw=1.4, color=edge[len(on)])
            ax.plot(*(turn @ q)[:2], 'o', ms=3, color=NAVY, zorder=5)
    ax.set_aspect('equal')
    ax.set_xlim(-1.04, 1.04)
    ax.set_ylim(-1.04, 1.04)
    ax.axis('off')


def draw_vertex(ax, size=11):
    """The 4r right triangles at a vertex of multiplicity r = 3."""
    r, radius = 3, 1.
    step = np.pi/(2*r)
    far = radius/np.cos(step)
    ray = [np.array([np.cos(k*step), np.sin(k*step)]) for k in range(4*r)]
    for k in range(4*r):
        ends = [(radius if j % 2 == 0 else far)*ray[j % (4*r)]
                for j in (k, k + 1)]
        ax.add_patch(Polygon([(0, 0), *ends], ec=GREY, lw=.7,
                             fc=PALE if k % 2 else LIGHT))
    for k in range(0, 4*r, 2):
        ax.plot(*zip((0, 0), 1.5*ray[k]), color=NAVY, lw=1.6)
        ax.plot(*(radius*ray[k]), 'o', color=ORANGE, ms=4, zorder=4)
    ax.add_patch(Circle((0, 0), radius, fill=False, ec=ORANGE, lw=1.5))
    ax.plot(0, 0, 'o', color=NAVY, ms=5, zorder=5)
    a = np.linspace(0, step, 20)
    ax.plot(.5*np.cos(a), .5*np.sin(a), color=NAVY, lw=1)
    ax.annotate(r'$\frac{\pi}{2r}$', .52*np.array([np.cos(step/2),
                np.sin(step/2)]), (1.32, .52), fontsize=size + 5,
                ha='center', va='center',
                arrowprops=dict(arrowstyle='-', lw=.6, color=GREY))
    label(ax, .72, -.1, '$R_v$', size=size)
    label(ax, -.42, .113, '$v$', size=size)
    ax.set_aspect('equal')
    ax.set_xlim(-1.55, 1.6)
    ax.set_ylim(-1.35, 1.35)
    ax.axis('off')


def draw_constants(ax):
    """Coefficients c in vertex bounds cn for n pseudolines, on a logarithmic scale."""
    rows = [(4/9, 'cannot exceed 4/9', GREY, 'Lund, Purdy, Smith'),
            (.321, '0.321', ORANGE, 'this paper'),
            (1/9, '1/9', NAVY, 'crossing numbers'),
            (1/845, '1/845', NAVY, 'Dumitrescu')]
    for y, (x, text, color, who) in zip((3, 2, 1, 0), rows):
        if color == GREY:
            ax.add_patch(Rectangle((x, y - .28), 1 - x, .56, fc='white',
                                   ec=GREY, lw=.8, hatch='/////'))
            ax.text(x*.86, y, f'{who}: {text}', size=8.5, ha='right',
                    va='center')
            continue
        ax.add_patch(Rectangle((5e-4, y - .28), x - 5e-4, .56, lw=1,
                               fc=PALE if color == ORANGE else LIGHT,
                               ec=color))
        if x > .01:
            ax.text(7e-4, y, f'{who}: {text}', size=8.5, va='center')
        else:
            ax.text(x*1.2, y, f'{who}: {text}', size=8.5, va='center')
    ax.set_xscale('log')
    ax.set_xlim(5e-4, 1)
    ax.set_ylim(-.5, 3.5)
    ax.set_yticks([])
    ax.set_xticks([.001, .01, .1, 1], ['0.001', '0.01', '0.1', '1'])
    ax.tick_params(axis='x', labelsize=8)
    ax.set_xlabel('constant $c$ in the bound $cn$', labelpad=2)
    for side in ('top', 'right', 'left'):
        ax.spines[side].set_visible(False)


def save(fig, name):
    fig.savefig(OUT / name, dpi=300, metadata={'Software': None})
    plt.close(fig)


def main():
    fig = plt.figure(figsize=(9.6, 2.7))
    draw_packing(fig.add_axes([.07, .01, .28, .98]), icosahedron(), 5,
                 [15, 10, 6], (1, .5, .3))
    draw_constants(fig.add_axes([.45, .19, .48, .78]))
    save(fig, 'hero.png')
    fig = plt.figure(figsize=(4.8, 2.3))
    draw_packing(fig.add_axes([.0, .01, .47, .98]), cube(), 4,
                 [6, 4, 3], (1, .55, .45))
    draw_vertex(fig.add_axes([.48, .01, .52, .98]), 10)
    save(fig, 'vertex.png')


if __name__ == '__main__':
    main()
