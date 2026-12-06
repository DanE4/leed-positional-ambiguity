"""Figure 1: hexagonal substrate; p(2x2) = 2*Lambda versus the three rotational domains of (2x1)
(the index-2 sublattices of Lambda). Computed, not schematic.

Checks asserted before drawing (exact integer/rational arithmetic):
  * each domain lattice has index 2 in Lambda and contains 2*Lambda;
  * the three domains are distinct and the 120 deg rotation permutes them cyclically;
  * inside the plotted disk, the union of the three domains' spot sets equals the spot set of
    p(2x2), and no single domain does.
Conventions (docs/CONVENTIONS.md): A has the lattice vectors as columns, a1 = (1, 0),
a2 = (-1/2, sqrt3/2); superlattice = row lattice of M, real-space vectors A M^T; spots
M^-1 Z^2 in units of the reciprocal basis B = 2 pi (A^-1)^T, drawn in units of |b1|.
Style: figstyle.py (three-panel layout, Computer Modern, muted editorial palette plus line
styles and markers). Deterministic PDF (no timestamps).
Run: uv run python manuscripts/P1/scripts/fig_anchor.py
"""

from fractions import Fraction as F
from itertools import product
from math import sqrt
from pathlib import Path

import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np
from figstyle import MARKERS, PALETTE, RC, STYLES, WIDTH_IN, assert_no_overlap
from matplotlib.collections import LineCollection
from matplotlib.lines import Line2D

OUT = Path(__file__).resolve().parents[1] / "figures" / "anchor_hex_p2x2.pdf"
A = np.array([[1.0, -0.5], [0.0, sqrt(3) / 2]])
B = 2 * np.pi * np.linalg.inv(A).T
R3 = ((0, -1), (1, -1))  # 120 deg rotation in the lattice basis: A R3 = Rot(120) A


def mul(X, Y):
    return tuple(tuple(sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def T(M):
    return ((M[0][0], M[1][0]), (M[0][1], M[1][1]))


def det(M):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def hnf(M):  # canonical row-lattice form [[a, b], [0, d]], 0 <= b < d (2x2 integer, det != 0)
    (p, q), (r, s) = M
    while r:
        t = p // r
        p, q, r, s = r, s, p - t * r, q - t * s
    if p < 0:
        p, q = -p, -q
    d = abs(det(M)) // p
    return (p, q % d, d)


def contains(M, v):  # v in row lattice of M ?
    (a, b), (c, d) = M
    D = F(det(M))
    x, y = F(v[0] * d - v[1] * c) / D, F(-v[0] * b + v[1] * a) / D
    return x.denominator == 1 and y.denominator == 1


def spots(M, r=8):
    (a, b), (c, d) = M
    D = F(det(M))
    Mi = ((d / D, -b / D), (-c / D, a / D))
    return {(Mi[0][0] * x + Mi[0][1] * y, Mi[1][0] * x + Mi[1][1] * y)
            for x, y in product(range(-r, r + 1), repeat=2)}


def q_cart(k):  # reciprocal Cartesian coordinates in units of |b1|
    v = B @ np.array([float(k[0]), float(k[1])])
    return v / np.linalg.norm(B[:, 0])


def cell_poly(M, origin):
    v1, v2 = A @ np.array(M[0], float), A @ np.array(M[1], float)
    o = A @ np.array(origin, float)
    return np.array([o, o + v1, o + v1 + v2, o + v2, o])


RAD = 1.9  # plotted reciprocal disk, units of |b1|
P22 = ((2, 0), (0, 2))
domains, S = [], ((1, 0), (0, 1))
for _ in range(3):
    domains.append(mul(((2, 0), (0, 1)), T(S)))  # (2x1) row lattice M S^T
    S = mul(R3, S)
for D in domains:
    assert abs(det(D)) == 2 and contains(D, (2, 0)) and contains(D, (0, 2))
assert len({hnf(D) for D in domains}) == 3
assert {hnf(mul(D, T(R3))) for D in domains} == {hnf(D) for D in domains}


def inside(k):
    return np.linalg.norm(q_cart(k)) <= RAD + 1e-9


target = {k for k in spots(P22) if inside(k)}
dom_spots = [{k for k in spots(D) if inside(k)} for D in domains]
assert set().union(*dom_spots) == target, "union of (2x1) domains != p(2x2)"
assert all(s != target for s in dom_spots)
ints = {k for k in target if k[0].denominator == 1 and k[1].denominator == 1}

plt.rcParams.update(RC)
fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(WIDTH_IN, 2.45), gridspec_kw={"wspace": 0.12})

# (a) Real space: hexagonal substrate mesh + separated cells with direct labels
xlim, ylim = (-4.3, 4.5), (-3.5, 3.6)
grid_pts = {}
for m in range(-10, 11):
    for n in range(-10, 11):
        p = A @ np.array([m, n], float)
        if xlim[0] - 1.2 <= p[0] <= xlim[1] + 1.2 and ylim[0] - 1.2 <= p[1] <= ylim[1] + 1.2:
            grid_pts[(m, n)] = p
segs = []
for (m, n), p in grid_pts.items():
    for dm, dn in ((1, 0), (0, 1), (1, 1)):
        q = grid_pts.get((m + dm, n + dn))
        if q is not None:
            segs.append([p, q])
ax1.add_collection(LineCollection(segs, colors="#E5E7EB", linewidths=0.4, zorder=0))

specs = [
    (P22, (-1, 1), "#1A1A1A", "-", 1.3, 0.08, r"$p(2\times 2)$"),
    (domains[0], (-2, -2), PALETTE[0], STYLES[0], 1.2, 0.13, r"$D_1$"),
    (domains[1], (3, 1), PALETTE[1], STYLES[1], 1.2, 0.13, r"$D_2$"),
    (domains[2], (1, -2), PALETTE[2], STYLES[2], 1.3, 0.13, r"$D_3$"),
]
label_centers = []
for M, orig, ec, ls, lw, alpha, lab in specs:
    poly = cell_poly(M, orig)
    ax1.fill(poly[:-1, 0], poly[:-1, 1], facecolor=ec, alpha=alpha, zorder=2)
    ax1.plot(poly[:, 0], poly[:, 1], color=ec, ls=ls, lw=lw, zorder=3)
    cx, cy = poly[:-1].mean(axis=0)
    label_centers.append((cx, cy, 1.35 if "p(" in lab else 0.78, 0.55))
    ax1.text(cx, cy, lab, ha="center", va="center", fontsize=7.5, color=ec,
             bbox={"facecolor": "white", "alpha": 0.85, "edgecolor": "none", "pad": 0.6}, zorder=5)

# Draw substrate dots, omitting those under the basis key or cell labels
pts = np.array([p for p in grid_pts.values()
                if xlim[0] + 0.1 <= p[0] <= xlim[1] - 0.1 and ylim[0] + 0.1 <= p[1] <= ylim[1] - 0.1])
keep = ~((pts[:, 0] < -2.1) & (pts[:, 1] < -1.3))
for cx, cy, rx, ry in label_centers:
    keep &= ~((np.abs(pts[:, 0] - cx) < rx) & (np.abs(pts[:, 1] - cy) < ry))
ax1.scatter(pts[keep, 0], pts[keep, 1], s=5.5, c="#B8BFC7", lw=0, zorder=1)

key_o = np.array([-3.55, -3.05])
for v in (A[:, 0] * 0.85, A[:, 1] * 0.85):
    ax1.annotate("", xy=key_o + v, xytext=key_o,
                 arrowprops={"arrowstyle": "-|>", "lw": 0.75, "color": "#222222", "mutation_scale": 6},
                 zorder=6)
ax1.text(*(key_o + A[:, 0] * 0.85 + [0.14, 0.0]), r"$\mathbf{a}_1$", va="center", ha="left",
         fontsize=7.5, color="#222222", zorder=7)
ax1.text(*(key_o + A[:, 1] * 0.85 + [0.06, 0.12]), r"$\mathbf{a}_2$", va="bottom", ha="left",
         fontsize=7.5, color="#222222", zorder=7)
ax1.set_xlim(*xlim)
ax1.set_ylim(*ylim)
ax1.set_aspect("equal")
ax1.axis("off")
ax1.set_title("Real-space cells", fontsize=8, pad=4)

# (b) Three (2x1) domains by colour/shape and (c) Observed pattern = p(2x2)
xy_int = np.array([q_cart(k) for k in sorted(ints)])
for ax in (ax2, ax3):
    circ = mpatches.Circle((0, 0), RAD + 0.08, fill=False, ec="#CBD2D9", ls="--", lw=0.65, zorder=0)
    ax.add_patch(circ)
    ax.scatter(xy_int[:, 0], xy_int[:, 1], s=22, c="#CBD2D9", edgecolors="#7B8794", linewidths=0.45, zorder=2)
    ax.set_xlim(-2.12, 2.12)
    ax.set_ylim(-2.12, 2.12)
    ax.set_aspect("equal")
    ax.axis("off")

for s, c, m in zip(dom_spots, PALETTE, MARKERS):
    xy = np.array([q_cart(k) for k in sorted(s - ints)])
    ax2.scatter(xy[:, 0], xy[:, 1], s=20, facecolors=c, edgecolors="white", marker=m, linewidths=0.35, zorder=3)
ax2.set_title(r"Three $(2\times 1)$ domains", fontsize=8, pad=4)

xy_t = np.array([q_cart(k) for k in sorted(target - ints)])
ax3.scatter(xy_t[:, 0], xy_t[:, 1], s=13, c="#1A1A1A", lw=0, zorder=3)
ax3.set_title(r"Observed = $p(2\times 2)$", fontsize=8, pad=4)

handles = [
    Line2D([0], [0], marker="o", color="none", mfc="#CBD2D9", mec="#7B8794", ms=5, mew=0.45, label="Substrate"),
    Line2D([0], [0], marker=MARKERS[0], color="none", mfc=PALETTE[0], mec="white", ms=5.5, label=r"$D_1$"),
    Line2D([0], [0], marker=MARKERS[1], color="none", mfc=PALETTE[1], mec="white", ms=5.5, label=r"$D_2$"),
    Line2D([0], [0], marker=MARKERS[2], color="none", mfc=PALETTE[2], mec="white", ms=5.5, label=r"$D_3$"),
    Line2D([0], [0], marker="o", color="none", mfc="#1A1A1A", mec="none", ms=4.5, label=r"$p(2\times 2)$ spots"),
]
fig.legend(handles=handles, loc="lower center", ncol=5, frameon=False, fontsize=7.2,
           handletextpad=0.3, columnspacing=0.9, bbox_to_anchor=(0.50, 0.01))

fig.subplots_adjust(left=0.01, right=0.99, top=0.86, bottom=0.14)
for x, lab in ((0.015, "(a)"), (0.355, "(b)"), (0.685, "(c)")):
    fig.text(x, 0.96, lab, fontsize=9, ha="left", va="top")

assert_no_overlap(fig)
OUT.parent.mkdir(exist_ok=True)
fig.savefig(OUT, metadata={"CreationDate": None, "ModDate": None})
print(f"{OUT.name}: {len(target)} spots in |q| <= {RAD}|b1|; checks passed")
