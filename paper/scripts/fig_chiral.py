"""Figure 2: chiral partial-domain coincidence (hexagonal substrate, point group 6mm), smallest case.
L = (sqrt7 x sqrt7)R19.1 = (3 + omega) Z[omega], index 7: invariant under the 120 deg rotation,
not under the mirror (chiral). If only one mirror domain of 2L (index 28) is present, its spots
equal those of the three rotational domains of the index-2 sublattices of L (index 14), i.e. 3 of
the 6 domains of that overlayer under 6mm. The mirror enantiomer 2(sigma L) adds further spots.

Asserted before drawing (exact arithmetic): [Lambda:L] = 7; rho L = L; sigma L != L; the three
index-2 sublattices of L are permuted by rho and lie in the 6mm orbit (size 6) of one of them;
Sp(2L) = union of their spot sets; Sp(2 sigma L) != Sp(2L); no single domain gives Sp(2L).
Conventions as fig_anchor.py; style: figstyle.py (three-panel layout).
Run: uv run python manuscripts/P1/scripts/fig_chiral.py
"""

from fractions import Fraction as F
from itertools import product
from math import atan2, degrees, sqrt
from pathlib import Path

import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np
from figstyle import MARKERS, PALETTE, RC, STYLES, WIDTH_IN, assert_no_overlap
from matplotlib.lines import Line2D

OUT = Path(__file__).resolve().parents[1] / "figures" / "chiral_partial_domains.pdf"
A = np.array([[1.0, -0.5], [0.0, sqrt(3) / 2]])
B = 2 * np.pi * np.linalg.inv(A).T
R3 = ((0, -1), (1, -1))  # 120 deg rotation, lattice basis
SIG = ((0, 1), (1, 0))   # mirror exchanging a1, a2
R6 = ((1, -1), (1, 0))   # 60 deg rotation


def mul(X, Y):
    return tuple(tuple(sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def T(M):
    return ((M[0][0], M[1][0]), (M[0][1], M[1][1]))


def det(M):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def hnf(M):
    (p, q), (r, s) = M
    while r:
        t = p // r
        p, q, r, s = r, s, p - t * r, q - t * s
    if p < 0:
        p, q = -p, -q
    d = abs(det(M)) // p
    return (p, q % d, d)


def act(M, g):  # domain g S of the row lattice of M (fig_anchor convention: M g^T)
    return mul(M, T(g))


def spots(M, r=14):
    (a, b), (c, d) = M
    D = F(det(M))
    Mi = ((d / D, -b / D), (-c / D, a / D))
    return {(Mi[0][0] * x + Mi[0][1] * y, Mi[1][0] * x + Mi[1][1] * y)
            for x, y in product(range(-r, r + 1), repeat=2)}


def q_cart(k):
    v = B @ np.array([float(k[0]), float(k[1])])
    return v / np.linalg.norm(B[:, 0])


def close(gens):
    G, todo = {((1, 0), (0, 1))}, [((1, 0), (0, 1))]
    while todo:
        g = todo.pop()
        for s in gens:
            h = mul(g, s)
            if h not in G:
                G.add(h)
                todo.append(h)
    return G


G6MM = close([R6, SIG])
L = ((3, 1), (-1, 2))  # rows: alpha = 3 + omega and alpha*omega = -1 + 2 omega
L2 = ((6, 2), (-2, 4))
sL = act(L, SIG)
sL2 = act(L2, SIG)
subs = [((6, 2), (-1, 2)), ((3, 1), (-2, 4)), ((2, 3), (6, 2))]  # <2l1,l2>, <l1,2l2>, <l1+l2,2l1>
assert det(L) == 7 and hnf(act(L, R3)) == hnf(L) and hnf(sL) != hnf(L)
assert all(abs(det(S)) == 14 for S in subs) and len({hnf(S) for S in subs}) == 3
assert {hnf(act(S, R3)) for S in subs} == {hnf(S) for S in subs}
orbit = {hnf(act(subs[0], g)) for g in G6MM}
assert len(orbit) == 6 and {hnf(S) for S in subs} <= orbit
ang = degrees(atan2(*(A @ np.array(L[0], float))[::-1]))
assert abs(ang - 19.1066) < 1e-3, ang

RAD = 0.6
inside = lambda k: np.linalg.norm(q_cart(k)) <= RAD + 1e-9
target = {k for k in spots(L2) if inside(k)}
doms = [{k for k in spots(S) if inside(k)} for S in subs]
mirror = {k for k in spots(sL2) if inside(k)}
assert set().union(*doms) == target and all(d != target for d in doms)
assert mirror != target
ints = {k for k in target if k[0].denominator == 1 and k[1].denominator == 1}
spL = {k for k in spots(L) if inside(k)} - ints
_cnt = {k: sum(k in d for d in doms) for k in target - ints}
assert {k for k, n in _cnt.items() if n == 3} == spL and set(_cnt.values()) == {1, 3}

plt.rcParams.update(RC)
fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(WIDTH_IN, 2.50), gridspec_kw={"wspace": 0.12})


def verts(M):
    v1, v2 = A @ np.array(M[0], float), A @ np.array(M[1], float)
    return np.array([[0, 0], v1, v1 + v2, v2, [0, 0]])


def layout(rows, gap=1.5):
    placed, y = [], 0.0
    for row in rows:
        x, h = 0.0, 0.0
        for item in row:
            v = verts(item[0])
            want = np.array([x - v[:, 0].min(), y - v[:, 1].max()])
            o = A @ np.round(np.linalg.solve(A, want))
            placed.append((v + o, item))
            x = (v + o)[:, 0].max() + gap
            h = max(h, np.ptp(v[:, 1]))
        y -= h + gap
    return placed


rows = [
    [(L2, "#1A1A1A", "-", 1.15, 0.08, r"$2L$"),
     (sL2, "#6B7280", (0, (2, 1.5)), 1.05, 0.06, r"$2\sigma L$")],
    [(subs[0], PALETTE[0], STYLES[0], 1.05, 0.12, r"$D_1$"),
     (subs[1], PALETTE[1], STYLES[1], 1.05, 0.12, r"$D_2$"),
     (subs[2], PALETTE[2], STYLES[2], 1.15, 0.12, r"$D_3$")],
]
cells = layout(rows, gap=1.5)
allv = np.vstack([v for v, _ in cells])
lo, hi = allv.min(0) - 0.9, allv.max(0) + 0.9
pts = np.array([A @ np.array([m, n]) for m, n in product(range(-35, 36), repeat=2)])
pts = pts[(pts[:, 0] > lo[0]) & (pts[:, 0] < hi[0]) & (pts[:, 1] > lo[1]) & (pts[:, 1] < hi[1])]

keep = np.ones(len(pts), dtype=bool)
for v, (_, ec, ls, lw, alpha, lab) in cells:
    ax1.fill(v[:-1, 0], v[:-1, 1], facecolor=ec, alpha=alpha, zorder=2)
    ax1.plot(v[:, 0], v[:, 1], color=ec, ls=ls, lw=lw, zorder=3)
    cx, cy = v[:-1].mean(axis=0)
    rx = 1.65 if "sigma" in lab else 1.25
    keep &= ~((np.abs(pts[:, 0] - cx) < rx) & (np.abs(pts[:, 1] - cy) < 0.95))
    ax1.text(cx, cy, lab, ha="center", va="center", fontsize=7, color=ec,
             bbox={"facecolor": "white", "alpha": 0.85, "edgecolor": "none", "pad": 0.5}, zorder=5)
ax1.scatter(pts[keep, 0], pts[keep, 1], s=0.9, c="#C5CBD3", lw=0, zorder=1)
ax1.set_xlim(lo[0], hi[0])
ax1.set_ylim(lo[1], hi[1])
ax1.set_aspect("equal")
ax1.axis("off")
ax1.set_title("Real-space cells", fontsize=8, pad=4)

# (b) One enantiomer: 2L = D1 u D2 u D3; (c) With mirror enantiomer (+2 sigma L)
xy_int = np.array([q_cart(k) for k in sorted(ints)])
for ax in (ax2, ax3):
    circ = mpatches.Circle((0, 0), RAD + 0.025, fill=False, ec="#CBD2D9", ls="--", lw=0.65, zorder=0)
    ax.add_patch(circ)
    ax.scatter(xy_int[:, 0], xy_int[:, 1], s=22, c="#CBD2D9", edgecolors="#7B8794", linewidths=0.45, zorder=2)
    ax.set_xlim(-0.67, 0.67)
    ax.set_ylim(-0.67, 0.67)
    ax.set_aspect("equal")
    ax.axis("off")

for s, c, m in zip(doms, PALETTE, MARKERS):
    xy = np.array([q_cart(k) for k in sorted(s - ints - spL)])
    ax2.scatter(xy[:, 0], xy[:, 1], s=20, facecolors=c, edgecolors="white", marker=m, linewidths=0.35, zorder=3)
xy_L = np.array([q_cart(k) for k in sorted(spL)])
ax2.scatter(xy_L[:, 0], xy_L[:, 1], s=26, facecolors="none", edgecolors="#1A1A1A", marker="h", linewidths=0.8, zorder=3)
ax2.set_title(r"One enantiomer ($2L = D_1 \cup D_2 \cup D_3$)", fontsize=8, pad=4)

xy_t = np.array([q_cart(k) for k in sorted(target - ints)])
ax3.scatter(xy_t[:, 0], xy_t[:, 1], s=13, c="#1A1A1A", lw=0, zorder=3)
extra = np.array([q_cart(k) for k in sorted(mirror - target)])
ax3.scatter(extra[:, 0], extra[:, 1], s=17, c=PALETTE[1], marker="x", linewidths=0.85, zorder=4)
ax3.set_title(r"With mirror ($+2\sigma L$)", fontsize=8, pad=4)

handles = [
    Line2D([0], [0], marker=MARKERS[0], color="none", mfc=PALETTE[0], mec="white", ms=5, label=r"$D_1$"),
    Line2D([0], [0], marker=MARKERS[1], color="none", mfc=PALETTE[1], mec="white", ms=5, label=r"$D_2$"),
    Line2D([0], [0], marker=MARKERS[2], color="none", mfc=PALETTE[2], mec="white", ms=5, label=r"$D_3$"),
    Line2D([0], [0], marker="h", color="none", mfc="none", mec="#1A1A1A", ms=5.5, mew=0.8, label=r"$L$ (shared)"),
    Line2D([0], [0], marker="o", color="none", mfc="#1A1A1A", mec="none", ms=4, label=r"$2L$ spots"),
    Line2D([0], [0], marker="x", color="none", mec=PALETTE[1], ms=4.5, mew=0.85, label=r"$2\sigma L$ extra"),
]
fig.legend(handles=handles, loc="lower center", ncol=6, frameon=False, fontsize=7.0,
           handletextpad=0.25, columnspacing=0.75, bbox_to_anchor=(0.50, 0.01))

fig.subplots_adjust(left=0.01, right=0.99, top=0.83, bottom=0.14)
for x, lab in ((0.01, "(a)"), (0.34, "(b)"), (0.675, "(c)")):
    fig.text(x, 0.98, lab, fontsize=9, ha="left", va="top")

assert_no_overlap(fig)
OUT.parent.mkdir(exist_ok=True)
fig.savefig(OUT, metadata={"CreationDate": None, "ModDate": None})
print(f"{OUT.name}: angle {ang:.2f} deg; {len(target)} spots of 2L in |q| <= {RAD}|b1|, "
      f"{len(mirror - target)} extra from the mirror enantiomer; checks passed")
