# ruff: noqa  (check script of derivation B)
"""Exact brute-force check for H2 (computational check only, NOT a proof).

Substrate Lambda = Z^2 (columns = lattice vectors in substrate basis).
G = finite subgroup of GL2(Z) acting on column vectors x -> g x.
Sublattice S of index n <-> Hermite normal form basis (a,0),(b,d), a*d=n, 0<=b<a.
Dual S* mod Z^2: finite subgroup of (Q/Z)^2 of order n.  (gS)* = g^{-T} S*.
Overlay O(S) = union_{g in G} g^{-T} (S*/Z^2).  G-orbit of S = {gS}.
All arithmetic is integer / Fraction; no floats.
"""
from math import gcd
from itertools import product
import sys
from collections import defaultdict

I = ((1, 0), (0, 1))
def mul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)) for i in range(2))
def neg(A):
    return tuple(tuple(-x for x in r) for r in A)
def det(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]
def inv_T(A):
    d = det(A)
    assert abs(d) == 1
    # inverse transpose of unimodular integer matrix
    inv = ((A[1][1] * d, -A[0][1] * d), (-A[1][0] * d, A[0][0] * d))
    return ((inv[0][0], inv[1][0]), (inv[0][1], inv[1][1]))
def gen_group(gens):
    G = {I}
    frontier = [I]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                k = mul(g, h)
                if k not in G:
                    G.add(k); new.append(k)
        frontier = new
    return sorted(G)

R6 = ((1, -1), (1, 0))      # hex lattice (a1,a2 at 120 deg): rotation by 60 deg
C3 = mul(R6, R6)
SW = ((0, 1), (1, 0))       # hex: mirror swapping a1<->a2 ; centred-rect: mirror
MX = ((1, 0), (0, -1))      # rect / square mirror
R4 = ((0, -1), (1, 0))
M1 = neg(I)
GROUPS = {
    "1": [I], "2": [M1],
    "m_p": [MX], "m_c": [SW],
    "2mm_p": [MX, M1], "2mm_c": [SW, M1],
    "3": [C3], "3m1": [C3, SW], "31m": [C3, neg(SW)],
    "4": [R4], "4mm": [R4, MX],
    "6": [R6], "6mm": [R6, SW],
}

def red(u, v, n):
    u %= n; v %= n
    g = gcd(gcd(u, v), n)
    return (u // g, v // g, n // g)

def dual_points(a, b, d):
    """S = <(a,0),(b,d)>, columns; S* = B^{-T} Z^2, B=[[a,b],[0,d]].  Return set of
    reduced points (u,v,den) representing the group S*/Z^2 (order a*d)."""
    n = a * d
    # B^{-1} = 1/n [[d,-b],[0,a]];  B^{-T} = 1/n [[d,0],[-b,a]]; columns: (d,-b)/n, (0,a)/n
    gens = [(d, -b), (0, a)]
    pts = {(0, 0)}
    frontier = [(0, 0)]
    while frontier:
        new = []
        for p in frontier:
            for gg in gens:
                q = ((p[0] + gg[0]) % n, (p[1] + gg[1]) % n)
                if q not in pts:
                    pts.add(q); new.append(q)
        frontier = new
    assert len(pts) == n, (a, b, d, len(pts))
    return pts, n

def apply_dual(pts, n, g):
    gi = inv_T(g)
    out = set()
    for (u, v) in pts:
        x = gi[0][0] * u + gi[0][1] * v
        y = gi[1][0] * u + gi[1][1] * v
        out.add(red(x, y, n))
    return frozenset(out)

def sublattices(n):
    for a in range(1, n + 1):
        if n % a == 0:
            d = n // a
            for b in range(a):
                yield (a, b, d)

def analyse(gname, nlist, verbose=True):
    G = gen_group(GROUPS[gname])
    by_overlay = defaultdict(dict)   # overlay -> {orbitkey: (rep, index)}
    for n in nlist:
        for (a, b, d) in sublattices(n):
            pts, nn = dual_points(a, b, d)
            images = frozenset(apply_dual(pts, nn, g) for g in G)  # orbit as set of point-sets
            ov = frozenset().union(*images)
            by_overlay[ov].setdefault(images, ((a, b, d), n))
    mimic = []
    for ov, orbs in by_overlay.items():
        if len(orbs) > 1:
            mimic.append(sorted(v for v in orbs.values()))
    return len(G), mimic

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 49
    for gname in GROUPS:
        order, mimic = analyse(gname, range(1, N + 1))
        idx = sorted({tuple(sorted(x[1] for x in m)) for m in mimic})
        print(f"G={gname:6s} |G|={order:2d} indices<= {N}: #overlay-classes with >1 orbit = {len(mimic)}; index tuples = {idx}")
