# ruff: noqa  (check script of derivation B)
"""Computational check (not a proof): for every overlay class with >1 G-orbit, verify
it is exactly {orbit of 2L, orbit of an index-2 sublattice S' of L}, L C3-invariant.
Also report the number of G-domains of S' and of 2L (3 vs 6 claim)."""
import sys
from collections import defaultdict
from h2enum import *

def inL(v, lat):
    a, b, d = lat
    if v[1] % d: return False
    y = v[1] // d
    return (v[0] - y * b) % a == 0

def hnf_of(cols):
    """HNF (a,b,d) of lattice spanned by integer column vectors cols (list of 2-vectors)."""
    # lattice = Z-span; compute via gcd on second coordinate
    vs = [tuple(c) for c in cols]
    # reduce second coordinates by Euclid
    vs = [v for v in vs if v != (0, 0)]
    while True:
        nz = [v for v in vs if v[1] != 0]
        if len(nz) <= 1:
            break
        nz.sort(key=lambda v: abs(v[1]))
        p = nz[0]
        for i, v in enumerate(vs):
            if v is not p and v[1] != 0 and v != p:
                q = v[1] // p[1]
                vs[i] = (v[0] - q * p[0], v[1] - q * p[1])
        vs = [v for v in vs if v != (0, 0)]
    nz = [v for v in vs if v[1] != 0]
    z = [v for v in vs if v[1] == 0]
    from math import gcd
    a = 0
    for v in z: a = gcd(a, abs(v[0]))
    p = nz[0]
    d = abs(p[1]); b = p[0] if p[1] > 0 else -p[0]
    if a == 0:
        raise ValueError("not full rank")
    b %= a
    return (a, b, d)

def gimg(g, lat):
    a, b, d = lat
    c1 = (g[0][0] * a, g[1][0] * a)
    c2 = (g[0][0] * b + g[0][1] * d, g[1][0] * b + g[1][1] * d)
    return hnf_of([c1, c2])

def is_loeschian(m):
    return any(x * x + x * y + y * y == m for x in range(-60, 61) for y in range(-60, 61))

def run(gname, N):
    G = gen_group(GROUPS[gname])
    by_overlay = defaultdict(dict)
    for n in range(1, N + 1):
        for lat in sublattices(n):
            a, b, d = lat
            pts, nn = dual_points(a, b, d)
            images = frozenset(apply_dual(pts, nn, g) for g in G)
            ov = frozenset().union(*images)
            by_overlay[ov].setdefault(images, []).append(lat)
    nclasses = 0; bad = 0
    domcount = defaultdict(int)
    for ov, orbs in by_overlay.items():
        if len(orbs) < 2: continue
        nclasses += 1
        # each orbit's sublattice members (real-space) via G action on reps
        orbl = []
        for images, reps in orbs.items():
            lat0 = reps[0]
            orb = {gimg(g, lat0) for g in G}
            orbl.append(orb)
        ok = len(orbl) == 2
        if ok:
            big, small = sorted(orbl, key=lambda o: -(next(iter(o))[0] * next(iter(o))[2]))
            n_big = next(iter(big))[0] * next(iter(big))[2]
            n_small = next(iter(small))[0] * next(iter(small))[2]
            ok = (n_big == 2 * n_small) and n_big % 4 == 0
            S = next(iter(big))
            if ok:
                a, b, d = S
                ok = all(x % 2 == 0 for x in (a, b, d))
            if ok:
                L = (a // 2, b // 2, d // 2)
                m = L[0] * L[2]
                ok = is_loeschian(m)
                # C3-invariance of L
                C3m = [g for g in G if g == C3 or g == mul(C3, C3)]
                ok = ok and all(gimg(g, L) == L for g in C3m)
                # some element of the small orbit lies in L with index 2
                ok = ok and any(all(inL(v, L) for v in ((s[0], 0), (s[1], s[2]))) for s in small)
                chiral = any(gimg(g, L) != L for g in G)
                domcount[(len(small), len(big), chiral)] += 1
        if not ok:
            bad += 1
    return len(G), nclasses, bad, dict(domcount)

if __name__ == "__main__":
    N = int(sys.argv[1])
    for gname in GROUPS:
        print(gname, run(gname, N), flush=True)
