# ruff: noqa  (check script of derivation A)
"""Exhaustive mimic search (computational check only, exact integer arithmetic).

Substrate lattice Z^2 (coordinates in the substrate basis). A superlattice S of index N is
given by its unique basis rows (a, b), (0, d), a*d = N, 0 <= b < d (Park-Madden M with these rows).
Dual (reciprocal) group H(S) = {x in Q^2 : M x in Z^2} / Z^2, stored as integer numerators over
its exponent e. A real-space point operation P (integer matrix, v -> P v on coordinate columns)
acts on reciprocal coordinates by P^{-T}. Overlay O(S) = union over g in G of g H(S).
Mimic: two superlattices with equal overlay that are not in the same G-orbit.
Usage: python enum_mimics.py NMAX_ALL NMAX_C3
"""
import sys
from math import gcd
import numpy as np

I = np.eye(2, dtype=np.int64)
R60 = np.array([[1, -1], [1, 0]])        # hex basis a1, a2 at 120 deg
SH = np.array([[1, -1], [0, -1]])        # hex mirror fixing a1
R90 = np.array([[0, -1], [1, 0]])
SX = np.array([[1, 0], [0, -1]])         # axial mirror (p-type)
SD = np.array([[0, 1], [1, 0]])          # diagonal mirror (c-type)


def close(gens):
    els = [I.copy()]
    seen = {I.tobytes()}
    frontier = [I.copy()]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = g @ x
                if y.tobytes() not in seen:
                    seen.add(y.tobytes())
                    els.append(y)
                    new.append(y)
        frontier = new
    return els


GROUPS = {
    "1": close([I]), "2": close([-I]), "m(p)": close([SX]), "m(c)": close([SD]),
    "m(hex)": close([SH]), "2mm(p)": close([-I, SX]), "2mm(c)": close([-I, SD]),
    "2mm(hex)": close([-I, SH]), "4": close([R90]), "4mm": close([R90, SX]),
    "3": close([R60 @ R60]), "3m1": close([R60 @ R60, SH]), "31m": close([R60 @ R60, R60 @ SH]),
    "6": close([R60]), "6mm": close([R60, SH]),
}
HAS_C3 = {"3", "3m1", "31m", "6", "6mm"}


def dual_inv_T(P):
    det = int(round(np.linalg.det(P)))
    adj = np.array([[P[1, 1], -P[0, 1]], [-P[1, 0], P[0, 0]]])
    return (adj * det).T  # P^{-1} = adj/det, det = +-1


def sublattices(N):
    for a in range(1, N + 1):
        if N % a == 0:
            d = N // a
            for b in range(d):
                yield (a, b, d)


def dual_group(a, b, d):
    """Return (e, sorted int64 array of codes x1*e+x2) for H(S)."""
    N = a * d
    m, k = np.meshgrid(np.arange(a), np.arange(d), indexing="ij")
    X1 = (m * d - b * k).ravel() % N
    X2 = (k * a).ravel() % N
    g = N
    for v in np.concatenate([X1, X2]).tolist():
        g = gcd(g, v)
    e = N // g
    return e, np.stack([X1 // g, X2 // g])


def key(e, pts):
    codes = np.unique((pts[0] % e) * e + (pts[1] % e))
    return (e, codes.tobytes())


def run(gname, nmax):
    G = GROUPS[gname]
    Q = [dual_inv_T(P) for P in G]
    overlay_classes = {}   # overlay key -> {orbit key: example HNF}
    for N in range(1, nmax + 1):
        for (a, b, d) in sublattices(N):
            e, pts = dual_group(a, b, d)
            imgs = [key(e, q @ pts) for q in Q]
            orbit = frozenset(imgs)
            ov = np.unique(np.concatenate([np.frombuffer(k[1], dtype=np.int64) for k in orbit]))
            okey = (e, ov.tobytes())
            overlay_classes.setdefault(okey, {}).setdefault(orbit, (a, b, d))
    return {k: v for k, v in overlay_classes.items() if len(v) > 1}


def lattice_of(a, b, d):
    return np.array([[a, b], [0, d]])


def in_lattice(v, abd):
    a, b, d = abd
    x, y = int(v[0]), int(v[1])
    if x % a:
        return False
    t = x // a
    return (y - t * b) % d == 0


def contained(L1, L2):
    """L1 subset L2 (both HNF triples)."""
    a, b, d = L1
    return in_lattice((a, b), L2) and in_lattice((0, d), L2)


def eq(L1, L2):
    return L1 == L2


def all_sub(nmax):
    return [s for N in range(1, nmax + 1) for s in sublattices(N)]


def image(P, abd):
    a, b, d = abd
    v1 = P @ np.array([a, b])
    v2 = P @ np.array([0, d])
    N = a * d
    # find HNF of lattice spanned by v1, v2 among sublattices of index N
    for s in sublattices(N):
        if in_lattice(v1, s) and in_lattice(v2, s):
            return s
    raise RuntimeError


def predicted(gname, nmax):
    """Predicted mimic pairs: (2L, (1x2) on L) for C3-invariant L with 4[L] <= nmax."""
    G = GROUPS[gname]
    R120 = R60 @ R60
    out = []
    for N in range(1, nmax // 4 + 1):
        for L in sublattices(N):
            if image(R120, L) != L:
                continue
            a, b, d = L
            twoL = (2 * a, 2 * b % (2 * d), 2 * d)
            # one (1x2) on L: sublattice spanned by l1, 2 l2 with l1=(a,b), l2=(0,d)
            v1, v2 = np.array([a, b]), np.array([0, 2 * d])
            for s in sublattices(2 * N):
                if in_lattice(v1, s) and in_lattice(v2, s):
                    one_by_two = s
            chiral = any(image(P, L) != L for P in G)
            out.append((L, twoL, one_by_two, chiral))
    return out


if __name__ == "__main__":
    nall, nc3 = int(sys.argv[1]), int(sys.argv[2])
    for gname in GROUPS:
        nmax = nc3 if gname in HAS_C3 else nall
        found = run(gname, nmax)
        print(f"G={gname:8s} index<= {nmax}: {len(found)} overlay classes with >1 G-orbit")
        if gname in HAS_C3:
            pred = predicted(gname, nmax)
            # every found class must be exactly {orbit(2L), orbit((1x2) on L)} for a predicted L
            G = GROUPS[gname]
            pred_sets = {}
            for (L, twoL, s12, chiral) in pred:
                o1 = frozenset(image(P, twoL) for P in G)
                o2 = frozenset(image(P, s12) for P in G)
                pred_sets[frozenset([o1, o2])] = (L, chiral, len(o1), len(o2))
            found_sets = set()
            for okey, orbits in found.items():
                sets = frozenset(frozenset(image(P, rep) for P in G) for rep in orbits.values())
                found_sets.add(sets)
            ok_sub = found_sets <= set(pred_sets)
            ok_sup = set(pred_sets) <= found_sets
            print(f"   predicted classes: {len(pred_sets)}; found subset of predicted: {ok_sub};"
                  f" predicted subset of found: {ok_sup}")
            idx = sorted({L[0] * L[2] for (L, *_r) in pred})
            print(f"   [L] values: {idx}")
            ch = sorted({(L[0] * L[2], c, n1, n2) for (L, c, n1, n2) in pred_sets.values()})
            print(f"   ([L], chiral, #domains 2L, #domains (1x2)): {ch}")
        else:
            for okey, orbits in list(found.items())[:5]:
                print("   example:", list(orbits.values()))
