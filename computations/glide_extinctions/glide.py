"""Glide-line extinctions vs the overlay coincidences of Theorem A Exact integers only.

Model: see README.md. Lattice/group helpers (HNF, h_points, close_group) are imported read-only from
../counterexample_search/h2lib.py; everything about glides, patterns and overlays is here.

A *pattern* is (S, glide) with S in HNF (a,b,d) (basis columns (a,0),(b,d)) and glide None or (sigma, lam).
One domain's observed beam set: S*  minus the extinct beams of its glide. Everything lives in the plane
(not the torus): extinct beams lie on the fixed line of sigma^{-T}, so the overlay is determined by
  (i)  the off-line part = the torus set H(S_g) (every coset x+Z^2 has off-line points), and
  (ii) for each reflection line u (primitive integer vector in reciprocal units), the set of t mod 1
       with t*u observed (periodic under t -> t+1 because u in Z^2 lies in every S*).
Two overlays are equal iff (i) and (ii) agree.  brute_window() re-derives the same thing by a direct
grid enumeration with the extinction predicate applied beam by beam, as an independent check.
"""

from __future__ import annotations

import os
import sys
from math import gcd, lcm

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "counterexample_search"))
import h2lib as H

I2, NEG = H.I2, H.NEG
D = lcm(*range(1, 65))  # common denominator for all index <= 64 data (ints, no floats)


def minv(P):
    dt = H.det(P)
    return ((P[1][1] * dt, -P[0][1] * dt), (-P[1][0] * dt, P[0][0] * dt))


def madd(A, B, s=1):
    return tuple(tuple(A[i][j] + s * B[i][j] for j in range(2)) for i in range(2))


def groups():
    hexhol = H.close_group([H.HEX_R6, H.HEX_M1])
    R3 = H.mmul(H.HEX_R6, H.HEX_R6)
    return {
        "p6mm": hexhol,
        "p3m1": H.close_group([R3, H.HEX_M1]),
        "p31m": H.close_group([R3, H.mmul(NEG, H.HEX_M1)]),
        "p3": H.close_group([R3]),
        "p6": H.close_group([H.HEX_R6]),
        "p4mm": H.close_group([H.SQ_R4, H.SQ_MX]),
        "p2mm": H.close_group([NEG, H.SQ_MX]),
    }


def reflections(G):
    return sorted(P for P in G if H.det(P) == -1 and H.mmul(P, P) == I2)


def line_u(sig):
    """Primitive integer u spanning the fixed line of sigma^{-T} (reciprocal units), canonical sign."""
    Q = madd(H.inv_transpose(sig), I2, -1)
    r = Q[0] if Q[0] != (0, 0) else Q[1]
    g = gcd(abs(r[0]), abs(r[1]))
    u = (-r[1] // g, r[0] // g)
    if u[0] < 0 or (u[0] == 0 and u[1] < 0):
        u = (-u[0], -u[1])
    assert H.apply(Q, u) == (0, 0)
    return u


def lines_of(G):
    return sorted({line_u(s) for s in reflections(G)})


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1]


def transport(S, gl, g):
    S2 = H.lat_act(g, S)
    if gl is None:
        return S2, None
    sg, lam = gl
    return S2, (H.mmul(H.mmul(g, sg), minv(g)), H.apply(g, lam))


def parts(S, gl, lines):
    """Observed beams of ONE domain: (torus frozenset scaled by D, per-line frozensets of scaled t mod 1)."""
    e, X, Y = H.h_points(S)
    f = D // e
    T = frozenset((x * f, y * f) for x, y in zip(X.tolist(), Y.tolist()))
    a, b, d = S
    s1, s2 = (a, 0), (b, d)
    out = []
    for u in lines:
        gu = gcd(abs(dot(u, s1)), abs(dot(u, s2)))
        assert gu and D % gu == 0
        js = range(gu)
        if gl is not None and line_u(gl[0]) == u:
            m = dot(u, gl[1])
            # extinct iff t*m in 1/2 + Z with t = j/gu  <=>  (2 j m) % (2 gu) == gu
            js = [j for j in js if (2 * j * m) % (2 * gu) != gu]
        out.append(frozenset(j * (D // gu) for j in js))
    return T, tuple(out)


def canon_parts(p):
    return (tuple(sorted(p[0])), tuple(tuple(sorted(s)) for s in p[1]))


def pattern_info(S, gl, G, lines):
    """(equivalence key, overlay signature) of the pattern under domain group G."""
    ps = [parts(*transport(S, gl, g), lines) for g in G]
    key = min(canon_parts(p) for p in ps)
    T = frozenset().union(*(p[0] for p in ps))
    L = tuple(frozenset().union(*(p[1][i] for p in ps)) for i in range(len(lines)))
    return key, canon_parts((T, L))


def lattice_reps(n):
    a, _b, d = n
    return [(x, y) for y in range(d) for x in range(a)]


def patterns_of(S, G):
    """None plus every distinct-extinction glide (sigma, lam) that S admits (sigma S = S, lam + sigma lam in S)."""
    out = [None]
    for sg in reflections(G):
        if H.lat_act(sg, S) != S:
            continue
        for lam in lattice_reps(S):
            sl = H.apply(sg, lam)
            if H.lat_contains(S, (lam[0] + sl[0], lam[1] + sl[1])):
                out.append((sg, lam))
    return out


def classes_to(G, bound, name):
    """All pattern classes with index(S) <= bound.  Returns dict key -> record, in a deterministic order."""
    lines = lines_of(G)
    recs = {}
    seen_S = set()
    for n in range(1, bound + 1):
        for S in H.all_sublattices(n):
            Sc = H.canon(S, G)
            if Sc in seen_S:
                continue
            seen_S.add(Sc)
            base = canon_parts(parts(Sc, None, lines))
            for gl in patterns_of(Sc, G):
                # a glide whose single-domain pattern equals the plain one is a pure mirror: same as None
                if gl is not None and canon_parts(parts(Sc, gl, lines)) == base:
                    continue
                key, ov = pattern_info(Sc, gl, G, lines)
                if key not in recs:
                    recs[key] = {"S": Sc, "gl": gl, "N": H.lat_index(Sc), "ov": ov, "plain": ov[0], "key": key}
    return recs


def beam_str(u, j_scaled):
    from fractions import Fraction as F

    t = F(j_scaled, D)
    return f"t={t} along u={u}  (beam = ({t * u[0]}, {t * u[1]}) in substrate reciprocal units, mod nothing)"


# ----------------------------------------------------------------------------------------------
# independent brute-force check: explicit beams in the window [-W, W]^2, predicate applied per beam


def brute_window(S, gl, G, W):
    """frozenset of beams (i*D//N, j*D//N) in the overlay with |coords| <= W, all grids over N = index(S)."""
    N = H.lat_index(S)
    ii = np.arange(-W * N, W * N + 1, dtype=np.int64)
    I, J = np.meshgrid(ii, ii, indexing="ij")
    I, J = I.ravel(), J.ravel()
    beams = set()
    for g in G:
        S2, gl2 = transport(S, gl, g)
        a, b, d = S2
        ok = ((I * a) % N == 0) & ((I * b + J * d) % N == 0)  # p . s in Z for both basis vectors
        if gl2 is not None:
            sg, lam = gl2
            M = H.inv_transpose(sg)
            fixed = (M[0][0] * I + M[0][1] * J == I) & (M[1][0] * I + M[1][1] * J == J)
            half = (2 * (I * lam[0] + J * lam[1]) - N) % (2 * N) == 0
            ok &= ~(fixed & half)
        f = D // N
        for i, j in zip(I[ok].tolist(), J[ok].tolist()):
            beams.add((i * f, j * f))
    return frozenset(beams)
