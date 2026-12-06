"""Independent exact machinery for the counterexample search to the classification theorem.

Written from the definitions only; shares no code with ../derivation_a_checks/ or ../exact_mimics/.

Conventions used here:
  * A sublattice S of Lambda = Z^2 is stored as its unique column HNF (a, b, d): basis columns
    (a, 0) and (b, d), a, d > 0, 0 <= b < a, index N = a*d.
  * A point group G is a finite set of integer matrices P acting on real-space column vectors.
  * Dual torus T = Q^2/Z^2. H(S) = {x in T : s . x in Z for all s in S}  (= S*/Z^2), |H(S)| = N.
    P acts on T by P^{-T}, so H(P S) = P^{-T} H(S).
  * Overlay Ov_G(S) = union over P in G of P^{-T} H(S).
  * All points are stored as integer pairs (u, v) meaning (u/e, v/e) mod 1 with e = exponent of H(S).
    No floating point is used in any equality test.
"""

from __future__ import annotations

from math import gcd

import numpy as np

# ---------------------------------------------------------------------------------------------
# integer 2x2 matrices as ((p, q), (r, s)); acting on column vectors (x, y)


def mmul(A, B):
    return (
        (A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
        (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]),
    )


def det(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def inv_transpose(P):
    """P^{-T} for P in GL(2,Z) (det +-1), exact."""
    dt = det(P)
    assert dt in (1, -1)
    (p, q), (r, s) = P
    # P^{-1} = (1/dt) [[s,-q],[-r,p]] ; transpose -> [[s,-r],[-q,p]]
    return ((s * dt, -r * dt), (-q * dt, p * dt))


def apply(P, v):
    return (P[0][0] * v[0] + P[0][1] * v[1], P[1][0] * v[0] + P[1][1] * v[1])


I2 = ((1, 0), (0, 1))
NEG = ((-1, 0), (0, -1))


def close_group(gens):
    G = {I2}
    frontier = [I2]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                x = mmul(h, g)
                if x not in G:
                    G.add(x)
                    new.append(x)
        frontier = new
    return frozenset(G)


def matpow_order(P):
    k, X = 1, P
    while X != I2:
        X = mmul(P, X)
        k += 1
    return k


# ---------------------------------------------------------------------------------------------
# lattices


def hnf_from_vectors(vs):
    """Column HNF (a, b, d) of the lattice spanned by integer column vectors vs (rank 2)."""
    px = py = 0
    qx = 0
    for vx, vy in vs:
        while vy != 0:
            t = py // vy
            px, py, vx, vy = vx, vy, px - t * vx, py - t * vy
        qx = gcd(qx, abs(vx))
    if py < 0:
        py, px = -py, -px
    assert qx > 0 and py > 0, "rank-deficient generating set"
    return (qx, px % qx, py)


def lat_index(lat):
    return lat[0] * lat[2]


def lat_act(P, lat):
    a, b, d = lat
    return hnf_from_vectors([apply(P, (a, 0)), apply(P, (b, d))])


def lat_vectors(lat):
    a, b, d = lat
    return [(a, 0), (b, d)]


def lat_scale(m, lat):
    a, b, d = lat
    return hnf_from_vectors([(m * a, 0), (m * b, m * d)])


def lat_sum(*lats):
    vs = []
    for l in lats:
        vs += lat_vectors(l)
    return hnf_from_vectors(vs)


def lat_contains(lat, v):
    a, b, d = lat
    x, y = v
    if y % d:
        return False
    return (x - (y // d) * b) % a == 0


def lat_subset(S, L):
    """S subset of L ?"""
    return all(lat_contains(L, v) for v in lat_vectors(S))


def orbit(lat, G):
    return {lat_act(P, lat) for P in G}


def canon(lat, G):
    return min(lat_act(P, lat) for P in G)


def all_sublattices(n):
    out = []
    for a in range(1, n + 1):
        if n % a == 0:
            d = n // a
            for b in range(a):
                out.append((a, b, d))
    return out


_div_cache: dict[int, list[int]] = {}


def divisors(n):
    r = _div_cache.get(n)
    if r is None:
        r = [k for k in range(1, int(n**0.5) + 1) if n % k == 0]
        r = sorted(set(r + [n // k for k in r]))
        _div_cache[n] = r
    return r


def exponent(lat):
    a, b, d = lat
    return a * d // gcd(gcd(a, b), d)


# ---------------------------------------------------------------------------------------------
# dual torus points


def h_points(lat):
    """(e, X, Y): H(lat) as points (X/e, Y/e) of T, e = exponent; X, Y int64 arrays, |H| = index."""
    a, b, d = lat
    g = gcd(gcd(a, b), d)
    e = a * d // g
    # H(S) = {u/e : B^T u = 0 mod e}; the lattice of such u is e B^{-T} Z^2, spanned by
    # (d, -b)/g and (0, a)/g  (B = [[a, b],[0, d]], B^T^{-1} = 1/(ad) [[d,0],[-b,a]]).
    a2, b2, d2 = hnf_from_vectors([(d // g, -b // g), (0, a // g)])
    assert e % a2 == 0 and e % d2 == 0
    i = np.arange(e // a2, dtype=np.int64)
    j = np.arange(e // d2, dtype=np.int64)
    X = ((i[:, None] * a2 + j[None, :] * b2) % e).ravel()
    Y = np.broadcast_to((j * d2 % e)[None, :], (len(i), len(j))).ravel()
    assert len(X) == a * d
    return e, X, Y


def overlay(lat, Gd, return_e=True):
    """Ov_G(lat) as sorted unique int64 codes x*e + y (x, y in [0, e)). Gd = list of P^{-T}."""
    e, X, Y = h_points(lat)
    parts = []
    for M in Gd:
        xx = (M[0][0] * X + M[0][1] * Y) % e
        yy = (M[1][0] * X + M[1][1] * Y) % e
        parts.append(xx * e + yy)
    return e, np.unique(np.concatenate(parts))


def dual_group(G):
    return [inv_transpose(P) for P in G]


def ov_key(lat, Gd):
    import hashlib

    e, ov = overlay(lat, Gd)
    return (e, hashlib.sha256(ov.tobytes()).hexdigest())


# ---------------------------------------------------------------------------------------------
# complete partner search


def partner_search(lat, G, Gd=None, canon_cache=None):
    """All S' (as HNF) with Ov_G(S') = Ov_G(lat) and S' not G-equivalent to lat.

    Complete over ALL sublattices S' of Z^2, by two elementary necessary conditions only:
      (i)  H(S') is contained in Ov_G(S') = Ov_G(lat), and every element of Ov_G(lat) has order
           dividing e = exp H(lat); so H(S') is a subgroup of T[e], i.e. e*Z^2 is inside S'.
      (ii) |H(S')| <= |Ov_G(lat)|.
    Every candidate K (a subgroup of T[e]) is tested exactly: K subset of Ov, then Ov_G(K) == Ov
    as sets of integer pairs mod e.  Returns (list of distinct G-orbit reps of partners, n_candidates).
    """
    if Gd is None:
        Gd = dual_group(G)
    e, ov = overlay(lat, Gd)
    ovset = set(ov.tolist())
    nov = len(ov)
    mine = canon(lat, G)
    partners = {}
    ncand = 0
    divs = divisors(e)
    for a in divs:
        for d in divs:
            if a * d * nov < e * e:  # |K| = e^2/(a d) must be <= |Ov|
                continue
            step = a // gcd(a, e // d)
            for b in range(0, a, step):
                ncand += 1
                # generators of K = L_K / eZ^2, L_K = span{(a,0),(b,d)}
                if (a % e) * e not in ovset:
                    continue
                if ((b % e) * e + (d % e)) not in ovset:
                    continue
                i = np.arange(e // a, dtype=np.int64)
                j = np.arange(e // d, dtype=np.int64)
                X = ((i[:, None] * a + j[None, :] * b) % e).ravel()
                Y = np.broadcast_to((j * d % e)[None, :], (len(i), len(j))).ravel()
                codes = X * e + Y
                pos = np.searchsorted(ov, codes)
                pos[pos == nov] = 0
                if not np.all(ov[pos] == codes):
                    continue
                # K subset of Ov. Overlay of K inside T[e]:
                parts = []
                for M in Gd:
                    xx = (M[0][0] * X + M[0][1] * Y) % e
                    yy = (M[1][0] * X + M[1][1] * Y) % e
                    parts.append(xx * e + yy)
                ovk = np.unique(np.concatenate(parts))
                if len(ovk) != nov or not np.array_equal(ovk, ov):
                    continue
                # S' = dual of K: basis (e/a, -e b/(a d)), (0, e/d)
                sp = hnf_from_vectors([(e // a, -(e * b) // (a * d)), (0, e // d)])
                assert lat_index(sp) == len(X)
                c = canon(sp, G)
                if c != mine:
                    partners[c] = sp
    return sorted(partners), ncand


# ---------------------------------------------------------------------------------------------
# independent brute-force (Fraction) overlay for cross-checking the machinery on small indices


def overlay_bruteforce(lat, G):
    """Set of ((num, den), (num, den)) reduced fraction pairs. Exact, slow: only for index <= ~40."""
    from fractions import Fraction

    a, b, d = lat
    N = a * d
    cols = [(a, 0), (b, d)]
    H = set()
    for i in range(N):
        for j in range(N):
            x, y = Fraction(i, N), Fraction(j, N)
            if all((c[0] * x + c[1] * y).denominator == 1 for c in cols):
                H.add((x, y))
    out = set()
    for P in G:
        (p, q), (r, s) = inv_transpose(P)
        for x, y in H:
            out.add(((p * x + q * y) % 1, (r * x + s * y) % 1))
    return out


def overlay_fractions_from_codes(lat, Gd):
    from fractions import Fraction

    e, ov = overlay(lat, Gd)
    return {(Fraction(int(c) // e, e) % 1, Fraction(int(c) % e, e) % 1) for c in ov}


# ---------------------------------------------------------------------------------------------
# point groups: all subgroups of the hexagonal and square holohedries, up to conjugacy there


HEX_R6 = ((1, -1), (1, 0))  # order 6, metric [[2,-1],[-1,2]] (a1, a2 at 120 deg)
HEX_M1 = ((0, 1), (1, 0))  # mirror a1 <-> a2
HEX_M2 = ((1, -1), (0, -1))  # a1 -> a1, a2 -> -a1-a2
SQ_R4 = ((0, -1), (1, 0))
SQ_MX = ((1, 0), (0, -1))


def metric_ok(P, g):
    PT = ((P[0][0], P[1][0]), (P[0][1], P[1][1]))
    return mmul(mmul(PT, g), P) == g


def _subgroups(hol):
    hol = list(hol)
    subs = {frozenset([I2])}
    for x in hol:
        subs.add(close_group([x]))
        for y in hol:
            subs.add(close_group([x, y]))
    return subs


def _conj_classes(subs, hol):
    def inv(P):
        dt = det(P)
        return ((P[1][1] * dt, -P[0][1] * dt), (-P[1][0] * dt, P[0][0] * dt))

    seen, reps = set(), []
    for H in sorted(subs, key=lambda s: (len(s), sorted(s))):
        if H in seen:
            continue
        cls = {frozenset(mmul(mmul(h, P), inv(h)) for P in H) for h in hol}
        seen |= cls
        reps.append(H)
    return reps


def describe(G):
    rots = [P for P in G if det(P) == 1]
    mirs = [P for P in G if det(P) == -1]
    has3 = any(matpow_order(P) == 3 for P in G)
    return f"|G|={len(G)} rot={len(rots)} mir={len(mirs)} C3={'Y' if has3 else 'N'}"


def make_groups():
    """Named groups. Hexagonal-lattice subgroups (D6 classes) and square-lattice (D4 classes).
    Together with GL(2,Z)-conjugacy these realise all 13 plane-group point-group arithmetic classes."""
    gh = ((2, -1), (-1, 2))
    hexhol = close_group([HEX_R6, HEX_M1])
    assert len(hexhol) == 12 and all(metric_ok(P, gh) for P in hexhol)
    assert metric_ok(HEX_M2, gh) and HEX_M2 in hexhol and mmul(NEG, HEX_M1) in hexhol
    sqhol = close_group([SQ_R4, SQ_MX])
    assert len(sqhol) == 8
    out = {}
    R3 = mmul(HEX_R6, HEX_R6)
    named_hex = {
        "hex:3": close_group([R3]),
        "hex:6": close_group([HEX_R6]),
        "hex:3m1": close_group([R3, HEX_M1]),  # mirror swapping a1,a2
        "hex:31m": close_group([R3, mmul(NEG, HEX_M1)]),  # the other mirror class: -M1
        "hex:6mm": hexhol,
    }
    # check naming: for 3m1 the mirrors; just require distinct groups
    assert len({named_hex["hex:3m1"], named_hex["hex:31m"]}) == 2
    out.update(named_hex)
    seen = set(named_hex.values())
    for k, H in enumerate(_conj_classes(_subgroups(hexhol), hexhol)):
        if H not in seen and not any(H == c for c in seen):
            out[f"hex:sub{k}[{describe(H)}]"] = H
            seen.add(H)
    for k, H in enumerate(_conj_classes(_subgroups(sqhol), sqhol)):
        out[f"sq:sub{k}[{describe(H)}]"] = H
    return out


def rho_of(G):
    for P in sorted(G):
        if matpow_order(P) == 3:
            return P
    return None


def rho_invariant_lattices(R, vmax):
    """Distinct lattices Zv + Z R v for v in [-vmax, vmax]^2 (all rho-invariant L: Z[omega] is a PID)."""
    out = set()
    for x in range(-vmax, vmax + 1):
        for y in range(-vmax, vmax + 1):
            if (x, y) != (0, 0):
                v = (x, y)
                out.add(hnf_from_vectors([v, apply(R, v)]))
    return sorted(out, key=lambda l: (lat_index(l), l))


def index2_sublattices(L):
    a, b, d = L
    l1, l2 = (a, 0), (b, d)
    two = lambda v: (2 * v[0], 2 * v[1])
    add = lambda u, v: (u[0] + v[0], u[1] + v[1])
    subs = {
        hnf_from_vectors([two(l1), l2]),
        hnf_from_vectors([l1, two(l2)]),
        hnf_from_vectors([add(l1, l2), two(l2)]),
    }
    assert len(subs) == 3 and all(lat_index(s) == 2 * lat_index(L) for s in subs)
    return sorted(subs)


def predicted_in_family(lat, R):
    """Independent test of 'lat is G-equivalent to 2L, or to an index-2 sublattice of L, L rho-invariant'
    (G-equivalence is irrelevant because <rho> is normal in G, so the property is G-invariant).
    Case A: lat = 2L with R L = L  <=> lat inside 2Z^2, lat/2 R-invariant  <=> R lat = lat and lat in 2Z^2.
    Case B: L' := lat + R lat + R^2 lat has index 2 over lat (then R L' = L', lat has index 2 in L')."""
    a, b, d = lat
    if lat_act(R, lat) == lat and a % 2 == 0 and b % 2 == 0 and d % 2 == 0:
        return "2L"
    R2 = mmul(R, R)
    Lp = lat_sum(lat, lat_act(R, lat), lat_act(R2, lat))
    if lat_index(lat) == 2 * lat_index(Lp):
        return "index2"
    return None
