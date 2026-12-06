# ruff: noqa  (check script of derivation B)
"""Computational checks of individual lemmas used in the hand proof (not the proof itself)."""
from math import gcd
from h2enum import GROUPS, gen_group, inv_T, mul, I, neg, det
from check_family import gimg, is_loeschian

def dual_action(G):
    return sorted({inv_T(g) for g in G})

def lines(p):  # P^1(Z/p) as normalised primitive vectors mod p, p prime
    return [(1, t) for t in range(p)] + [(0, 1)]

def norm_line(v, p):
    x, y = v[0] % p, v[1] % p
    if x:
        inv = pow(x, -1, p); return (1, (y * inv) % p)
    return (0, 1)

def transitive_on_lines(G, p):
    H = dual_action(G)
    L = lines(p)
    seen = {L[0]}; fr = [L[0]]
    while fr:
        new = []
        for v in fr:
            for h in H:
                w = norm_line((h[0][0] * v[0] + h[0][1] * v[1], h[1][0] * v[0] + h[1][1] * v[1]), p)
                if w not in seen: seen.add(w); new.append(w)
        fr = new
    return len(seen) == len(L), len(seen)

print("== (L1) transitivity of the dual point-group action on the p+1 lines of P[p] ==")
for name, gens in GROUPS.items():
    G = gen_group(gens)
    res = {p: transitive_on_lines(G, p)[0] for p in (2, 3, 5, 7, 11, 13)}
    print(f"{name:6s} |G|={len(G):2d} transitive for p: {[p for p, t in res.items() if t]}")

# cyclic subgroups of order 4 in (Z/4)^2 = primitive vectors mod 4 up to units {1,3}
def cyc4():
    out = set()
    for x in range(4):
        for y in range(4):
            if (x % 2, y % 2) != (0, 0):
                out.add(frozenset({(0, 0), (x, y), ((2 * x) % 4, (2 * y) % 4), ((3 * x) % 4, (3 * y) % 4)}))
    return out
C4 = cyc4()
print("\n#cyclic subgroups of order 4 in (Z/4)^2 =", len(C4))
def act(h, C):
    return frozenset(((h[0][0] * x + h[0][1] * y) % 4, (h[1][0] * x + h[1][1] * y) % 4) for x, y in C)
print("\n== (L2) every mirror (det -1, order 2) fixes some cyclic subgroup of order 4, and Lemma M (c=2) ==")
for name in ("3m1", "31m", "6mm"):
    G = gen_group(GROUPS[name]); H = dual_action(G)
    mirrors = [h for h in H if det(h) == -1 and mul(h, h) == I]
    allfix = all(any(act(m, C) == C for C in C4) for m in mirrors)
    # Lemma M: if m fixes the involution 2x of C=<x> then m fixes C
    ok = True
    for m in mirrors:
        for C in C4:
            x = next(v for v in C if v not in {(0, 0)} and (2 * v[0] % 4, 2 * v[1] % 4) != (0, 0))
            inv = ((2 * x[0]) % 4, (2 * x[1]) % 4)
            minv = ((m[0][0] * inv[0] + m[0][1] * inv[1]) % 4, (m[1][0] * inv[0] + m[1][1] * inv[1]) % 4)
            if minv == inv and act(m, C) != C: ok = False
    # orbit sizes of H on C4
    orbs = {frozenset(act(h, C) for h in H) for C in C4}
    print(f"{name}: #mirrors in dual group={len(mirrors)}, each fixes some order-4 cyclic subgroup: {allfix}; Lemma M(c=2) holds: {ok}; orbit sizes on the 6 cyclic order-4 subgroups: {sorted(len(o) for o in orbs)}")

print("\n== (L3) C3-invariant sublattices of the hexagonal lattice: count vs #ideals of norm n ==")
from h2enum import sublattices, C3
def chi(d): return 0 if d % 3 == 0 else (1 if d % 3 == 1 else -1)
bad = 0
for n in range(1, 61):
    inv_count = sum(1 for lat in sublattices(n) if gimg(C3, lat) == lat)
    sig = sum(1 for _ in sublattices(n))
    formula = sum(chi(d) for d in range(1, n + 1) if n % d == 0)
    lo = is_loeschian(n)
    if inv_count != formula or (inv_count > 0) != lo: bad += 1
    if n in (1, 3, 4, 7, 9, 12, 13, 21, 25, 49 // 1 if n == 49 else 0) or inv_count != formula:
        print(f"n={n:3d}: sublattices={sig:3d}, C3-invariant={inv_count}, sum_(d|n) chi(d)={formula}, n Loeschian={lo}")
print("mismatches (n<=60):", bad)
