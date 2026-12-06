# ruff: noqa  (check script of derivation A)
"""Computational checks of individual lemmas (exact integer arithmetic). Not proofs."""
import sys
import numpy as np

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from enum_mimics import GROUPS, HAS_C3, R60, dual_inv_T, sublattices, image  # noqa: E402

# Lemma E: max G-orbit size of lines in T[p] = F_p^2 (dual action), vs number of lines p+1.
print("Lemma E: (group, p, max orbit of a line, p+1, transitive?)")
for gname, G in GROUPS.items():
    Q = [dual_inv_T(P) % 1 if False else dual_inv_T(P) for P in G]
    for p in [2, 3, 5, 7, 11, 13]:
        lines = [(1, 0)] + [(a, 1) for a in range(p)]

        def canon(v):
            v = (v[0] % p, v[1] % p)
            for s in range(1, p):
                w = ((v[0] * s) % p, (v[1] * s) % p)
                if w in lines:
                    return w
            raise RuntimeError(v)
        best = max(len({canon(tuple(q @ np.array(l))) for q in Q}) for l in lines)
        trans = best == p + 1
        if trans or p == 2:
            print(f"  {gname:8s} p={p:2d} max_orbit={best} lines={p + 1} transitive={trans}")

# Lemma F: x of order 4, t in T[2] not in <2x>: is g<x> = <x+t> for some g in G?
print("Lemma F: groups where some g maps <x> (order 4) to <x+t>, t in T[2]\\<2x>:")
for gname, G in GROUPS.items():
    Q = [dual_inv_T(P) for P in G]
    hits = 0
    for v in [(a, b) for a in range(4) for b in range(4)]:
        x = np.array(v)
        if np.all(x % 2 == 0):
            continue  # order < 4
        cyc = {tuple((k * x) % 4) for k in range(4)}
        for w in [(1, 0), (0, 1), (1, 1)]:
            t = 2 * np.array(w)  # t = w/2 written over denominator 4
            if tuple(t % 4) in cyc:
                continue
            target = {tuple((k * (x + t)) % 4) for k in range(4)}
            if any({tuple((k * (q @ x)) % 4) for k in range(4)} == target for q in Q):
                hits += 1
    print(f"  {gname:8s} hits={hits}")

# (d): number of C3-invariant sublattices of index n vs sum_{d|n} chi_{-3}(d); Loeschian check.
R120 = R60 @ R60
chi = lambda d: 0 if d % 3 == 0 else (1 if d % 3 == 1 else -1)  # noqa: E731
lo = {a * a + a * b + b * b for a in range(0, 12) for b in range(0, 12)}
bad = []
for n in range(1, 61):
    cnt = sum(1 for L in sublattices(n) if image(R120, L) == L)
    pred = sum(chi(d) for d in range(1, n + 1) if n % d == 0)
    if cnt != pred or (cnt > 0) != (n in lo):
        bad.append((n, cnt, pred))
print("(d) index 1..60: mismatches (n, count, sum chi):", bad)
print("    C3-invariant counts n<=50:",
      [(n, sum(1 for L in sublattices(n) if image(R120, L) == L)) for n in range(1, 51)
       if any(image(R120, L) == L for L in sublattices(n))])
