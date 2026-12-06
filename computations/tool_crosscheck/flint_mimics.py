"""Independent cross-check of the exact single-structure mimic counts of ../exact_mimics (index <= N).
Canonical sublattice form from FLINT's HNF (not the Hermite form of exact_mimics.py); torus points as exact Fractions.
Sublattice = rowspace(M); point op S (A S = R A) sends rowspace(M) to rowspace(M S^T).
Pattern H_M = {M^-1 v mod 1}. Mimic class = >= 2 G-orbits with equal overlay (union of H)."""
import sys
from fractions import Fraction as F

import flint

N = int(sys.argv[1]) if len(sys.argv) > 1 else 49


def close(gens):
    I = flint.fmpz_mat([[1, 0], [0, 1]])
    G, frontier = {str(I): I}, [I]
    while frontier:
        g = frontier.pop()
        for s in gens:
            h = g * s
            if str(h) not in G:
                G[str(h)] = h
                frontier.append(h)
    return list(G.values())


R6 = flint.fmpz_mat([[1, -1], [1, 0]])   # 60 deg on a1=(1,0), a2=(-1/2, sqrt3/2)
MH = flint.fmpz_mat([[0, 1], [1, 0]])    # mirror swapping a1, a2
R4 = flint.fmpz_mat([[0, -1], [1, 0]])
MS = flint.fmpz_mat([[1, 0], [0, -1]])
GROUPS = {  # keys = (lattice, group) labels of ../exact_mimics/counts.csv
    ("hexagonal", "3"): close([R6 * R6]), ("hexagonal", "6"): close([R6]),
    ("hexagonal", "6mm[0,30,60,90,120,150]"): close([R6, MH]),
    ("hexagonal", "31m[0,60,120]"): close([R6 * R6, MH]),  # swap mirror: line at 60 deg
    ("square", "4"): close([R4]), ("square", "4mm[0,45,90,135]"): close([R4, MS]),
    ("square", "m[0]"): close([MS]),
}


def canon(M):
    H = M.hnf()
    return (int(H[0, 0]), int(H[0, 1]), int(H[1, 1]))


def torus(a, b, d):  # M = [[a,b],[0,d]], M^-1 = [[1/a, -b/(ad)], [0, 1/d]]
    return frozenset(((F(x, a) - F(b * y, a * d)) % 1, F(y, d) % 1)
                     for x in range(a) for y in range(d))


subl = [(a, b, n // a) for n in range(1, N + 1) for a in range(1, n + 1) if n % a == 0
        for b in range(n // a)]
pts = {s: torus(*s) for s in subl}
print(f"# sublattices index<={N}: {len(subl)}")
print("lattice\tgroup\torder\torbits\tclasses")
for name, G in GROUPS.items():
    seen, overlay_of = set(), {}
    for s in subl:
        if s in seen:
            continue
        M = flint.fmpz_mat([[s[0], s[1]], [0, s[2]]])
        orb = {canon(M * g.transpose()) for g in G}
        seen |= orb
        overlay_of[min(orb)] = frozenset().union(*(pts[o] for o in orb))
    by_overlay = {}
    for rep, ov in overlay_of.items():
        by_overlay.setdefault(ov, []).append(rep)
    classes = [v for v in by_overlay.values() if len(v) > 1]
    print(f"{name[0]}\t{name[1]}\t{len(G)}\t{len(overlay_of)}\t{len(classes)}")
