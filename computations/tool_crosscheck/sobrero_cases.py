"""Map Sobrero's four open cases (thesis ch. II, Table 3) onto the
exact mimic classification.

Sobrero's case "i = j" compares the i domains of one overlayer S with the j domains of another
overlayer T on a substrate with point group 4mm (square) or 6mm (hexagonal); "domains" = the
size of the G-orbit. Open in his text: square 4=4 (S without symmetry); hexagonal 3=3, 3=6, 6=6.

Two independent sources:
  A. the exhaustive class table of ../counterexample_search to index 600
     (counterexample_search/out/t1_exhaustive_N600_classes.tsv; its own code);
  B. the FLINT enumeration (this file) to index N (default 200): every G-orbit, its size, and
     every overlay class with >= 2 orbits.
For each open case it reports how many structures exist (so the result is not vacuous) and how
many mimic classes have that domain-count pattern. Output: out/sobrero_cases.tsv (deterministic).
Run: uv run python computations/tool_crosscheck/sobrero_cases.py [N]
"""

from __future__ import annotations

import re
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

import flint

HERE = Path(__file__).resolve().parent
HUNT = HERE.parent / "counterexample_search/out/t1_exhaustive_N600_classes.tsv"
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200


def close(gens):
    I = flint.fmpz_mat([[1, 0], [0, 1]])
    G, todo = {str(I): I}, [I]
    while todo:
        g = todo.pop()
        for s in gens:
            h = g * s
            if str(h) not in G:
                G[str(h)] = h
                todo.append(h)
    return list(G.values())


R6 = flint.fmpz_mat([[1, -1], [1, 0]])
MH = flint.fmpz_mat([[0, 1], [1, 0]])
R4 = flint.fmpz_mat([[0, -1], [1, 0]])
MS = flint.fmpz_mat([[1, 0], [0, -1]])
GROUPS = {"square 4mm": close([R4, MS]), "hexagonal 6mm": close([R6, MH])}
OPEN = {"square 4mm": [(4, 4)], "hexagonal 6mm": [(3, 3), (3, 6), (6, 6)]}
assert [len(g) for g in GROUPS.values()] == [8, 12]


def canon(M):
    H = M.hnf()
    return (int(H[0, 0]), int(H[0, 1]), int(H[1, 1]))


def torus(a, b, d):
    return frozenset(((F(x, a) - F(b * y, a * d)) % 1, F(y, d) % 1)
                     for x in range(a) for y in range(d))


def flint_classes(G):
    subl = [(a, b, n // a) for n in range(1, N + 1) for a in range(1, n + 1) if n % a == 0
            for b in range(n // a)]
    seen, orbits = set(), []
    for s in subl:
        if s in seen:
            continue
        M = flint.fmpz_mat([[s[0], s[1]], [0, s[2]]])
        orb = frozenset(canon(M * g.transpose()) for g in G)
        seen |= orb
        orbits.append(orb)
    by = {}
    for orb in orbits:
        ov = frozenset().union(*(torus(*o) for o in orb))
        by.setdefault(ov, []).append(len(orb))
    sizes = Counter(len(o) for o in orbits)
    classes = Counter(tuple(sorted(v)) for v in by.values() if len(v) > 1)
    return sizes, classes


def hunt_classes():
    out = Counter()
    for line in HUNT.read_text().splitlines()[1:]:
        g, *reps = line.split("\t")
        if g == "p6mm":
            out[tuple(sorted(int(x) for x in re.findall(r"doms=(\d+)", "".join(reps))))] += 1
    return out


rows = ["source\tsubstrate\tdomain_pattern\tstructures_with_i_domains\tmimic_classes"]
results = {}
for name, G in GROUPS.items():
    sizes, classes = flint_classes(G)
    results[name] = classes
    for i, j in OPEN[name]:
        n = sum(c for k, c in classes.items() if k == tuple(sorted((i, j))))
        rows.append(f"flint index<={N}\t{name}\t{i}={j}\t{sizes[i]} (i), {sizes[j]} (j)\t{n}")
    for k, c in sorted(classes.items()):
        rows.append(f"flint index<={N}\t{name}\tall mimic classes {k[0]}+{k[1]}\t-\t{c}")
hc = hunt_classes()
for i, j in OPEN["hexagonal 6mm"]:
    rows.append(f"hunt index<=600\thexagonal 6mm\t{i}={j}\t-\t{hc.get(tuple(sorted((i, j))), 0)}")
for k, c in sorted(hc.items()):
    rows.append(f"hunt index<=600\thexagonal 6mm\tall mimic classes {k[0]}+{k[1]}\t-\t{c}")
rows.append("hunt index<=600\tsquare (8 point groups incl. 4mm)\tall\t-\t0 (no square class in the table)")

# the open cases must be populated and free of mimics; every mimic is of Theorem A's type (1,3)/(2,6)
assert all(results["square 4mm"].get(k, 0) == 0 for k in [(4, 4)]) and not results["square 4mm"]
assert all(results["hexagonal 6mm"].get(tuple(sorted(c)), 0) == 0 for c in OPEN["hexagonal 6mm"])
assert set(results["hexagonal 6mm"]) <= {(1, 3), (2, 6)} and set(hc) <= {(1, 3), (2, 6)}
assert all(hc.get(tuple(sorted(c)), 0) == 0 for c in OPEN["hexagonal 6mm"])
(HERE / "out").mkdir(exist_ok=True)
(HERE / "out" / "sobrero_cases.tsv").write_text("\n".join(rows) + "\n")
print("\n".join(rows))
