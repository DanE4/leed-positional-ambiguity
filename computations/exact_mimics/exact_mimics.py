"""Exact (eps = 0) position mimics of LEED superstructures on the reciprocal torus T = R^2/Z^2.

Written from the mathematics. Run: uv run python computations/exact_mimics/exact_mimics.py
Deterministic (no RNG, no timestamps or paths in the table files); the manifest holds run time.

DEFINITIONS (repeated at the top of SUMMARY.md)
 * Substrate basis (a1, a2); real-space sublattice L = integer row span of M (2x2, det = +-n,
   n = index). Convention A_super = A M^T. Sublattices of index n are in
   bijection with Hermite normal forms [[a, b], [0, d]], a*d = n, a, d > 0, 0 <= b < d
   (sigma(n) of them): one representative per sublattice.
 * Torus pattern H_M = Z^2 M^-T / Z^2 = {M^-1 v mod 1 : v in Z^2}, a group of order n. All
   arithmetic is integer: a point is stored as numerators over D = lcm(1..49).
 * Point group G: a set of integer matrices S (fractional coordinates, A S = R A). S maps the
   sublattice rowspace(M) to rowspace(M S^T). The domain set of M is its G-orbit of
   sublattices; the overlay of an orbit is the union of H over it.
 * Single-structure mimic: two G-orbits (index <= 49 each) with equal overlay.
 * Two-phase mimic: configurations = one orbit, or an unordered pair of distinct orbits (all
   index <= 16). A class is a set of >= 2 configurations with equal overlay, at least one a
   pair. Pairs where one orbit's overlay lies inside the other's (the pair equals a member)
   are "absorbed" and excluded (counted separately); otherwise the pair would mimic its own
   member trivially.
"""

from __future__ import annotations

import csv
import hashlib
import json
import sys
import time
from collections import defaultdict
from itertools import combinations_with_replacement
from math import atan2, cos, degrees, isqrt, lcm, sin, sqrt
from pathlib import Path

import numpy as np

from leedamb import kinematic

HERE = Path(__file__).resolve().parent
OUT = HERE / "out"
NMAX_SINGLE, NMAX_PAIR = 49, 16
D = lcm(*range(1, NMAX_SINGLE + 1))

LATTICES = {  # name -> (A with columns a1, a2, allow centred Wood labels)
    "square": (np.eye(2), True),
    "rectangular": (np.diag([1.0, 1.3]), True),  # b/a = 1.3, generic
    "centred_rectangular": (np.array([[1.0, 1.0], [0.7, -0.7]]), True),  # primitive a1=(1,.7), a2=(1,-.7)
    "hexagonal": (np.array([[1.0, -0.5], [0.0, sqrt(3) / 2]]), False),  # a1 along x, a2 at 120 deg
}


# ---------------------------------------------------------------- sublattices, orbits, torus
def hnf(M) -> tuple[int, int, int]:
    """Canonical (a, b, d) of the row lattice of a 2x2 integer matrix of nonzero det."""
    (p, q), (r, s) = [[int(x) for x in row] for row in M]
    while r:
        t = p // r
        p, q, r, s = r, s, p - t * r, q - t * s
    # rows are now (p, q) and (0, s)
    return _norm(p, q, s)


def _norm(a, b, d):
    if a < 0:
        a, b = -a, -b
    d = abs(d)
    return a, b % d, d


def sublattices(n: int):
    return [(a, b, n // a) for a in range(1, n + 1) if n % a == 0 for b in range(n // a)]


def torus(h) -> frozenset:
    """H_M as integer numerators over D."""
    a, b, d = h
    n = a * d
    pts = {(((i * d - j * b) % n) * (D // n), ((j * a) % n) * (D // n)) for i in range(n) for j in range(n)}
    assert len(pts) == n
    return frozenset(pts)


def torus_bruteforce(h) -> frozenset:
    """Second construction: h in (1/n)Z^2/Z^2 with M h integral (dual-lattice definition)."""
    a, b, d = h
    n = a * d
    return frozenset(
        (x * (D // n), y * (D // n))
        for x in range(n) for y in range(n)
        if (a * x + b * y) % n == 0 and (d * y) % n == 0
    )


def orbit(h, ops) -> frozenset:
    M = np.array([[h[0], h[1]], [0, h[2]]])
    return frozenset(hnf(M @ np.asarray(s).T) for s in ops)


# ------------------------------------------------------------------------------- groups
def _mirror_angle(A, S):
    R = A @ S @ np.linalg.inv(A)
    phi = degrees(0.5 * atan2(R[1, 0], R[0, 0])) - degrees(atan2(A[1, 0], A[0, 0]))
    return round(phi % 180, 1) % 180 + 0.0


def _closure(gens):
    G = {(1, 0, 0, 1)}
    todo = [np.eye(2, dtype=int)]
    while todo:
        x = todo.pop()
        for g in gens:
            y = np.array(g).reshape(2, 2) @ x
            if tuple(y.ravel()) not in G:
                G.add(tuple(y.ravel()))
                todo.append(y)
    return frozenset(G)


def group_name(A, G):
    mats = [np.array(e).reshape(2, 2) for e in G]
    rots = sum(round(np.linalg.det(m)) == 1 for m in mats)
    mirrors = sorted(_mirror_angle(A, m) for m in mats if round(np.linalg.det(m)) == -1)
    if not mirrors:
        return str(rots), ""
    if rots == 1:
        name = "m"
    elif rots == 3:
        name = "3m1" if 90.0 in mirrors else "31m"
    else:
        name = f"{rots}mm"
    return name, ",".join(f"{x:g}" for x in mirrors)


def subgroup_classes(A):
    """All subgroups of the lattice holohedry, one per conjugacy class (conjugation by the
    holohedry maps the mimic structure of one onto the other), as (label, sorted S list)."""
    hol = [tuple(o.ravel()) for o in kinematic.lattice_ops(A)]
    subs = {_closure(g) for r in range(3) for g in combinations_with_replacement(hol, r)}
    inv = {e: tuple(np.round(np.linalg.inv(np.array(e).reshape(2, 2))).astype(int).ravel()) for e in hol}

    def conj(H, g):
        gm, gi = np.array(g).reshape(2, 2), np.array(inv[g]).reshape(2, 2)
        return frozenset(tuple((gm @ np.array(h).reshape(2, 2) @ gi).ravel()) for h in H)

    out, seen = [], set()
    for H in sorted(subs, key=lambda H: (len(H), sorted(H))):
        if H in seen:
            continue
        cls = {conj(H, g) for g in hol}
        seen |= cls
        rep = min(cls, key=lambda K: (sorted(_mirror_angle(A, np.array(e).reshape(2, 2)) for e in K
                                              if round(np.linalg.det(np.array(e).reshape(2, 2))) == -1), sorted(K)))
        name, ang = group_name(A, rep)
        ops = [np.array(e).reshape(2, 2) for e in sorted(rep, key=lambda e: (e != (1, 0, 0, 1), e))]
        out.append((name + (f"[{ang}]" if ang else ""), ops))
    return out


# ------------------------------------------------------------------------------ Wood labels
def _fmt_len(q):
    s = isqrt(q)
    if s * s == q:
        return str(s)
    c = max(c for c in range(1, s + 1) if q % (c * c) == 0)
    r = q // (c * c)
    return f"{c if c > 1 else ''}√{r}"


def _member(h, u, v):
    a, b, d = h
    return u % a == 0 and (v - (u // a) * b) % d == 0


def wood_label(A, h, allow_c, K=12):
    """Best Wood notation (rotation-only, A_super = R A diag(m, n)) of the lattice with HNF h, or None.
    Cosmetic: found with floats, never used for equality tests."""
    a1, a2 = A[:, 0], A[:, 1]
    l1, l2 = np.linalg.norm(a1), np.linalg.norm(a2)
    th = atan2(a1[0] * a2[1] - a1[1] * a2[0], a1 @ a2)
    rot = lambda t: np.array([[cos(t), -sin(t)], [sin(t), cos(t)]])
    idx = h[0] * h[2]
    Ai = np.linalg.inv(A)
    found = []
    for kind, N in (("p", idx), ("c", 2 * idx)) if allow_c else (("p", idx),):
        for u in range(-K, K + 1):
            for v in range(-K, K + 1):
                if (u, v) == (0, 0) or not _member(h, u, v):
                    continue
                w = A @ np.array([u, v], float)
                for role in (1, 2):
                    if role == 1:
                        m = np.linalg.norm(w) / l1
                        n = N / m
                        v1, v2 = w, (n * l2) / (m * l1) * rot(th) @ w
                    else:
                        n = np.linalg.norm(w) / l2
                        m = N / n
                        v2, v1 = w, (m * l1) / (n * l2) * rot(-th) @ w
                    c1, c2 = Ai @ v1, Ai @ v2
                    r1, r2 = np.round(c1).astype(int), np.round(c2).astype(int)
                    if not (np.allclose(c1, r1, atol=1e-6) and np.allclose(c2, r2, atol=1e-6)):
                        continue
                    if not (_member(h, *r1) and _member(h, *r2)):
                        continue
                    if kind == "c" and not ((r1 + r2) % 2 == 0).all():
                        continue
                    if kind == "c" and not _member(h, *((r1 + r2) // 2)):
                        continue
                    m2, n2 = m * m, n * n
                    if abs(m2 - round(m2)) > 1e-6 or abs(n2 - round(n2)) > 1e-6:
                        continue
                    ang = round((degrees(atan2(v1[1], v1[0])) - degrees(atan2(a1[1], a1[0]))) % 360, 1) % 360
                    lab = f"{kind}({_fmt_len(round(m2))}×{_fmt_len(round(n2))})" + (f"R{ang:g}°" if ang else "")
                    found.append(((ang, kind != "c", round(m2) + round(n2)), lab))
    return min(found)[1] if found else None


def label_orbit(A, allow_c, members, cache):
    best = None
    for h in sorted(members):
        if h not in cache:
            cache[h] = wood_label(A, h, allow_c)
        if cache[h] is not None:
            key = (cache[h].count("R"), [-ord(ch) for ch in cache[h]])  # unrotated first; then (2×1) before (1×2)
            best = min(best, (key, cache[h])) if best else (key, cache[h])
    return best[1] if best else "M=" + hstr(min(members))


# ------------------------------------------------------------------------------------ main
class Study:
    def __init__(self, lname, A, allow_c, gname, ops, lab_cache):
        self.lname, self.A, self.allow_c, self.gname, self.ops, self.cache = lname, A, allow_c, gname, ops, lab_cache

    def run(self, H_cache):
        seen, self.orbits = set(), []
        for n in range(1, NMAX_SINGLE + 1):
            for h in sublattices(n):
                if h in seen:
                    continue
                o = orbit(h, self.ops)
                assert all(orbit(x, self.ops) == o for x in o)  # orbit is closed under G
                seen |= o
                self.orbits.append(o)
        self.nsub = len(seen)
        for o in self.orbits:
            for h in o:
                if h not in H_cache:
                    H_cache[h] = torus(h)
        self.ov = [frozenset().union(*(H_cache[h] for h in o)) for o in self.orbits]
        self.idx = [min(h[0] * h[2] for h in o) for o in self.orbits]
        self.rep = [min(o) for o in self.orbits]

    def lab(self, i):
        return label_orbit(self.A, self.allow_c, self.orbits[i], self.cache)

    def singles(self):
        by = defaultdict(list)
        for i, v in enumerate(self.ov):
            by[v].append(i)
        return sorted((sorted(g, key=lambda i: self.rep[i]) for g in by.values() if len(g) > 1),
                      key=lambda g: (len(self.ov[g[0]]), self.rep[g[0]]))

    def two_phase(self):
        small = [i for i in range(len(self.orbits)) if self.idx[i] <= NMAX_PAIR]
        by, absorbed = defaultdict(list), 0
        for i in small:
            by[self.ov[i]].append((i,))
        for x in range(len(small)):
            for y in range(x + 1, len(small)):
                i, j = small[x], small[y]
                if self.ov[i] <= self.ov[j] or self.ov[j] <= self.ov[i]:
                    absorbed += 1
                    continue
                by[self.ov[i] | self.ov[j]].append((i, j))
        classes = [sorted(g, key=lambda c: [self.rep[i] for i in c]) for g in by.values()
                   if len(g) > 1 and any(len(c) == 2 for c in g)]
        classes.sort(key=lambda g: (len(self.ov[g[0][0]] if len(g[0]) == 1 else self.ov[g[0][0]] | self.ov[g[0][1]]),
                                    [self.rep[i] for i in g[0]]))
        return classes, absorbed, len(small)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def hstr(h):
    return f"[[{h[0]},{h[1]}],[0,{h[2]}]]"


def main():
    t0 = time.time()
    H_cache: dict = {}
    # self-checks of the torus construction and the sublattice count
    total = 0
    for n in range(1, NMAX_SINGLE + 1):
        for h in sublattices(n):
            total += 1
            if n <= 16:
                assert torus(h) == torus_bruteforce(h)
    assert total == sum(d for n in range(1, NMAX_SINGLE + 1) for d in range(1, n + 1) if n % d == 0)  # sum of sigma(n)
    singles_rows, two_rows, count_rows = [], [], []
    studies = {}
    lab_caches = {name: {} for name in LATTICES}
    for lname, (A, allow_c) in LATTICES.items():
        for gname, ops in subgroup_classes(A):
            st = Study(lname, A, allow_c, gname, ops, lab_caches[lname])
            st.run(H_cache)
            if st.nsub <= 0:
                raise AssertionError
            # cross-check orbit sizes against the float-based domain generator in leedamb.kinematic
            for o in st.orbits:
                if min(h[0] * h[2] for h in o) <= 16:
                    r = min(o)
                    assert len(kinematic.domains(np.array([[r[0], r[1]], [0, r[2]]]), A, ops)) == len(o)
            studies[(lname, gname)] = st
            sc = st.singles()
            tp, absorbed, nsmall = st.two_phase()
            for ci, g in enumerate(sc, 1):
                for i in g:
                    singles_rows.append([lname, gname, ci, len(st.ov[i]), st.idx[i], len(st.orbits[i]),
                                         st.lab(i), hstr(st.rep[i])])
            for ci, g in enumerate(tp, 1):
                for c in g:
                    ov = st.ov[c[0]] if len(c) == 1 else st.ov[c[0]] | st.ov[c[1]]
                    two_rows.append([lname, gname, ci, len(ov), "single" if len(c) == 1 else "pair",
                                     " + ".join(f"{st.lab(i)}[{len(st.orbits[i])}dom,{hstr(st.rep[i])}]" for i in c)])
            count_rows.append([lname, gname, len(st.orbits), st.nsub, len(sc),
                               sum(len(g) for g in sc), nsmall, absorbed, len(tp)])
    # ------------------------------------------------------------------ write files
    OUT.mkdir(exist_ok=True)
    def write(name, header, rows):
        with open(OUT / name, "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(header)
            w.writerows(rows)

    write("single_structure_mimics.csv",
          ["lattice", "group", "class", "overlay_points", "index", "n_domains", "wood_or_M", "hnf_rep"], singles_rows)
    write("two_phase_mimics.csv", ["lattice", "group", "class", "overlay_points", "config_kind", "configuration"], two_rows)
    write("counts.csv", ["lattice", "group", "orbits_le49", "sublattices_le49", "single_mimic_classes",
                         "orbits_in_single_mimic_classes", "orbits_le16", "absorbed_pairs_le16", "two_phase_classes"],
          [[r[0], r[1], r[2], r[3], r[4], r[5], r[6], r[7], r[8]] for r in count_rows])
    md = ["# Exact (eps = 0) position mimics: summary", "", __doc__.split("DEFINITIONS (repeated at the top of SUMMARY.md)")[1].rstrip(), "",
          "Bounds: single-structure index <= 49 for every lattice and every subgroup; two-phase index <= 16.",
          "Conjugate subgroups (under the lattice holohedry) are run once. Mirror angles in [..] are degrees from a1.",
          "Centred rectangular: primitive basis a1=(1,0.7), a2=(1,-0.7), so its mirrors are not along a1.",
          "Rectangular: b/a = 1.3. Hexagonal: a1 along x, a2 at 120 deg; 3m1 = p3m1 (mirror lines perpendicular to a1, ",
          "fcc(111) with a1 along the close-packed row), 31m = p31m (mirror lines along a1).", "",
          "## Counts", "", "| lattice | group | sublattices<=49 | orbits<=49 | single-mimic classes | two-phase classes | absorbed pairs |", "|---|---|---|---|---|---|---|"]
    for r in count_rows:
        md.append(f"| {r[0]} | {r[1]} | {r[3]} | {r[2]} | {r[4]} | {r[8]} | {r[7]} |")
    md += ["", "## Single-structure mimic classes (orbits with equal overlay)", ""]
    cur = None
    for r in singles_rows:
        if (r[0], r[1], r[2]) != cur:
            cur = (r[0], r[1], r[2])
            md.append(f"- **{r[0]} / {r[1]} / class {r[2]}** (overlay {r[3]} points): ")
        md[-1] += f"{r[6]} [index {r[4]}, {r[5]} dom]; "
    if not singles_rows:
        md.append("(none)")
    md += ["", "Two-phase classes are listed in two_phase_mimics.csv (one row per configuration)."]
    (OUT / "SUMMARY.md").write_text("\n".join(md) + "\n", encoding="utf-8")

    outs = ["single_structure_mimics.csv", "two_phase_mimics.csv", "counts.csv", "SUMMARY.md"]
    manifest = {
        "command": "uv run python computations/exact_mimics/exact_mimics.py",
        "seed": None,
        "python": sys.version.split()[0], "numpy": np.__version__,
        "run_seconds": round(time.time() - t0, 2),
        "script_sha256": sha(Path(__file__)),
        "kinematic_py_sha256": sha(HERE.parents[1] / "src/leedamb/kinematic.py"),
        "sublattices_index_le49": total,
        "outputs_sha256": {o: sha(OUT / o) for o in outs},
    }
    (HERE / "manifest.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
