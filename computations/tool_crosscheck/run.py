"""Run the FLINT and GAP cross-checks of the exact mimic counts, compare them with the table of
../exact_mimics and with the predicted class counts of the classification theorem, and write
out/ + manifest.json.

Run: uv run python computations/tool_crosscheck/run.py
Deterministic tables (no timings in out/*.tsv).

Prediction (from the classification theorem; the count itself is not verified here): each single-structure
mimic class is {2L, index-2 sublattices of L} for one G-orbit of C3-invariant L, i.e. of ideals
of Z[w]. Classes with index <= N: ideals of norm <= N/4, counted
  * per ideal for G = 3, 6 (no mirror);
  * per conjugation orbit for G = 6mm, 31m (a mirror maps an ideal to its conjugate).
"""

from __future__ import annotations

import csv
import hashlib
import json
import subprocess
import sys
from pathlib import Path

from sympy import factorint

from leedamb import gap

HERE = Path(__file__).resolve().parent
COUNTS = HERE.parent / "exact_mimics/out/counts.csv"
OUT = HERE / "out"


def ideals(m: int) -> tuple[int, int]:
    """(number of ideals of Z[w] of norm m, number of those equal to their conjugate)."""
    r, selfconj = 1, 1
    for p, k in factorint(m).items():
        if p % 3 == 1:  # split: pi^i conj(pi)^(k-i); self-conjugate iff i = k - i
            r *= k + 1
            selfconj *= 1 if k % 2 == 0 else 0
        elif p % 3 == 2 and k % 2:  # inert prime to an odd power: no ideal of this norm
            return 0, 0
    return r, selfconj


def predicted(N: int, mirror: bool) -> int:
    tot = 0
    for m in range(1, N // 4 + 1):
        r, s = ideals(m)
        tot += (r + s) // 2 if mirror else r
    return tot


assert [predicted(49, False), predicted(49, True)] == [7, 6]  # the index-49 table


def table(text: str) -> dict[tuple[str, str], tuple[int, int]]:
    rows = [ln.split("\t") for ln in text.splitlines() if ln and not ln.startswith(("#", "lattice"))]
    return {(r[0], r[1]): (int(r[3]), int(r[4])) for r in rows}


def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main() -> int:
    OUT.mkdir(exist_ok=True)
    runs = {}
    for N in (49, 100, 200):
        p = subprocess.run([sys.executable, "-I", str(HERE / "flint_mimics.py"), str(N)],
                           capture_output=True, text=True, check=True)
        (OUT / f"flint_N{N}.tsv").write_text(p.stdout)
        runs[f"flint_N{N}"] = table(p.stdout)
    g = gap.run_gap(HERE / "gap_mimics.g")
    (OUT / "gap_N49.tsv").write_text(g.strip() + "\n")
    runs["gap_N49"] = table(g)

    with open(COUNTS) as f:
        ref = {(r["lattice"], r["group"]): (int(r["orbits_le49"]), int(r["single_mimic_classes"]))
                for r in csv.DictReader(f)}
    checks = []
    for name in ("flint_N49", "gap_N49"):
        for key, val in runs[name].items():
            checks.append((name, key, val, ref[key], val == ref[key]))
    for N in (49, 100, 200):
        for key, (_, classes) in runs[f"flint_N{N}"].items():
            if key[0] == "hexagonal":
                pred = predicted(N, mirror=key[1] not in ("3", "6"))
            else:
                pred = 0  # Theorem A: no mimic without a 3-fold rotation
            checks.append((f"theoremA_N{N}", key, classes, pred, classes == pred))
    lines = ["check\tlattice\tgroup\tgot\texpected\tok"] + [
        f"{c}\t{k[0]}\t{k[1]}\t{got}\t{exp}\t{ok}" for c, k, got, exp, ok in checks]
    (OUT / "comparison.tsv").write_text("\n".join(lines) + "\n")
    import flint

    manifest = {
        "python_flint": flint.__version__, "gap": "4.16.1 (conda-forge gap-defaults)",
        "scripts_sha256": {p.name: sha(p) for p in sorted(HERE.glob("*.py")) + [HERE / "gap_mimics.g"]},
        "outputs_sha256": {p.name: sha(p) for p in sorted(OUT.glob("*.tsv"))},
        "exact_mimics_counts_csv_sha256": sha(COUNTS),
    }
    (HERE / "manifest.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    bad = [c for c in checks if not c[4]]
    print(f"{len(checks)} comparisons, {len(bad)} mismatches")
    for c in bad:
        print("MISMATCH", c)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
