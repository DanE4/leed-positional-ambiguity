"""Run the GAP/Cryst route for the classification theorem (kroute.g, indices 100 and 200) and check it.
Writes out/out_N*.tsv (GAP's stdout without its package-manager notices), asserts, for every plane
group, that checks A, B and the class structure pass and that the number of mimic classes equals the
number predicted from rho-invariant L (0 without an element of order 3), and writes manifest.json.
Needs GAP with Cryst and CrystCat (tools/install_gap.sh; LEEDAMB_GAP_HOME).
Run: uv run python computations/gap_kroute/run.py"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path

from leedamb import gap

HERE = Path(__file__).resolve().parent
OUT = HERE / "out"


def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def rows(p: Path) -> list[dict]:
    lines = [ln for ln in p.read_text().splitlines() if ln and not ln.startswith("#")]
    head = lines[0].split("\t")
    return [dict(zip(head, ln.split("\t"))) for ln in lines[1:]]


os.chdir(HERE)  # run*.g read kroute.g by relative path
OUT.mkdir(exist_ok=True)
for n in (100, 200):
    (OUT / f"out_N{n}.tsv").write_text(gap.run_gap(HERE / f"run{n}.g") + "\n")
outs = sorted(OUT.glob("out_N*.tsv"), key=lambda p: int(p.stem.split("N")[1]))
summary = {}
for p in outs:
    rs = rows(p)
    assert len(rs) == 17, (p.name, len(rs))
    for r in rs:
        assert r["structure_ok"] == r["checkA"] == r["checkB"] == "true", (p.name, r)
        assert r["classes"] == r["predicted"], (p.name, r)
        assert (r["order3"] == "true") or r["classes"] == "0", (p.name, r)
    summary[p.name] = {r["IT"]: [int(r["orbits"]), int(r["classes"])] for r in rs}
manifest = {
    "gap": "4.16.1 (conda-forge gap-defaults) + Cryst 4.1.32 + CrystCat 1.1.13 (pinned commits in "
           "tools/install_gap.sh)",
    "scripts_sha256": {f.name: sha(f) for f in [HERE / "kroute.g", HERE / "run.py"]},
    "outputs_sha256": {p.name: sha(p) for p in outs},
    "orbits_and_classes_by_IT": summary,
}
(HERE / "manifest.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
nmax = max(int(p.stem.split("N")[1]) for p in outs)
print(f"all checks pass for {len(outs)} runs, max index {nmax}")
