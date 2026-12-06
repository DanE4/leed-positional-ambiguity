"""Kernel-check the Lean proofs: `lake build` succeeds, and each declaration pinned in pins.toml
depends only on the standard axioms propext, Classical.choice and Quot.sound (`#print axioms`,
which also catches sorryAx and native_decide's Lean.ofReduceBool).
Run from anywhere: python3 tools/check_axioms.py   (first build: cd lean && lake exe cache get)"""

import shutil
import re
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
LAKE = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
DEPENDS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
NONE = re.compile(r"'([^']+)' does not depend on any axioms")

claims = tomllib.loads((ROOT / "pins.toml").read_text())["claim"]
names = sorted({n for c in claims for n in c["lean"]})
modules = sorted({c["lean_module"] for c in claims})

subprocess.run([LAKE, "build", *modules], cwd=LEAN, check=True)
with tempfile.TemporaryDirectory() as tmp:
    probe = Path(tmp) / "Axioms.lean"
    probe.write_text("".join(f"import {m}\n" for m in modules)
                     + "".join(f"#print axioms {n}\n" for n in names))
    out = subprocess.run([LAKE, "env", "lean", str(probe)], cwd=LEAN, capture_output=True,
                         text=True, check=True).stdout
axioms = {n: {a.strip() for a in found.split(",") if a.strip()} for n, found in DEPENDS.findall(out)}
axioms |= {n: set() for n in NONE.findall(out)}
missing = [n for n in names if n not in axioms]
nonstandard = {n: sorted(a - STANDARD) for n, a in axioms.items() if a - STANDARD}
if missing or nonstandard:
    sys.exit(f"no axiom report: {missing}; non-standard axioms: {nonstandard}")
used = sorted(set().union(*axioms.values()))
print(f"{len(names)} declarations in {len(modules)} modules: kernel-checked, axioms used: {', '.join(used)}")
