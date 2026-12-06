"""Check lean/ against pins.toml, without building anything (standard library only).

1. Every pinned declaration text (comments stripped, whitespace collapsed, `variable` binders in
   force included) occurs verbatim in the Lean sources, once.
2. Every non-private theorem/def/abbrev in lean/SurfaceLattice is pinned.
3. The sources contain no sorry, admit, axiom or native_decide outside comments.
4. The toolchain and the Mathlib commit are the pinned ones.
Run from anywhere: python3 tools/check_pins.py   (exit 1 on any failure)"""

import json
import re
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.DOTALL)
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")
DECL = r"^(?:noncomputable\s+)?(theorem|lemma|def|abbrev)\s+"
# shortcut: a `:=` inside a theorem statement (e.g. a `let`) would cut it short; none occurs


def source(module: str) -> str:
    return COMMENT.sub("", (LEAN / (module.replace(".", "/") + ".lean")).read_text())


def declaration_text(module: str, name: str) -> str:
    src = source(module)
    hits = list(re.finditer(DECL + re.escape(name.rsplit(".", 1)[-1]) + r"\b", src, re.MULTILINE))
    if len(hits) != 1:
        raise ValueError(f"{name}: {len(hits)} declarations in {module}")
    block = src[hits[0].start():].split("\n\n", 1)[0]
    if hits[0][1] in ("theorem", "lemma"):
        block = block.split(":=", 1)[0]
    variables = re.findall(r"^variable\b.*$", src[: hits[0].start()], re.MULTILINE)
    return " ".join(" ".join([*variables, block]).split())


def main() -> int:
    errors = []
    claims = tomllib.loads((ROOT / "pins.toml").read_text())["claim"]
    n = 0
    for c in claims:
        for name, pinned in c["lean"].items():
            n += 1
            try:
                actual = declaration_text(c["lean_module"], name)
            except ValueError as e:
                errors.append(str(e))
                continue
            if actual != pinned:
                errors.append(f"{c['id']}: {name} differs from its pin:\n  {actual!r}")
    traced = {k.rsplit(".", 1)[-1] for c in claims for k in c["lean"]}
    sources = sorted((LEAN / "SurfaceLattice").rglob("*.lean"))
    declared = {m[2] for p in sources for m in re.finditer(DECL + r"(\S+)", COMMENT.sub("", p.read_text()), re.MULTILINE)}
    if declared - traced:
        errors.append(f"declarations without a pin: {sorted(declared - traced)}")
    for p in sources:
        if hits := sorted(set(FORBIDDEN.findall(COMMENT.sub("", p.read_text())))):
            errors.append(f"{p.relative_to(ROOT)}: forbidden {hits}")
    if (LEAN / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        errors.append("lean-toolchain is not " + TOOLCHAIN)
    mathlib = [p for p in json.loads((LEAN / "lake-manifest.json").read_text())["packages"] if p["name"] == "mathlib"]
    if [p["rev"] for p in mathlib] != [MATHLIB]:
        errors.append("Mathlib is not pinned to " + MATHLIB)
    for e in errors:
        print("FAIL", e)
    if not errors:
        print(f"{n} pinned declarations match; {len(declared)} declarations, all pinned; "
              "no sorry/admit/axiom/native_decide; toolchain and Mathlib commit as pinned")
    return 1 if errors else 0


sys.exit(main())
