"""Regenerate generated/*.tex from the recorded computation outputs and the pinned Lean
statement texts. Run from the repository root: uv run python paper/scripts/sync.py"""

from pathlib import Path

import tables

ROOT = Path(__file__).resolve().parents[2]
GEN = ROOT / "paper" / "generated"
tables.configure(ROOT, {
    "pins": ROOT / "pins.toml",
    "counts": ROOT / "computations/exact_mimics/out/counts.csv",
    "comparison": ROOT / "computations/tool_crosscheck/out/comparison.tsv",
    "sobrero": ROOT / "computations/tool_crosscheck/out/sobrero_cases.tsv",
})
GEN.mkdir(exist_ok=True)
for name, text in tables.all_tables().items():
    (GEN / name).write_text(text)
print("wrote", ", ".join(tables.all_tables()))
