# Reference enumeration of exact mimic classes (index up to 49)

Exact (ε = 0) enumeration of all superlattices of index at most 49 (1987 sublattices of ℤ²) on the
square, rectangular, centred-rectangular and hexagonal lattices, under the holohedry and every point
subgroup. A pattern is the union, over the domains, of the dual lattices on the torus ℚ²/ℤ²; the
domain action is the inverse transpose of the point operation, with integer arithmetic only. The
script writes four tables and a summary:

- `single_structure_mimics.csv`, `counts.csv`: orbits of superlattices of index at most 49 and the
  classes of two or more orbits with equal overlay (single-structure mimic classes).
- `two_phase_mimics.csv`: configurations of one orbit or of an unordered pair of orbits (index at most
  16) that share an overlay; pairs absorbed by a member are excluded and counted separately.
- `SUMMARY.md`: the definitions and the counts as text.

Used in the paper for the reference enumeration (the counts table and the two-structure example).
`../tool_crosscheck` compares `counts.csv` with two other implementations.

```
uv run python computations/exact_mimics/exact_mimics.py
```
Runtime: about 6 s. Deterministic (no random numbers, no timestamps in `out/`). `manifest.json` holds
the script and output hashes and the run metadata (time, versions).
`leedamb.kinematic` (`src/leedamb`) supplies the lattice point groups and is used for float-based
cross-checks of orbit sizes and of the Wood-notation labels.

Expected output hashes: `SHA256SUMS` (check with `shasum -a 256 -c SHA256SUMS` in this directory)

```
92eb7981d432304ad517643c75d114fe358a146d74c0a4f790f1df6a6b864dee  out/SUMMARY.md
fdf9a65aa1ef29dc652240f854bd90b33b021abbc2f116be66fcf2b0ade534e3  out/counts.csv
5565633e30cd4b2ec250c79d83ccd2cb0389a23a05d86c1ba5a66663c2aa0562  out/single_structure_mimics.csv
97cdb99a0b4a84eedb167f375edfbeb2dfdd4e8cc43ec8d9a2bfad875b7523e2  out/two_phase_mimics.csv
```
