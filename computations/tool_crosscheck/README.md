# Cross-check with FLINT and GAP; Sobrero's four open cases

Independent implementations of the single-structure mimic count, sharing no code with
`../exact_mimics` (same torus model: the sublattice is the row space of M, a point operation S sends
it to the row space of M Sᵀ, the pattern is {M⁻¹v mod 1}):

- `flint_mimics.py N`: python-flint 0.9.0 (canonical form from FLINT's Hermite normal form), exact
  `Fraction`s.
- `gap_mimics.g`: GAP 4.16.1, exact rationals (index 49 only).
- `run.py`: runs both, compares them with `../exact_mimics/out/counts.csv` and with the predicted class
  counts of the classification theorem (ideals of ℤ[ω] of norm at most N/4; counted per ideal for groups
  without a mirror, per orbit under complex conjugation for groups with one; none without a 3-fold
  rotation), and writes `out/flint_N{49,100,200}.tsv`, `out/gap_N49.tsv`, `out/comparison.tsv` and
  `manifest.json`. All 35 comparisons agree. Number of mimic classes on the hexagonal lattice for the
  groups 3, 6mm and (square) 4mm: N = 49: 7 / 6 / 0; N = 100: 15 / 11 / 0; N = 200: 31 / 21 / 0. These are class
  counts only; the members of each class are in `../counterexample_search`.
- `sobrero_cases.py [N]`: maps Sobrero's four open cases (square 4 = 4; hexagonal 3 = 3, 3 = 6, 6 = 6)
  onto the classification. It uses FLINT to index N (200 by default) and the exhaustive class table of
  `../counterexample_search` to index 600, and reports for each case how many structures exist (so the result
  is not vacuous) and how many mimic classes have that domain-count pattern: none in any open case; every
  class found has domain counts 1+3 or 2+6. Output: `out/sobrero_cases.tsv`.

Needs GAP (`make gap`, `tools/install_gap.sh`; `LEEDAMB_GAP_HOME` if installed elsewhere), and the
recorded outputs of `../exact_mimics` and `../counterexample_search`.

```
uv run python computations/tool_crosscheck/run.py
uv run python computations/tool_crosscheck/sobrero_cases.py
```
Runtime: `run.py` about 20 s; `sobrero_cases.py` about 30 s. Deterministic tables (no timings in `out/`).

Expected output hashes: `SHA256SUMS` (check with `shasum -a 256 -c SHA256SUMS` in this directory)

```
aa6bbf1e16d69d719f77cbe59424874d9d8da966e0c89016e1f88b8ff18a5468  out/comparison.tsv
142f1e8d782fcabf7ded99aaead1f12dc02214ae6e4ccf99614e1f77f2ab773d  out/flint_N100.tsv
7bf5ca3c3e8c9a7a46af14d816f421d1f7ba27f6f4666955ba1211e758f880f1  out/flint_N200.tsv
8a26287f9fcbca0f86f7e38c04ee9aee57c2ae3f224c6ade28149c74ee8c2647  out/flint_N49.tsv
8a26287f9fcbca0f86f7e38c04ee9aee57c2ae3f224c6ade28149c74ee8c2647  out/gap_N49.tsv
783a1388525a7895a668b5dcc57076e946ae41248a3ca99d0755d4dcb140ae56  out/sobrero_cases.tsv
```
