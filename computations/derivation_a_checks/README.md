# Derivation A: check scripts

Check programs of the first of the two independent derivations of the classification theorem: an
exhaustive mimic search by exact integer arithmetic and numerical checks of individual lemmas. They
check statements of the written proof; they do not prove them. The scripts are as written for that
derivation, except for their first comment line.

| Command (in this directory) | Output |
|---|---|
| `python checks.py` | `out/checks_out.txt` (lemma checks) |
| `python examples.py` | `out/examples_out.txt` (explicit examples quoted in the derivation) |
| `python enum_mimics.py 160 200` | `out/enum_160_200.txt` (every superlattice to index 160 for all groups and to index 200 for the groups with a 3-fold rotation) |

```
uv run sh computations/derivation_a_checks/run.sh      # runs the three jobs in parallel
```
Runtime: about 30 s.

Expected output hashes: `SHA256SUMS` (check with `shasum -a 256 -c SHA256SUMS` in this directory)

```
252591f449e8ad3b33d25a1642372008ce76715b302dc4d65e7dd0a7a223fee7  out/checks_out.txt
3082dc4c2a70a45d52d534af9fee84d9da34a1acb4ffc92adbf8d7748b41bcf4  out/enum_160_200.txt
7029458b797194a89ee6823090f0908cc46730935281ccb84a3d0e94093cc377  out/examples_out.txt
```
