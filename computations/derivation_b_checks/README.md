# Derivation B: check scripts

Check programs of the second derivation of the classification theorem, written independently of
derivation A: exact brute-force enumeration of overlay classes, lemma checks and examples. They check
statements of the written proof; they do not prove them. The scripts are as written for that
derivation, except for their first comment line.

| Output (`out/`) | Command (in this directory) |
|---|---|
| `out_enum49.txt` | `python h2enum.py 49` |
| `out_examples.txt` | `python examples.py` |
| `out_chiral.txt` | `python chiral_list.py` |
| `out_lemmas.txt` | `python lemmas.py` |
| `out_family100.txt` | `python check_family.py 100` |
| `out_family160.txt` | `python check_family.py 160` |
| `out_pow2.txt` | `python powers.py 2 10 3 3m1 31m 6 6mm 4mm 2mm_p 2mm_c` |
| `out_pow_odd.txt` | `python powers.py 3 6 3 3m1 31m 6 6mm 4mm 4; python powers.py 5 4 3 3m1 31m 6 6mm 4mm 4; python powers.py 7 3 6mm 4mm` |

```
uv run sh computations/derivation_b_checks/run.sh      # runs the eight jobs in parallel
```
Runtime: about 1 min.

Note on three outputs: the originally recorded `out_family160.txt`, `out_pow2.txt` and `out_pow_odd.txt`
ended with one extra line, the shell's `time` report. The files here are the plain output of the
commands above, without that line; their content is otherwise identical to the recorded files.

Expected output hashes: `SHA256SUMS` (check with `shasum -a 256 -c SHA256SUMS` in this directory)

```
87a87eae458d90ad961c922c4189ed560e1893570d50c671f06f75011542bf5e  out/out_chiral.txt
8a2cadebd72ab9bd2218f0b7c6d11b8f263bddfb760ca3a90e2b27bf52641e32  out/out_enum49.txt
de15c474985b6b9cf2ae594e86784827581a7e133bd880d839e6f77961b29ebf  out/out_examples.txt
b3d410755c3b3a8328d2d6a201ad8b622b7cd09cebc755cfcdfe38d55fb00d98  out/out_family100.txt
b1b0b388dafa7707a83106d85df56d8bfbeb660d66f2fce23256ccf9e7604c63  out/out_family160.txt
472b250bc7abbf39affaa76b0ffecd6dbebb030ae1e1d676fd57a7bbbeccd6c0  out/out_lemmas.txt
3f3c330286375bf4f72640d8e893299fea449a1c086f3f3422bd4c9cfa224bec  out/out_pow2.txt
5c412d81bf28d9a526b2fab7d0e02786bddcdebd62c169a8b5dae94b54eca849  out/out_pow_odd.txt
```
