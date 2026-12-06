#!/bin/sh
# Regenerates out/*.txt (independent jobs in parallel, longest first). From the repository root:
#   uv run sh computations/derivation_b_checks/run.sh
set -e
cd "$(dirname "$0")"
mkdir -p out
printf '%s\n' \
  "python powers.py 2 10 3 3m1 31m 6 6mm 4mm 2mm_p 2mm_c > out/out_pow2.txt" \
  "(python powers.py 3 6 3 3m1 31m 6 6mm 4mm 4; python powers.py 5 4 3 3m1 31m 6 6mm 4mm 4; python powers.py 7 3 6mm 4mm) > out/out_pow_odd.txt" \
  "python check_family.py 160 > out/out_family160.txt" \
  "python check_family.py 100 > out/out_family100.txt" \
  "python h2enum.py 49 > out/out_enum49.txt" \
  "python examples.py > out/out_examples.txt" \
  "python chiral_list.py > out/out_chiral.txt" \
  "python lemmas.py > out/out_lemmas.txt" \
  | xargs -P 8 -I{} sh -c "{}"
