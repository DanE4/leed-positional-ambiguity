#!/bin/sh
# Regenerates out/*.txt (three independent jobs in parallel). From the repository root:
#   uv run sh computations/derivation_a_checks/run.sh
set -e
cd "$(dirname "$0")"
mkdir -p out
printf '%s\n' \
  "python checks.py > out/checks_out.txt" \
  "python examples.py > out/examples_out.txt" \
  "python enum_mimics.py 160 200 > out/enum_160_200.txt" \
  | xargs -P 3 -I{} sh -c "{}"
