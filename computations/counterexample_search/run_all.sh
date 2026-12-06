#!/bin/sh
# Regenerates every table in out/ (independent jobs run in parallel; each writes its own file).
# Usage (from the repo root):  uv run sh computations/counterexample_search/run_all.sh
# Runtime: about 70 min CPU time (parallelised; the 2-adic family dominates and parallelises its own cells). Set SEARCH_OUT=<dir> to write elsewhere.
set -e
cd "$(dirname "$0")"
PY=python
$PY hunt.py groups
$PY hunt.py selftest > /dev/null
$PY hunt.py sensitivity 150 > /dev/null
{
  echo "$PY hunt.py exhaustive 600"
  echo "$PY hunt.py ideals 1000"
  echo "$PY hunt.py twoadic 12"
  echo "$PY hunt.py probe_groups 200"
  echo "$PY hunt.py probe_subsets 40 p3 p6 p3m1 p31m p6mm"
  echo "$PY hunt.py probe_subsets 40 hex_sub0 hex_sub1 hex_sub2 hex_sub3 hex_sub5 sq_sub0 sq_sub1 sq_sub2 sq_sub3 sq_sub4 sq_sub5 sq_sub6 sq_sub7"
  for g in p3 p6 p3m1 p31m p6mm; do echo "$PY hunt.py random $g --seed 20261129 --n 4000 --cap 10000"; done
  for g in hex_sub0 hex_sub1 hex_sub2 hex_sub3 hex_sub5 sq_sub0 sq_sub1 sq_sub2 sq_sub3 sq_sub4 sq_sub5 sq_sub6 sq_sub7; do
    echo "$PY hunt.py random $g --seed 20261129 --n 2000 --cap 10000"
  done
} | xargs -P 12 -I{} sh -c "{} > /dev/null"
$PY summarize.py > "${SEARCH_OUT:-out}/summary_numbers.txt"
