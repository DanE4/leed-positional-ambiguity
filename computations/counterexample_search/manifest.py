"""Write manifest.json: sha256 of the scripts and of the tables in out/, command, Python and numpy versions."""
import glob
import hashlib
import json
import os
import sys

import numpy

here = os.path.dirname(os.path.abspath(__file__))
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
files = {}
for p in sorted(glob.glob(f"{here}/*.py") + glob.glob(f"{here}/*.sh") + glob.glob(f"{here}/out/*")):
    files[os.path.relpath(p, here)] = sha(p)
m = {
    "command": "uv run sh computations/counterexample_search/run_all.sh  (from the repository root; then: uv run python computations/counterexample_search/manifest.py)",
    "python": sys.version.split()[0],
    "numpy": numpy.__version__,
    "seed": 20261129,
    "files_sha256": files,
}
json.dump(m, open(f"{here}/manifest.json", "w"), indent=2, sort_keys=True)
print(json.dumps({k: v for k, v in m.items() if k != "files_sha256"}, indent=1))
