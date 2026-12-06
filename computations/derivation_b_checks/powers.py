# ruff: noqa  (check script of derivation B)
import sys
from h2enum import *
def run(prime, kmax, groups):
    nl = [prime**k for k in range(0, kmax + 1)]
    for gname in groups:
        order, mimic = analyse(gname, nl)
        idx = sorted({tuple(sorted(x[1] for x in m)) for m in mimic})
        print(f"p={prime} indices {nl[0]}..{nl[-1]} G={gname} |G|={order}: mimic classes={len(mimic)} index tuples={idx}", flush=True)
if __name__ == "__main__":
    prime = int(sys.argv[1]); kmax = int(sys.argv[2])
    run(prime, kmax, sys.argv[3:])
