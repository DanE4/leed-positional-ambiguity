# ruff: noqa  (check script of derivation B)
from h2enum import *
from check_family import gimg
G = gen_group(GROUPS["6mm"])
res = []
for n in range(1, 41):
    inv = [l for l in sublattices(n) if gimg(C3, l) == l]
    if inv and any(gimg(SW, l) != l for l in inv): res.append(n)
print("n<=40 with a chiral C3-invariant L:", res)
print("all Loeschian n<=40:", [n for n in range(1,41) if any(gimg(C3,l)==l for l in sublattices(n))])
