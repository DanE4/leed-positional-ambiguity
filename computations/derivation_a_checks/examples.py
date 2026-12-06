# ruff: noqa  (check script of derivation A)
"""Explicit examples quoted in the derivation (computational check)."""
import sys
import numpy as np
from fractions import Fraction as F
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from enum_mimics import GROUPS, dual_inv_T

def dual(M):
    """H(S) for S with basis rows M: {x in Q^2/Z^2 : M x in Z^2}, as set of Fraction pairs."""
    M = np.array(M); N = abs(int(round(np.linalg.det(M))))
    Minv = [[F(int(M[1,1]),1), F(-int(M[0,1]),1)], [F(-int(M[1,0]),1), F(int(M[0,0]),1)]]
    det = F(int(round(np.linalg.det(M))))
    out = set()
    for i in range(N):
        for j in range(N):
            x = ((Minv[0][0]*i + Minv[0][1]*j)/det % 1, (Minv[1][0]*i + Minv[1][1]*j)/det % 1)
            out.add(x)
    assert len(out) == N
    return frozenset(out)

def act(q, H):
    return frozenset(((q[0,0]*a + q[0,1]*b) % 1, (q[1,0]*a + q[1,1]*b) % 1) for a, b in H)

def overlay(M, g):
    Q = [dual_inv_T(P) for P in GROUPS[g]]
    imgs = {act(q, dual(M)) for q in Q}
    return frozenset().union(*imgs), len(imgs)

cases = {
  "n=1  2L=(2x2) vs (1x2)": ([[2,0],[0,2]], [[1,0],[0,2]]),
  "n=3  2L vs (1x2) on sqrt3": ([[4,2],[-2,2]], [[2,1],[-2,2]]),
  "n=7  2L vs (1x2) on sqrt7 (chiral)": ([[6,2],[-2,4]], [[3,1],[-2,4]]),
}
for name, (A, B) in cases.items():
    for g in ["3", "6", "3m1", "31m", "6mm", "4mm", "2mm(hex)"]:
        oa, na = overlay(A, g); ob, nb = overlay(B, g)
        print(f"{name:36s} G={g:8s} |2L|={abs(round(np.linalg.det(A)))} doms={na}  |S'|={abs(round(np.linalg.det(B)))} doms={nb}  equal_overlay={oa == ob}")
