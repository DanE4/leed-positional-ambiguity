# ruff: noqa  (check script of derivation B)
from h2enum import *
from check_family import gimg
def overlay(G, lat):
    a, b, d = lat
    pts, n = dual_points(a, b, d)
    imgs = frozenset(apply_dual(pts, n, g) for g in G)
    return frozenset().union(*imgs), imgs
def orbit(G, lat):
    return sorted({gimg(g, lat) for g in G})
def show(name, S, Sp):
    G = gen_group(GROUPS[name])
    oS, _ = overlay(G, S); oSp, _ = overlay(G, Sp)
    print(f"G={name} S(HNF a,b,d)={S} idx {S[0]*S[2]} orbit#={len(orbit(G,S))} ; S'={Sp} idx {Sp[0]*Sp[2]} orbit#={len(orbit(G,Sp))} ; "
          f"|O(S)|={len(oS)} |O(S')|={len(oSp)} equal={oS==oSp} equivalent={Sp in orbit(G,S)}")
print("HNF (a,b,d) = lattice <(a,0),(b,d)> in substrate basis (columns). Hex basis: a1,a2 at 120 deg; C3=", C3, "mirror SW=", SW)
print("-- n=1, L=Lambda: S=2Lambda=(2x2), S'=<a1,2a2>=(1x2)")
for g in ("6mm", "6", "3m1", "3"): show(g, (2, 0, 2), (1, 0, 2))
print("-- same pair for non-C3 groups (expect not equal):")
for g in ("2mm_c", "m_c", "1", "2"): show(g, (2, 0, 2), (1, 0, 2))
print("-- invariant sublattices of index 7, 3, 4 (hex, C3)")
for n in (3, 4, 7):
    inv = [l for l in sublattices(n) if gimg(C3, l) == l]
    print(n, "all", len(list(sublattices(n))), "C3-invariant:", inv)
G6 = gen_group(GROUPS["6mm"])
L7 = [l for l in sublattices(7) if gimg(C3, l) == l]
print("n=7 chirality: mirror SW maps", L7[0], "->", gimg(SW, L7[0]), "(other invariant L:", L7[1], ")")
for L in L7:
    S = (2*L[0], 2*L[1], 2*L[2])
    # index-2 sublattices of L: HNF in terms of L basis; list those contained in L with index 2
    cands = [l for l in sublattices(14) if all(((v[0] - (v[1]//L[2])*L[1]) % L[0] == 0 and v[1] % L[2] == 0) for v in ((l[0], 0), (l[1], l[2])))]
    Sp = cands[0]
    for g in ("6mm", "3m1", "6", "3"): show(g, S, Sp)
