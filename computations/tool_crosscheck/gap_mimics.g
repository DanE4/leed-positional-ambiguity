# Third implementation of the exact single-structure mimic count (GAP, exact rationals).
N := 49;;
R6 := [[1,-1],[1,0]];; MH := [[0,1],[1,0]];; R4 := [[0,-1],[1,0]];; MS := [[1,0],[0,-1]];;
# labels = (lattice, group) of ../exact_mimics/counts.csv
groups := [ ["hexagonal", "3", [R6^2]], ["hexagonal", "6", [R6]],
            ["hexagonal", "6mm[0,30,60,90,120,150]", [R6, MH]], ["hexagonal", "31m[0,60,120]", [R6^2, MH]],
            ["square", "4", [R4]], ["square", "4mm[0,45,90,135]", [R4, MS]], ["square", "m[0]", [MS]] ];;
subl := [];;
for n in [1..N] do for a in DivisorsInt(n) do for b in [0..n/a-1] do
  Add(subl, [[a,b],[0,n/a]]); od; od; od;
Print("# sublattices index<=", N, ": ", Length(subl), "\n");
Print("lattice\tgroup\torder\torbits\tclasses\n");
frac := function(t) local f; f := t - Int(t); if f < 0 then f := f + 1; fi; return f; end;;
torus := function(M) local Mi; Mi := Inverse(M);
  return Set(Cartesian([0..M[1][1]-1], [0..M[2][2]-1]), v -> List(Mi*v, frac)); end;;
canon := M -> HermiteNormalFormIntegerMat(M);;
T := List(subl, torus);;
for g in groups do
  G := Elements(Group(g[3]));; seen := Set([]);; ov := [];;
  for i in [1..Length(subl)] do
    if not subl[i] in seen then
      orb := Set(G, s -> canon(subl[i] * TransposedMat(s)));;
      UniteSet(seen, orb);
      Add(ov, Union(List(orb, o -> T[Position(subl, o)])));
    fi;
  od;
  c := Collected(ov);;
  Print(g[1], "\t", g[2], "\t", Length(G), "\t", Length(ov), "\t", Number(c, x -> x[2] > 1), "\n");
od;
QUIT;
