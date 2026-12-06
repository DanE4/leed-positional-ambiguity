# Theorem A (H2) through GAP's crystallographic machinery (Cryst + CrystCat).
# Unlike the earlier implementations, nothing about the groups or the domain action is hand-coded:
#  * the 17 plane groups come from CrystCat (SpaceGroupIT(2, n)); their point groups are taken
#    from Cryst and expressed in coordinates of Cryst's TranslationBasis (P R P^-1, row vectors
#    acting on the right, Cryst's convention);
#  * the domain action on superlattices is checked against Cryst's own conjugation of a
#    translation subgroup by the space-group generators (check A);
#  * the G-invariant superlattices of prime-power index are compared with the translation
#    lattices of Cryst's maximal klassengleiche subgroups (check B: equal for symmorphic groups;
#    for nonsymmorphic groups Cryst's lattices are a subset, because a glide whose square leaves
#    the lattice forbids it, e.g. pg doubled along the glide);
#  * every mimic class is checked to be exactly {orbit of 2L, orbit of an index-2 sublattice of L}
#    for a rho-invariant L (check C), and the classes are counted (no mimics without order 3).
# Output: one TSV line per plane group. Exact integer/rational arithmetic throughout.
# Run: gap -q -b -l "<gap root>;<pkg root>" kroute.g < /dev/null   (N set below; ~minutes)

LoadPackage("cryst");; LoadPackage("crystcat");;
if not IsBound(NMAX) then NMAX := 100; fi;
frac := function(t) local f; f := t - Int(t); if f < 0 then f := f + 1; fi; return f; end;;
hnf := M -> HermiteNormalFormIntegerMat(M);;

# all superlattices of index <= NMAX as row-style HNFs [[a,b],[0,d]], 0 <= b < d
subl := [];;
for n in [1..NMAX] do for a in DivisorsInt(n) do for b in [0..n/a-1] do
  Add(subl, [[a,b],[0,n/a]]); od; od; od;
Sort(subl);;
pos := M -> PositionSorted(subl, M);;
torus := function(M) local Mi, c1, c2, o1, o2;   # spots of the row lattice of M, mod Z^2
  Mi := TransposedMat(Inverse(M));                 # k (row) with k M^T in Z^2: rows of M^-T
  c1 := Mi[1]; c2 := Mi[2];
  o1 := Lcm(List(c1, DenominatorRat)); o2 := Lcm(List(c2, DenominatorRat));
  return Set(Cartesian([0..o1-1], [0..o2-1]), ij -> List(ij[1]*c1 + ij[2]*c2, frac));
end;;
T := List(subl, torus);;
Print("# NMAX=", NMAX, " sublattices=", Length(subl), "\n");
Print("IT\tsymmorphic\t|P|\torder3\torbits\tclasses\tpredicted\tstructure_ok\tcheckA\tcheckB\n");

for it in [1..17] do
  W := SpaceGroupIT(2, it);;
  P := TranslationBasis(W);;                       # rows: primitive translations (std basis)
  ops := List(Elements(PointGroup(W)), R -> P * R * Inverse(P));;
  Assert(0, ForAll(ops, A -> ForAll(Flat(A), IsInt) and AbsInt(DeterminantMat(A)) = 1));
  act := function(M, A) return hnf(M * A); end;;

  # check A: conjugating the translation group of a superlattice by each generator of W
  # gives the translation lattice predicted by act (Cryst conventions, not ours)
  checkA := true;;
  for M in [[[2,1],[0,3]], [[1,0],[0,2]], [[3,2],[0,5]]] do
    U := AffineCrystGroupOnRight(List(M, r -> IdentityMat(3) +
           Concatenation([[0,0,0],[0,0,0]], [Concatenation(r * P, [0])])));
    for w in GeneratorsOfGroup(W) do
      Uw := U^w;
      lhs := hnf(TranslationBasis(Uw) * Inverse(P));
      R := w{[1,2]}{[1,2]};
      if lhs <> act(M, P * R * Inverse(P)) then checkA := false; fi;
    od;
  od;

  # orbits, overlays, classes
  oidx := ListWithIdenticalEntries(Length(subl), 0);; orbs := [];; ovs := [];;
  for i in [1..Length(subl)] do
    if oidx[i] = 0 then
      orb := Set(ops, A -> pos(act(subl[i], A)));;
      Add(orbs, orb); Add(ovs, Union(List(orb, j -> T[j])));
      for j in orb do oidx[j] := Length(orbs); od;
    fi;
  od;
  # group orbits with equal overlay: sort once, then split into runs of equal neighbours
  perm := SortingPerm(ovs);; order := ListPerm(perm^-1, Length(ovs));;
  classes := [];; run := [order[1]];;
  for k in [2..Length(order)] do
    if ovs[order[k]] = ovs[run[1]] then Add(run, order[k]);
    else if Length(run) > 1 then Add(classes, run); fi; run := [order[k]]; fi;
  od;
  if Length(run) > 1 then Add(classes, run); fi;
  orbit_of := j -> oidx[j];;

  # check C: classes predicted by Theorem A, built from rho-invariant L
  rho := First(ops, A -> A^3 = A^0 and A <> A^0);;
  predicted := [];;
  if rho <> fail then
    for i in [1..Length(subl)] do
      L := subl[i];
      if 4 * DeterminantMat(L) <= NMAX and act(L, rho) = L then
        S2 := orbit_of(pos(hnf(2 * L)));
        S0 := orbit_of(pos(hnf([2 * L[1], L[2]])));
        AddSet(predicted, Set([S2, S0]));
      fi;
    od;
  fi;
  structure_ok := Set(List(classes, Set)) = predicted;;

  # check B: maximal klassengleiche subgroups (Cryst) vs maximal invariant sublattices
  inv := Filtered([1..Length(subl)], j -> ForAll(ops, A -> act(subl[j], A) = subl[j]));;
  checkB := true;;
  for p in [2, 3] do
    kl := Set(MaximalSubgroupClassReps(W, rec(classequal := true, primes := [p])),
              U -> hnf(TranslationBasis(U) * Inverse(P)));
    mine := Filtered(inv, j -> DeterminantMat(subl[j]) in [p, p^2] and
              ForAll(Flat(p * Inverse(subl[j])), IsInt) and
              not ForAny(inv, k -> DeterminantMat(subl[k]) = p and k <> j and
                   ForAll(Flat(subl[j] * Inverse(subl[k])), IsInt)));
    # symmorphic: every maximal invariant lattice carries a maximal k-subgroup (same origin).
    # nonsymmorphic: a glide can forbid a lattice (its square leaves the lattice), so only inclusion.
    if not IsSubset(Set(List(mine, j -> subl[j])), kl) or
       (IsSymmorphicSpaceGroup(W) and Set(List(mine, j -> subl[j])) <> kl) then
      checkB := false;
    fi;
  od;

  Print(it, "\t", IsSymmorphicSpaceGroup(W), "\t", Length(ops), "\t", rho <> fail, "\t", Length(orbs), "\t",
        Length(classes), "\t", Length(predicted), "\t", structure_ok, "\t", checkA, "\t",
        checkB, "\n");
od;
QUIT;
