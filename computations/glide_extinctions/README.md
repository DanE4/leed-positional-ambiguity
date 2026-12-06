# Glide-line extinctions against the overlay coincidences of the classification theorem

Numerical, exact integer arithmetic, bounded (index limits below), one implementation (plus a
brute-force re-derivation inside the same script, so not an independent implementation). It concerns
a stated kinematic extinction model, not intensities.

## Model as implemented
- Lattice Lambda = Z^2, G in GL(2,Z) from `../counterexample_search/h2lib.py` (read-only import): p6mm, p3m1, p31m, p3, p6
  (hexagonal basis, 120 deg), p4mm, p2mm (square basis). Sublattice S: column HNF (a,b,d), basis (a,0),(b,d).
- Glide {sigma | lam}: sigma in G, det -1, sigma^2 = 1, sigma S = S, lam in Lambda/S (all coset reps),
  lam + sigma lam in S. Extinct beams: k in S* with sigma^{-T} k = k exactly and k.lam in 1/2 + Z.
  A glide with no extinct beam (pure mirror) is identified with "no glide".
- Domains: all g in G, structure (gS, g sigma g^-1, g lam). Overlay = union of the domains' observed sets.
- Pattern = (S, none or one glide); two patterns are equivalent iff some g in G maps one to the other
  (key = minimum over g of the single-domain observed set). Pattern classes are counted, not structures.
- Addition (needed for exactness): beams live in the plane, not on the torus Q^2/Z^2, because the
  extinction condition "fixed by sigma^{-T}" is not Z^2-periodic. Extinct beams lie only on reflection
  lines u (primitive integer vector in reciprocal units). Equality of two overlays is therefore tested as
  (i) equality of the torus sets of the domains (off-line beams are unaffected, and every coset x+Z^2 has
  off-line points) and (ii) equality, for each reflection line u of G, of {t mod 1 : t u observed}
  (periodic since u in Z^2 lies in every S*). All values are integers scaled by lcm(1..64).
- Independent check inside `glide.brute_window`: explicit beam enumeration on a grid in the window
  [-2,2]^2 (>= every |u|_inf and one full period), extinction predicate applied beam by beam in integer
  arithmetic. For every pattern class of index <= 12 (all 7 groups) and for the Q1 patterns with
  [Lambda:2L] <= 32 the window partition equals the exact partition (asserted).
- Two glides in one Gamma: NOT tried.  Origins not at a substrate symmetry point, non-symmorphic
  substrates (pg, p4g, ...), off-normal incidence, accidental extinctions: NOT covered.

## Sanity checks (`out/sanity.txt`, all asserted)
- Square p4mm, S = p(2x1) (basis (2,0),(0,1)), glide {diag(1,-1) | (1,0)}: on the line u=(1,0) exactly
  t = 1/2 is extinct, i.e. (h/2, 0), h odd, absent: the textbook rule for a glide line parallel to a1.
  Pure mirror: nothing extinct. The glide is visible in the 2-domain p4mm overlay.
- With no glides, the overlay is the plain one: plain mimic classes (all members index <= bound) equal the
  counterexample search's exhaustive table (`t1_exhaustive_N600_classes.tsv`, independent code) in every C3 group:
  8 (p6mm, p3m1, p31m; index <= 64), 3 (p3, p6; index <= 24). p6mm classes with members <= 200 in that table: 21,
  as expected. Every class has exactly 2 orbits.

## Q1: broken mimics (`out/q1_summary.txt`, `out/q1_pairs.csv`)
Classes {2L, S0} with [Lambda:2L] <= 64: 8 per group (p6mm, p3m1, p31m); every pattern of each member.
- **2L never carries an extinguishing glide** in any of the 24 classes (0 glide patterns; observed to index 64,
  no proof of why).
- Therefore the no-glide pair always survives (2L, S0 without glide: equal overlay), and no pattern of 2L can
  be broken. Every glide pattern on S0 breaks the mimic: 12 in p6mm, 6 in p3m1, 6 in p31m, each with no
  matching pattern of 2L (2L has only "no glide"). Six of the 8 classes in each group have S0 glide-capable
  (p6mm: two glide lines, p3m1/p31m: one); the two glide-free classes have [L] = 7 and 13 (L chiral: no mirror
  fixes S0).
- Hand-checked example (p6mm and p31m): S0 = (1,0),(0,2) = p(1x2) (N=2), glide sigma(x,y) = (-x+y, y),
  lam = (0,1). sigma S0 = S0 ((1,0)->(-1,0), (0,2)->(2,2)); lam + sigma lam = (1,2) in S0. sigma^{-T}(h,k) = (-h, h+k),
  fixed line h = 0; S0* = {(h, k/2)}; beam (0,1/2) has k.lam = 1/2, extinct. The other two orientations
  of S0 (rho^{-T} S0*, rho^{2,-T} S0*) contain (0,1/2) only if rho^T(0,1/2) = (1/2,-1/2), resp. (-1/2,0), lies in S0*:
  no. The images of the glide under the stabiliser {1,-1,sigma,-sigma} of S0 all extinguish (0,1/2) too.
  But (0,1/2) is a beam of 2L = p(2x2) (all of (Z/2)^2). So (0,1/2) distinguishes them.

## Q2: new coincidences (`out/q2_counts.txt`, `out/q2_examples.txt`), index(S) <= 24
Pairs of pattern classes with non-equivalent S, each with no glide or one glide:

| group | S-orbits | pattern classes | aware-equal, plain-equal | aware-equal, plain-DIFFERENT (new) | plain-equal, aware-different | same S, other glide, same overlay |
|---|---|---|---|---|---|---|
| p6mm | 125 | 195 | 3 | **0** | 6 | 0 |
| p3m1 | 125 | 160 | 3 | **0** | 3 | 0 |
| p31m | 125 | 160 | 3 | **0** | 3 | 0 |
| p3 | 173 | 173 | 3 | **0** | 0 | 0 |
| p6 | 173 | 173 | 3 | **0** | 0 | 0 |
| p4mm | 176 | 246 | 0 | **0** | 0 | 23 |
| p2mm | 305 | 375 | 0 | **0** | 0 | 0 |

No new coincidence exists, and this is structural, not an accident of the bound: extinctions only remove beams
on finitely many lines through the origin, every coset x+Z^2 of reciprocal space contains beams off those lines,
so two overlays that are equal as sets of beams in the plane must have equal torus sets, i.e. equal plain
overlays. Extinctions can only break coincidences (Q1, 6/3/3 pairs at index <= 24) or make nothing happen.
A new coincidence needs a finite beam window (a window in which the distinguishing beams of two plain overlays
are missing): that is a question of resolution and energy, not tested here. Square p4mm and rectangular p2mm: no
aware coincidence between inequivalent S. The 23 p4mm "same S, other glide" pairs are glides made invisible
because the 90-degree domain supplies the extinct beams (e.g. p(2x2) with glide {diag(-1,1)|(0,1)}).

## Rerun
```
# from the repository root; reads ../counterexample_search/out/t1_exhaustive_N600_classes.tsv
uv run python computations/glide_extinctions/run.py 64 24     # Q1 bound (index of 2L), Q2 bound
```
Runtime: about 1.5 s. Deterministic, no randomness. Enumeration over the 7 groups in a `ProcessPoolExecutor`; each output is
written to `.partial` and then renamed. Outputs: `out/` (hashes in `SHA256SUMS`; `out/SHA256SUMS.txt`
is written by the script itself).

Expected output hashes: `SHA256SUMS` (check with `shasum -a 256 -c SHA256SUMS` in this directory)

```
9370017b0449852d747805172babac338d9257d675920c891ee1dd61799bdd06  out/SHA256SUMS.txt
8b0c2a10b955cdb7bb70baf9007d6cc4b6fed66cefd38a17c9364f6a74618f77  out/q1_pairs.csv
4730aec3c24ce18e5b6a0f98b97b6b2777b7e3c9c860e5716e67d98ffa574d0a  out/q1_summary.txt
d75a05b7e46fe9c3b2eb2092a6425a488d809ec3b590a926244726c4b079652e  out/q2_counts.txt
89fa3e9014c71fa253b45a082adf0bb1ca73204780439c9759e492dca204bedc  out/q2_examples.txt
f5af46f4ab07e141357d1e82f2e0e44a7e10bffddc73aad2c67423ef154d73f0  out/sanity.txt
```
