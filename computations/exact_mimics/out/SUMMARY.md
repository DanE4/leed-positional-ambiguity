# Exact (eps = 0) position mimics: summary


 * Substrate basis (a1, a2); real-space sublattice L = integer row span of M (2x2, det = +-n,
   n = index). Convention A_super = A M^T. Sublattices of index n are in
   bijection with Hermite normal forms [[a, b], [0, d]], a*d = n, a, d > 0, 0 <= b < d
   (sigma(n) of them): one representative per sublattice.
 * Torus pattern H_M = Z^2 M^-T / Z^2 = {M^-1 v mod 1 : v in Z^2}, a group of order n. All
   arithmetic is integer: a point is stored as numerators over D = lcm(1..49).
 * Point group G: a set of integer matrices S (fractional coordinates, A S = R A). S maps the
   sublattice rowspace(M) to rowspace(M S^T). The domain set of M is its G-orbit of
   sublattices; the overlay of an orbit is the union of H over it.
 * Single-structure mimic: two G-orbits (index <= 49 each) with equal overlay.
 * Two-phase mimic: configurations = one orbit, or an unordered pair of distinct orbits (all
   index <= 16). A class is a set of >= 2 configurations with equal overlay, at least one a
   pair. Pairs where one orbit's overlay lies inside the other's (the pair equals a member)
   are "absorbed" and excluded (counted separately); otherwise the pair would mimic its own
   member trivially.

Bounds: single-structure index <= 49 for every lattice and every subgroup; two-phase index <= 16.
Conjugate subgroups (under the lattice holohedry) are run once. Mirror angles in [..] are degrees from a1.
Centred rectangular: primitive basis a1=(1,0.7), a2=(1,-0.7), so its mirrors are not along a1.
Rectangular: b/a = 1.3. Hexagonal: a1 along x, a2 at 120 deg; 3m1 = p3m1 (mirror lines perpendicular to a1, 
fcc(111) with a1 along the close-packed row), 31m = p31m (mirror lines along a1).

## Counts

| lattice | group | sublattices<=49 | orbits<=49 | single-mimic classes | two-phase classes | absorbed pairs |
|---|---|---|---|---|---|---|
| square | 1 | 1987 | 1987 | 0 | 0 | 709 |
| square | 2 | 1987 | 1987 | 0 | 0 | 709 |
| square | m[0] | 1987 | 1136 | 0 | 30 | 479 |
| square | m[45] | 1987 | 1087 | 0 | 86 | 420 |
| square | 2mm[0,90] | 1987 | 1136 | 0 | 30 | 479 |
| square | 2mm[45,135] | 1987 | 1087 | 0 | 86 | 420 |
| square | 4 | 1987 | 1012 | 0 | 157 | 358 |
| square | 4mm[0,45,90,135] | 1987 | 624 | 0 | 126 | 275 |
| rectangular | 1 | 1987 | 1987 | 0 | 0 | 709 |
| rectangular | 2 | 1987 | 1987 | 0 | 0 | 709 |
| rectangular | m[90] | 1987 | 1136 | 0 | 30 | 479 |
| rectangular | m[0] | 1987 | 1136 | 0 | 30 | 479 |
| rectangular | 2mm[0,90] | 1987 | 1136 | 0 | 30 | 479 |
| centred_rectangular | 1 | 1987 | 1987 | 0 | 0 | 709 |
| centred_rectangular | 2 | 1987 | 1987 | 0 | 0 | 709 |
| centred_rectangular | m[55] | 1987 | 1087 | 0 | 86 | 420 |
| centred_rectangular | m[145] | 1987 | 1087 | 0 | 86 | 420 |
| centred_rectangular | 2mm[55,145] | 1987 | 1087 | 0 | 86 | 420 |
| hexagonal | 1 | 1987 | 1987 | 0 | 0 | 709 |
| hexagonal | m[0] | 1987 | 1087 | 0 | 86 | 420 |
| hexagonal | 2 | 1987 | 1987 | 0 | 0 | 709 |
| hexagonal | m[30] | 1987 | 1087 | 0 | 86 | 420 |
| hexagonal | 3 | 1987 | 683 | 7 | 196 | 281 |
| hexagonal | 2mm[0,90] | 1987 | 1087 | 0 | 86 | 420 |
| hexagonal | 31m[0,60,120] | 1987 | 435 | 6 | 154 | 222 |
| hexagonal | 6 | 1987 | 683 | 7 | 196 | 281 |
| hexagonal | 3m1[30,90,150] | 1987 | 435 | 6 | 154 | 222 |
| hexagonal | 6mm[0,30,60,90,120,150] | 1987 | 435 | 6 | 154 | 222 |

## Single-structure mimic classes (orbits with equal overlay)

- **hexagonal / 3 / class 1** (overlay 4 points): p(2×1) [index 2, 3 dom]; p(2×2) [index 4, 1 dom]; 
- **hexagonal / 3 / class 2** (overlay 12 points): p(√3×2√3)R90° [index 6, 3 dom]; p(2√3×2√3)R30° [index 12, 1 dom]; 
- **hexagonal / 3 / class 3** (overlay 16 points): p(4×2) [index 8, 3 dom]; p(4×4) [index 16, 1 dom]; 
- **hexagonal / 3 / class 4** (overlay 28 points): p(√7×2√7)R40.9° [index 14, 3 dom]; p(2√7×2√7)R40.9° [index 28, 1 dom]; 
- **hexagonal / 3 / class 5** (overlay 28 points): p(√7×2√7)R79.1° [index 14, 3 dom]; p(2√7×2√7)R19.1° [index 28, 1 dom]; 
- **hexagonal / 3 / class 6** (overlay 36 points): p(6×3) [index 18, 3 dom]; p(6×6) [index 36, 1 dom]; 
- **hexagonal / 3 / class 7** (overlay 48 points): p(4√3×2√3)R30° [index 24, 3 dom]; p(4√3×4√3)R30° [index 48, 1 dom]; 
- **hexagonal / 31m[0,60,120] / class 1** (overlay 4 points): p(2×1) [index 2, 3 dom]; p(2×2) [index 4, 1 dom]; 
- **hexagonal / 31m[0,60,120] / class 2** (overlay 12 points): p(√3×2√3)R90° [index 6, 3 dom]; p(2√3×2√3)R30° [index 12, 1 dom]; 
- **hexagonal / 31m[0,60,120] / class 3** (overlay 16 points): p(4×2) [index 8, 3 dom]; p(4×4) [index 16, 1 dom]; 
- **hexagonal / 31m[0,60,120] / class 4** (overlay 36 points): p(6×3) [index 18, 3 dom]; p(6×6) [index 36, 1 dom]; 
- **hexagonal / 31m[0,60,120] / class 5** (overlay 48 points): p(4√3×2√3)R30° [index 24, 3 dom]; p(4√3×4√3)R30° [index 48, 1 dom]; 
- **hexagonal / 31m[0,60,120] / class 6** (overlay 52 points): p(√7×2√7)R79.1° [index 14, 6 dom]; p(2√7×2√7)R40.9° [index 28, 2 dom]; 
- **hexagonal / 6 / class 1** (overlay 4 points): p(2×1) [index 2, 3 dom]; p(2×2) [index 4, 1 dom]; 
- **hexagonal / 6 / class 2** (overlay 12 points): p(√3×2√3)R90° [index 6, 3 dom]; p(2√3×2√3)R30° [index 12, 1 dom]; 
- **hexagonal / 6 / class 3** (overlay 16 points): p(4×2) [index 8, 3 dom]; p(4×4) [index 16, 1 dom]; 
- **hexagonal / 6 / class 4** (overlay 28 points): p(√7×2√7)R40.9° [index 14, 3 dom]; p(2√7×2√7)R40.9° [index 28, 1 dom]; 
- **hexagonal / 6 / class 5** (overlay 28 points): p(√7×2√7)R79.1° [index 14, 3 dom]; p(2√7×2√7)R19.1° [index 28, 1 dom]; 
- **hexagonal / 6 / class 6** (overlay 36 points): p(6×3) [index 18, 3 dom]; p(6×6) [index 36, 1 dom]; 
- **hexagonal / 6 / class 7** (overlay 48 points): p(4√3×2√3)R30° [index 24, 3 dom]; p(4√3×4√3)R30° [index 48, 1 dom]; 
- **hexagonal / 3m1[30,90,150] / class 1** (overlay 4 points): p(2×1) [index 2, 3 dom]; p(2×2) [index 4, 1 dom]; 
- **hexagonal / 3m1[30,90,150] / class 2** (overlay 12 points): p(√3×2√3)R90° [index 6, 3 dom]; p(2√3×2√3)R30° [index 12, 1 dom]; 
- **hexagonal / 3m1[30,90,150] / class 3** (overlay 16 points): p(4×2) [index 8, 3 dom]; p(4×4) [index 16, 1 dom]; 
- **hexagonal / 3m1[30,90,150] / class 4** (overlay 36 points): p(6×3) [index 18, 3 dom]; p(6×6) [index 36, 1 dom]; 
- **hexagonal / 3m1[30,90,150] / class 5** (overlay 48 points): p(4√3×2√3)R30° [index 24, 3 dom]; p(4√3×4√3)R30° [index 48, 1 dom]; 
- **hexagonal / 3m1[30,90,150] / class 6** (overlay 52 points): p(√7×2√7)R79.1° [index 14, 6 dom]; p(2√7×2√7)R40.9° [index 28, 2 dom]; 
- **hexagonal / 6mm[0,30,60,90,120,150] / class 1** (overlay 4 points): p(2×1) [index 2, 3 dom]; p(2×2) [index 4, 1 dom]; 
- **hexagonal / 6mm[0,30,60,90,120,150] / class 2** (overlay 12 points): p(√3×2√3)R90° [index 6, 3 dom]; p(2√3×2√3)R30° [index 12, 1 dom]; 
- **hexagonal / 6mm[0,30,60,90,120,150] / class 3** (overlay 16 points): p(4×2) [index 8, 3 dom]; p(4×4) [index 16, 1 dom]; 
- **hexagonal / 6mm[0,30,60,90,120,150] / class 4** (overlay 36 points): p(6×3) [index 18, 3 dom]; p(6×6) [index 36, 1 dom]; 
- **hexagonal / 6mm[0,30,60,90,120,150] / class 5** (overlay 48 points): p(4√3×2√3)R30° [index 24, 3 dom]; p(4√3×4√3)R30° [index 48, 1 dom]; 
- **hexagonal / 6mm[0,30,60,90,120,150] / class 6** (overlay 52 points): p(√7×2√7)R79.1° [index 14, 6 dom]; p(2√7×2√7)R40.9° [index 28, 2 dom]; 

Two-phase classes are listed in two_phase_mimics.csv (one row per configuration).
