# The classification theorem through GAP's crystallographic machinery

`kroute.g` is a route that takes the point groups and the domain action from GAP instead of coding
them by hand, which removes the one element the other programs share:

- The 17 plane groups come from CrystCat; their point groups come from Cryst, expressed in Cryst's
  translation basis.
- Check A: the domain action matches Cryst's own conjugation of translation subgroups by the
  space-group generators.
- Check B: the invariant prime-power superlattices are compared with the lattices of Cryst's maximal
  klassengleiche subgroups. They are equal for every symmorphic group. For the nonsymmorphic groups
  (`pg`, `p2mg`, `p2gg`, `p4gm`) Cryst's set is a proper subset: in `pg`, for example, the lattice doubled
  along the glide has no klassengleiche subgroup, because the square of the glide leaves the lattice.
- Check C: every mimic class is exactly {orbit of 2L, orbit of an index-2 sublattice of L} for a
  ρ-invariant L, and there are no mimics without an element of order 3; the number of classes equals
  the number predicted from ρ-invariant L.

For every superlattice of index at most 200 (`out/out_N100.tsv`, `out/out_N200.tsv`) mimic classes occur
only for the five groups with an element of order three, one class per orbit of ρ-invariant L.
What stays shared with the other programs is the physical definition: the overlay is the union of the
dual lattices of the domains.

Needs GAP 4.16.1 with Cryst 4.1.32 and CrystCat 1.1.13 (`make gap`, `tools/install_gap.sh`;
`LEEDAMB_GAP_HOME` if installed elsewhere).

```
uv run python computations/gap_kroute/run.py
```
`run.py` runs `run100.g` and `run200.g` (which read `kroute.g` by relative path), writes GAP's stdout
without its two package-manager notice lines to `out/`, asserts all checks and rewrites `manifest.json`.
Calling GAP directly prints those two `#I` lines in addition; drop them (`tail -n +3`) before comparing.
Runtime: about 70 s (both indices, one after the other).

Expected output hashes: `SHA256SUMS` (check with `shasum -a 256 -c SHA256SUMS` in this directory)

```
140145c29fdb955e60a64e282e780d4b0dd34e97c2f02c74bd677ac7612d3fc4  out/out_N100.tsv
ef08f238bc1977ccbe58fcb173b602b6ab7d9d25b704eff054824d40198c0ef2  out/out_N200.tsv
```
