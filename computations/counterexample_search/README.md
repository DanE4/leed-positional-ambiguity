# Exhaustive and random search for exceptions to the classification theorem

A program written from the definitions alone (`h2lib.py`, `hunt.py`; no code shared with
`../exact_mimics` or the derivation checks). It looks for overlay classes that contradict the
classification theorem: a class with more than two orbits, a mimic pair without a 3-fold rotation in
the point group, or a pair that is not of the form {2L, index-2 sublattice of L}. It finds none.
This is a finite search, not a proof; anything outside the ranges below is not covered.

Method: sublattices of ℤ² are stored as Hermite normal forms; each overlay is a set of integer pairs
modulo the exponent; domains act on the torus by the inverse transpose; every equality test is integer
equality. For a given S the partner search returns every S' of any index with the same overlay that is
not G-equivalent to S, without using the theorem's index ratio. Groups: 18 point groups, one for each
conjugacy class of subgroups of the hexagonal and square holohedries, covering all 13 arithmetic classes
of finite subgroups of GL(2, ℤ); five contain a 3-fold rotation (`p3`, `p6`, `p3m1`, `p31m`, `p6mm`),
13 do not (`hex_sub*`, `sq_sub*`).

| Output (`out/`) | Range | What it is |
|---|---|---|
| `t0_selftest.tsv`, `t0_sensitivity_N150.tsv` | index up to 18, 150 | fast overlay against a Fraction brute force on all 277 sublattices of index at most 18; the control pair (1×2) / (2×2) is found for the five 3-fold groups and for no other; acting with P instead of P⁻ᵀ gives thousands of spurious mimics |
| `t1_exhaustive_N600*.tsv` | every superlattice of index at most 600 (296 729), 18 groups | classes with more than one orbit, and their orbit counts |
| `t134_ideals_NL1000.tsv` | every ρ-invariant L with [Λ:L] up to 1000 (607 per group with a 3-fold rotation) | partner search on 2L and on each index-2 sublattice of L; domain counts |
| `t3_twoadic_K12.tsv` | indices 2ᵏ·m for the 3-fold groups (m = 1: k ≤ 12; m = 3: k ≤ 10; larger m: smaller k) | partners exist exactly for the predicted family |
| `t25_random_*.tsv` | 46 000 random superlattices of index up to 10⁴, seed 20261129 | 4 000 per 3-fold group, 2 000 per group without; not uniformly distributed |
| `p1_*`, `p2_*` | index up to 200 and 40 | probes of the assumptions: domain group smaller than the equivalence group; only a subset of the domains present |
| `groups.tsv`, `summary_numbers.txt` | | the groups as integer matrices; the summary counts derived from the tables |

`out/summary_numbers.txt` has the figures quoted in the paper: 91 multi-orbit classes for `p3` and `p6`
and 55 for `p3m1`, `p31m`, `p6mm` up to index 600, each with exactly two orbits; none for the 13 other
groups; no violation in the 46 000 random samples. The probes are findings about the assumptions, not
exceptions to the theorem: with only a subset of the domains present the only coincidences are pairs of
the theorem, plus one chiral effect (a mirror group, [Λ:L] = 7: one of the two mirror domains of 2L,
index 28, matches three of the six domains of an index-2 sublattice of L, index 14); and acting with P instead of P⁻ᵀ gives
1 082 spurious classes for `p3` below index 150 instead of 23.

```
uv run sh computations/counterexample_search/run_all.sh      # SEARCH_OUT=<dir> writes the tables elsewhere
uv run python computations/counterexample_search/manifest.py
```
Runtime: about 70 min of CPU time (independent jobs run in parallel through `xargs -P 12`; the 2-adic family dominates
and splits its own cells over all cores). Every table in `out/` is deterministic (fixed seeds, sorted
output). `manifest.json` has the hash of every script and output.

Expected output hashes: `SHA256SUMS` (check with `shasum -a 256 -c SHA256SUMS` in this directory)

```
8284bf64a0934f1b9721f58018a9565e006109112651e90bdf11a8f59a761656  out/groups.tsv
baba794caefdebc4c964ce7edcaca9d4c7e2ae8b5f086390385e6a0706e31289  out/p1_domain_vs_equivalence_group_N200.tsv
fc80a255c6173bba06406211e438bbf9ad53ac15871ff5cfbadc8fc925325ab3  out/p2_domain_subsets_N40_hex_sub0_hex_sub1_hex_sub2_hex_sub3_hex_sub5_sq_sub0_sq_sub1_sq_sub2_sq_sub3_sq_sub4_sq_sub5_sq_sub6_sq_sub7.tsv
e1403926136b28165ad04165b9e20db417a9e0c1951c75e5dc519fa9a348cb47  out/p2_domain_subsets_N40_p3_p6_p3m1_p31m_p6mm.tsv
dc520a4ab252aa778479b282f0c473596ad9a25d5bd91a208b5ce79159c3e9c8  out/summary_numbers.txt
97a5a4c83991d46a7327b5ea4f72b63528c36a24a79c439ec5db616416553610  out/t0_selftest.tsv
837296d4171b6d9bf87772f64a3eb160babb60d93849aeac72bbb3daf068bcf2  out/t0_sensitivity_N150.tsv
8cd329ec0ea1022fb1c11a324a974ebcf23e409ca30383d5914eaaa81a1e088e  out/t134_ideals_NL1000.tsv
94657875ef40b2c4fed1e4062e78f025c74f43a9190891d40f63118c4a1e9986  out/t1_exhaustive_N600.tsv
982fd5f20c88c41a4f7b00592f24abd3ca5cd3e00f88b866307676a09b396e69  out/t1_exhaustive_N600_classes.tsv
1336d492b107ca1253bad973fa2a082a277b61e87be33ac9a3c8413a87a5acca  out/t25_random_hex_sub0_seed20261129_n2000_cap10000.tsv
053e1cc734e413fe396c6feb9f33c8fc082857762fc9ff8d9aef490bc4db800c  out/t25_random_hex_sub1_seed20261129_n2000_cap10000.tsv
4f52ce00e3c7c3a77c42ffc9dcf63d78e4d0ef48208df806a88f86860fa2ea03  out/t25_random_hex_sub2_seed20261129_n2000_cap10000.tsv
134f2b84e13b1312d2b80f17596a9c9d0a9ff208cddf9847525ee1af608a78fc  out/t25_random_hex_sub3_seed20261129_n2000_cap10000.tsv
0a21b047f7381485816a52b6e75677fd1fab4f88691522e072fd473eb2ef1c08  out/t25_random_hex_sub5_seed20261129_n2000_cap10000.tsv
18c78cbdfa046cad13fab997aa0efeb4595a1eec56b0526d86dedece7a21b278  out/t25_random_p31m_seed20261129_n4000_cap10000.tsv
4a6b294e5db15b914be7950a35a8d6fb229a09cc95f1673869b4bd6b607362a1  out/t25_random_p3_seed20261129_n4000_cap10000.tsv
bc7548763bffea27f74ce793c2f80f8780fa7e7f26e43455ecebebec4982f77f  out/t25_random_p3m1_seed20261129_n4000_cap10000.tsv
d97bfff00eec78dd4f32ff2d019d53db03adc6eabbdd5a376e57aae874a8db1a  out/t25_random_p6_seed20261129_n4000_cap10000.tsv
2f4eabaec28eaff638dc0e1b017553fba8dc7a1b10ff9fb24a9b3cd7fdc0956b  out/t25_random_p6mm_seed20261129_n4000_cap10000.tsv
d79a6617e21ccf890badf67eab81477514372093ca7823577d5467cc4b28f34a  out/t25_random_sq_sub0_seed20261129_n2000_cap10000.tsv
4d89ec433fba63c66a5f3000e449d1695ebf2e0a832eb94252b52a807e374161  out/t25_random_sq_sub1_seed20261129_n2000_cap10000.tsv
c2d7c71919c7a6da71dbf77972f3d8b991cdcd5cbe930fdc9128cf0b6dfac9f4  out/t25_random_sq_sub2_seed20261129_n2000_cap10000.tsv
b9ca9f3bc841bdacb24a131c499cc92316b7bf3a8f79ac631344c67609023397  out/t25_random_sq_sub3_seed20261129_n2000_cap10000.tsv
a97b8eb55dea52d421800c0bcd2a9d4806ad24c3edc85a8a2ecc750349aab7aa  out/t25_random_sq_sub4_seed20261129_n2000_cap10000.tsv
0beffc9aba6f29d6f18298673570a57b3d8c43ad6f8c989e6bfe2bb0e9f8a0a3  out/t25_random_sq_sub5_seed20261129_n2000_cap10000.tsv
cfbf440bece60dc9b39ca6b70fe9e23dcbaad154d45c55cea5bffb03acc80815  out/t25_random_sq_sub6_seed20261129_n2000_cap10000.tsv
e9aae670bb4385ccc0cfd86ece6f96a37bced61932c6106239a165f222678838  out/t25_random_sq_sub7_seed20261129_n2000_cap10000.tsv
5e4b66a0e6a67f22e5adb7eab27b1a6c89422d342f85b3a812d98552dacb8972  out/t3_twoadic_K12.tsv
```
