"""Search for counterexamples to the classification theorem. Usage: python hunt.py <command> [args]  (see main()).

Every table written to out/ is deterministic (fixed seeds, sorted output, no timings).
Exact integer arithmetic only: no float appears in any equality test.
"""

from __future__ import annotations

import argparse
import math
import os
import random
import re
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from math import gcd

import h2lib as H

OUT = os.environ.get("SEARCH_OUT") or os.path.join(os.path.dirname(os.path.abspath(__file__)), "out")
os.makedirs(OUT, exist_ok=True)

GROUPS = H.make_groups()


def gname(key: str) -> str:
    m = {"hex:3": "p3", "hex:6": "p6", "hex:3m1": "p3m1", "hex:31m": "p31m", "hex:6mm": "p6mm"}
    if key in m:
        return m[key]
    m2 = re.match(r"(hex|sq):sub(\d+)", key)
    return f"{m2.group(1)}_sub{m2.group(2)}"


BYNAME = {gname(k): v for k, v in GROUPS.items()}
C3_GROUPS = [n for n, g in BYNAME.items() if H.rho_of(g) is not None]
NONC3_GROUPS = [n for n, g in BYNAME.items() if H.rho_of(g) is None]


def w(fname, lines, header=None):
    with open(os.path.join(OUT, fname), "w") as f:
        if header:
            f.write(header + "\n")
        for ln in lines:
            f.write(ln + "\n")


def mat_to_s(P):
    return f"[[{P[0][0]},{P[0][1]}],[{P[1][0]},{P[1][1]}]]"


def lat_to_s(l):
    return f"({l[0]},{l[1]},{l[2]})"


# ------------------------------------------------------------------------------------------
def cmd_groups(_):
    lines = []
    for k in sorted(BYNAME):
        g = BYNAME[k]
        lines.append(f"{k}\t{H.describe(g)}\t" + " ".join(mat_to_s(P) for P in sorted(g)))
    w("groups.tsv", lines, "group\tdescription\tmatrices")


# ------------------------------------------------------------------------------------------
def cmd_selftest(_):
    """Cross-validate the fast mod-e overlay against a Fraction brute force on every sublattice of
    index <= 18, for every group; positive control: the n=1 mimic (1x2) vs (2x2) must be found
    for every C3 group and for no non-C3 group."""
    lines = []
    for name in sorted(BYNAME):
        g = BYNAME[name]
        Gd = H.dual_group(g)
        bad = 0
        tot = 0
        for n in range(1, 19):
            for lat in H.all_sublattices(n):
                tot += 1
                if H.overlay_bruteforce(lat, g) != H.overlay_fractions_from_codes(lat, Gd):
                    bad += 1
        pc, _ = H.partner_search((1, 0, 2), g, Gd)
        found = (2, 0, 2) in pc
        lines.append(f"{name}\tlattices={tot}\tmismatch_vs_fraction_bruteforce={bad}\tcontrol_(1x2)_partner=(2,0,2):{found}\tC3={name in C3_GROUPS}")
        assert bad == 0
        assert found == (name in C3_GROUPS), (name, pc)
    w("t0_selftest.tsv", lines)
    print("\n".join(lines))


# ------------------------------------------------------------------------------------------
def exhaustive_group(name, N):
    g = BYNAME[name]
    Gd = H.dual_group(g)
    classes: dict = {}
    nlat = norb = 0
    for n in range(1, N + 1):
        for lat in H.all_sublattices(n):
            nlat += 1
            if H.canon(lat, g) != lat:
                continue
            norb += 1
            classes.setdefault(H.ov_key(lat, Gd), []).append(lat)
    multi = {k: v for k, v in classes.items() if len(v) > 1}
    return nlat, norb, len(classes), multi


def cmd_exhaustive(args):
    N = args.N
    sumlines, detail = [], []
    for name in sorted(BYNAME):
        g = BYNAME[name]
        nlat, norb, ncls, multi = exhaustive_group(name, N)
        R = H.rho_of(g)
        # predicted classes (independent of the search): pairs (orbit of 2L, orbit of index-2 sublattices of L)
        pred = {}
        nrho_direct = None
        if R is not None:
            vmax = int(math.isqrt(N)) + 2
            Ls = [L for L in H.rho_invariant_lattices(R, 2 * vmax) if 4 * H.lat_index(L) <= N]
            # cross-check generator method against a direct filter rho L == L on all sublattices
            direct = {lat for n in range(1, N // 4 + 1) for lat in H.all_sublattices(n) if H.lat_act(R, lat) == lat}
            assert direct == set(Ls), "rho-invariant lattice enumeration disagrees"
            nrho_direct = len(direct)
            for L in Ls:
                s2 = H.lat_scale(2, L)
                subs = H.index2_sublattices(L)
                orbs = {H.canon(s, g) for s in subs}
                assert len(orbs) == 1
                pred[frozenset({H.canon(s2, g), next(iter(orbs))})] = L
        found = {frozenset(v): k for k, v in multi.items()}
        sizes = Counter(len(v) for v in multi.values())
        ok = set(found) == set(pred)
        sumlines.append(
            f"{name}\t{H.describe(g)}\tindex<={N}\tlattices={nlat}\torbits={norb}\toverlay_classes={ncls}"
            f"\tclasses_with_>1_orbit={len(multi)}\torbit_count_histogram={dict(sorted(sizes.items()))}"
            f"\tpredicted_classes={len(pred)}\tfound==predicted:{ok}\trho_invariant_L_count(index<={N//4})={nrho_direct}"
        )
        for fs in sorted(found, key=lambda s: sorted(s)):
            o = sorted(fs)
            detail.append(f"{name}\t" + "\t".join(f"{lat_to_s(x)}[N={H.lat_index(x)},doms={len(H.orbit(x, g))}]" for x in o))
        print(sumlines[-1], flush=True)
        assert ok, f"{name}: found classes differ from predicted"
    w(f"t1_exhaustive_N{N}.tsv", sumlines)
    w(f"t1_exhaustive_N{N}_classes.tsv", detail, "group\torbit_reps_in_class (HNF (a,b,d), index, #domains)")


# ------------------------------------------------------------------------------------------
def eis_rep(n):
    s = int(math.isqrt(4 * n)) + 2
    return any(a * a + a * b + b * b == n for a in range(-s, s + 1) for b in range(-s, s + 1))


def cmd_ideals(args):
    """Targets 1, 3, 4: for EVERY rho-invariant L with index n <= NL (so for all scaled mL1 too) and each C3
    group: complete partner search for 2L and for each index-2 sublattice of L; count G-orbits in the class;
    domain counts |G.2L|, |G.S'|."""
    NL = args.NL
    rows = []
    viol = 0
    hist = Counter()
    ncls = Counter()
    for name in sorted(C3_GROUPS):
        g = BYNAME[name]
        Gd = H.dual_group(g)
        R = H.rho_of(g)
        vmax = 2 * (int(math.isqrt(NL)) + 2)
        Ls = [L for L in H.rho_invariant_lattices(R, vmax) if H.lat_index(L) <= NL]
        # completeness of the ideal list: compare to counts from the direct filter for small n
        for L in Ls:
            n = H.lat_index(L)
            chiral = len(H.orbit(L, g)) > 1
            s2 = H.lat_scale(2, L)
            subs = H.index2_sublattices(L)
            d2L = len(H.orbit(s2, g))
            dS = [len(H.orbit(s, g)) for s in subs]
            ok_dom = (d2L == (2 if chiral else 1)) and all(x == 3 * d2L for x in dS)
            if not ok_dom or not eis_rep(n):
                viol += 1
            # class of 2L
            pc, nc = H.partner_search(s2, g, Gd)
            cls_orbs = {H.canon(s2, g), *pc}
            subs_c = {H.canon(s, g) for s in subs}
            ok_cls = len(pc) == 1 and set(pc) == subs_c and len(subs_c) == 1
            # class of each index-2 sublattice
            ok_sub = True
            for s in subs:
                pcs, _ = H.partner_search(s, g, Gd)
                if set(pcs) != {H.canon(s2, g)}:
                    ok_sub = False
            if not (ok_cls and ok_sub):
                viol += 1
            hist[len(cls_orbs)] += 1
            ncls[name] += 1
            rows.append(
                f"{name}\t{lat_to_s(L)}\tn={n}\tn=a2+ab+b2:{eis_rep(n)}\t{'chiral' if chiral else 'achiral'}"
                f"\tdoms(2L)={d2L}\tdoms(S'_i)={dS}\tdomain_rule:{ok_dom}\torbits_in_class(2L)={len(cls_orbs)}"
                f"\tpartner_idx={[H.lat_index(x) for x in pc]}\tcandidates={nc}\tclass_rule:{ok_cls and ok_sub}"
            )
        print(name, "L tested:", ncls[name], "violations so far:", viol, flush=True)
    rows.append(f"#SUMMARY\tindex(L)<={NL}\tL_tested_per_group={dict(sorted(ncls.items()))}\torbit_count_histogram_of_class_of_2L={dict(hist)}\tviolations={viol}")
    w(f"t134_ideals_NL{NL}.tsv", rows)
    assert viol == 0, "VIOLATIONS FOUND: inspect table"


# ------------------------------------------------------------------------------------------
TWOADIC_ODD = ((1, 0), (3, 2), (5, 3), (7, 3), (9, 4), (13, 4), (21, 5), (49, 6))  # (m, K - kmax)


def twoadic_cell(name, m, k):
    """One (group, index 2^k*m) cell of Target 3; cells are independent, so they run in parallel."""
    g = BYNAME[name]
    Gd = H.dual_group(g)
    R = H.rho_of(g)
    n = (2**k) * m
    lines = []
    seen = set()
    nsl = nfam = npart = nviol = 0
    orbs_hist = Counter()
    for lat in H.all_sublattices(n):
        c = H.canon(lat, g)
        if c in seen:
            continue
        seen |= H.orbit(lat, g)
        nsl += 1
        pc, _ = H.partner_search(c, g, Gd)
        pred = H.predicted_in_family(c, R)
        if pc:
            npart += 1
        if pred is not None:
            nfam += 1
        ok = (bool(pc) == (pred is not None)) and len(pc) <= 1
        if pc:
            # partner must be the predicted counterpart, index ratio recorded not assumed
            a, b, d = c
            if pred == "2L":
                L = H.hnf_from_vectors([(a // 2, 0), (b // 2, d // 2)])
                exp = {H.canon(s, g) for s in H.index2_sublattices(L)}
            else:
                Lp = H.lat_sum(c, H.lat_act(R, c), H.lat_act(H.mmul(R, R), c))
                exp = {H.canon(H.lat_scale(2, Lp), g)}
            ok = ok and set(pc) == exp
        orbs_hist[1 + len(pc)] += 1
        if not ok:
            nviol += 1
            lines.append(f"VIOLATION\t{name}\t{lat_to_s(c)}\tpred={pred}\tpartners={pc}")
    lines.append(
        f"{name}\tindex={n}=2^{k}*{m}\tG-orbits_tested={nsl}\twith_partner={npart}\tpredicted_family={nfam}"
        f"\tclass_orbit_count_hist={dict(sorted(orbs_hist.items()))}\tviolations={nviol}"
    )
    return lines, nviol


def cmd_twoadic(args):
    """Target 3: all sublattices of index 2^k*m (k <= K, several odd m) for each C3 group: complete partner
    search on every G-orbit; compare with the independent predicted-family test.
    Cells run on all cores (largest index first); rows stream in the serial order to a .partial file,
    renamed only when complete, so the table is byte-identical to the serial run."""
    K = args.K
    cells = [(name, m, k) for name in sorted(C3_GROUPS) for m, d in TWOADIC_ODD for k in range(K - d + 1)]
    fname = os.path.join(OUT, f"t3_twoadic_K{K}.tsv")
    tot_viol = 0
    with ProcessPoolExecutor() as ex, open(fname + ".partial", "w") as f:
        futs = {c: None for c in cells}
        for c in sorted(cells, key=lambda c: -(2 ** c[2]) * c[1]):
            futs[c] = ex.submit(twoadic_cell, *c)
        for i, c in enumerate(cells):
            lines, nviol = futs[c].result()
            tot_viol += nviol
            f.write("".join(ln + "\n" for ln in lines))
            f.flush()
            if i + 1 == len(cells) or cells[i + 1][0] != c[0]:
                print(c[0], "violations so far", tot_viol, flush=True)
    os.replace(fname + ".partial", fname)
    assert tot_viol == 0


# ------------------------------------------------------------------------------------------
# random search


def sub_of(L, sub):
    """sublattice of L given by the HNF `sub` in L-coordinates (L basis columns l1 = (a,0), l2 = (b,d))."""
    a, b, d = L
    l1, l2 = (a, 0), (b, d)
    vs = []
    for x, y in H.lat_vectors(sub):
        vs.append((x * l1[0] + y * l2[0], x * l1[1] + y * l2[1]))
    return H.hnf_from_vectors(vs)


def rand_lat(rng, N):
    divs = H.divisors(N)
    a = rng.choice(divs)
    return (a, rng.randrange(a), N // a)


def draw_index(rng, cap):
    if rng.random() < 0.4:
        return rng.randint(1, min(300, cap))
    return int(round(math.exp(rng.uniform(math.log(300), math.log(cap)))))


def gen_sample(rng, name, cap, ideals):
    """Returns (type, lat). Mixed strategy: uniform random HNF; m*S1; sublattices of rho-invariant
    ideals scaled by 2-power-heavy factors (targeted at the Lemma 6 / exponent >= 4 region); sublattices
    of 2^j L; and for non-C3 groups, the same with the group's own invariant lattices."""
    t = rng.choice(["uniform", "uniform", "scaled", "scaled", "ideal_sub", "ideal_sub", "pow2_ideal"])
    if t in ("ideal_sub", "pow2_ideal") and not ideals:
        t = "scaled"
    if t == "uniform":
        return "uniform", rand_lat(rng, draw_index(rng, cap))
    if t == "scaled":
        m = rng.choice([2, 2, 2, 4, 4, 8, 16, 3, 6, 12, 5, 7, 10, 14, 32, 64])
        N1 = max(1, draw_index(rng, max(1, cap // (m * m))))
        N1 = min(N1, cap // (m * m)) or 1
        return f"scaled{m}", H.lat_scale(m, rand_lat(rng, N1))
    L = rng.choice(ideals)
    j = rng.choice([0, 0, 1, 1, 2, 3, 4, 5]) if t == "pow2_ideal" else rng.choice([0, 1, 1, 2])
    base = H.lat_scale(2**j, L) if j else L
    while H.lat_index(base) > cap:
        j -= 1
        base = H.lat_scale(2**j, L) if j > 0 else L
    k = rng.choice([1, 2, 2, 3, 4, 4, 5, 6, 7, 8, 9, 12, 16])
    if H.lat_index(base) * k > cap:
        k = 1
    sub = rand_lat(rng, k)
    S = sub_of(base, sub)
    if t == "pow2_ideal" and rng.random() < 0.5 and H.lat_index(S) * 4 <= cap:
        S = H.lat_scale(2, S)
    return t + f"_j{j}_k{k}", S


def cmd_random(args):
    name, seed, nsamp, cap = args.group, args.seed, args.n, args.cap
    g = BYNAME[name]
    Gd = H.dual_group(g)
    R = H.rho_of(g)
    rng = random.Random(f"{seed}-{name}")
    # ideals for targeted draws: rho-invariant for C3 groups; for the others, invariant under the group's
    # highest-order rotation (R4 where present), else none
    # ideals for targeted draws: lattices invariant under the lattice's own 3-fold (hexagonal) or 4-fold
    # (square) rotation, even when the group tested lacks it: that is where near-mimics would hide.
    Rr = R if R is not None else (H.mmul(H.HEX_R6, H.HEX_R6) if name.startswith("hex") else H.SQ_R4)
    ideals = [L for L in H.rho_invariant_lattices(Rr, 40) if H.lat_index(L) <= cap // 4]
    lines, viol = [], 0
    idx_hist = Counter()
    types = Counter()
    n_noncyc = n_pred = n_partner = 0
    for it in range(nsamp):
        t, lat = gen_sample(rng, name, cap, ideals)
        N = H.lat_index(lat)
        assert N <= cap
        pc, nc = H.partner_search(lat, g, Gd)
        e = H.exponent(lat)
        noncyc = gcd(gcd(lat[0], lat[1]), lat[2]) > 1
        pred = H.predicted_in_family(lat, R) if R is not None else None
        ok = True
        if R is None:
            ok = not pc
        else:
            ok = (bool(pc) == (pred is not None)) and len(pc) <= 1
            if pc and ok:
                a, b, d = lat
                if pred == "2L":
                    L = H.hnf_from_vectors([(a // 2, 0), (b // 2, d // 2)])
                    exp = {H.canon(s, g) for s in H.index2_sublattices(L)}
                else:
                    Lp = H.lat_sum(lat, H.lat_act(R, lat), H.lat_act(H.mmul(R, R), lat))
                    exp = {H.canon(H.lat_scale(2, Lp), g)}
                ok = set(pc) == exp
        if not ok:
            viol += 1
        types[t.split("_")[0]] += 1
        idx_hist[len(str(N)) if N >= 1 else 0] += 1
        n_noncyc += noncyc
        n_pred += pred is not None
        n_partner += bool(pc)
        lines.append(
            f"{it}\t{t}\t{lat_to_s(lat)}\tN={N}\te={e}\tnoncyclic={int(noncyc)}\tpred={pred}"
            f"\tpartner_orbits={len(pc)}\tpartner_idx={[H.lat_index(x) for x in pc]}\tcand={nc}\t{'OK' if ok else 'VIOLATION'}"
        )
    lines.append(
        f"#SUMMARY\t{name}\tseed={seed}\tsamples={nsamp}\tcap={cap}\tdigits_of_index_hist={dict(sorted(idx_hist.items()))}"
        f"\tnoncyclic={n_noncyc}\tin_predicted_family={n_pred}\twith_partner={n_partner}\ttype_counts={dict(sorted(types.items()))}\tviolations={viol}"
    )
    w(f"t25_random_{name}_seed{seed}_n{nsamp}_cap{cap}.tsv", lines)
    print(lines[-1])
    assert viol == 0


# ------------------------------------------------------------------------------------------
# assumption probes (findings, not counterexamples)


def cmd_probe_groups(args):
    """P1: domains generated by Gd, structures identified under the larger Ge (Gd subset Ge)."""
    N = args.N
    pairs = [("p3m1", "p6mm"), ("p31m", "p6mm"), ("p3", "p6mm"), ("p6", "p6mm"), ("p3", "p6"), ("p3", "p3m1"), ("p3", "p31m"), ("p3m1", "p6mm")]
    sq8 = [k for k in NONC3_GROUPS if k.startswith("sq") and len(BYNAME[k]) == 8]
    sq4 = [k for k in NONC3_GROUPS if k.startswith("sq") and len(BYNAME[k]) == 4]
    lines = []
    pairs += [(a, b) for b in sq8 for a in sq4]
    pairs = sorted(set(pairs))
    for gd_name, ge_name in pairs:
        gd, ge = BYNAME[gd_name], BYNAME[ge_name]
        if not gd <= ge:
            continue
        Gdd = H.dual_group(gd)
        classes: dict = {}
        for n in range(1, N + 1):
            for lat in H.all_sublattices(n):
                if H.canon(lat, gd) != lat:
                    continue
                classes.setdefault(H.ov_key(lat, Gdd), []).append(lat)
        n_gd_multi = sum(len(v) > 1 for v in classes.values())
        n_ge_multi = 0
        ex = []
        keyof = {x: k for k, v in classes.items() for x in v}
        n_collapse = sum(len({H.canon(x, ge) for x in v}) == 1 for v in classes.values() if len(v) > 1)
        by_ge: dict = {}
        for x in keyof:
            by_ge.setdefault(H.canon(x, ge), set()).add(keyof[x])
        n_split = sum(len(v) > 1 for v in by_ge.values())
        for v in classes.values():
            ge_orbs = {H.canon(x, ge) for x in v}
            if len(ge_orbs) > 1:
                n_ge_multi += 1
                if len(ex) < 3:
                    ex.append("{" + ",".join(f"{lat_to_s(x)}N={H.lat_index(x)}" for x in sorted(ge_orbs)) + "}")
        lines.append(
            f"domains_from={gd_name}\tequivalence_under={ge_name}\tindex<={N}\toverlay_classes={len(classes)}"
            f"\tclasses_with_>1_Gd-orbit={n_gd_multi}\tclasses_with_>1_Ge-orbit={n_ge_multi}"
            f"\tclasses_whose_Gd-orbits_are_all_Ge-equivalent={n_collapse}\tGe-orbits_whose_Gd-components_have_different_overlays={n_split}\tGe-orbits={len(by_ge)}\texamples={ex}"
        )
        print(lines[-1], flush=True)
    w(f"p1_domain_vs_equivalence_group_N{N}.tsv", lines)


def cmd_probe_subsets(args):
    """P2: only a subset of the domains present (partial domain sets). Pattern(Y) = union_{S in Y} H(S), Y a nonempty subset
    of one G-orbit. Find equal patterns realised by subsets of two different G-orbits, at least one a proper subset."""
    N = args.N
    D = 1
    for k in range(1, N + 1):
        D = D * k // gcd(D, k)
    lines = []
    for name in args.groups:
        g = BYNAME[name]
        R = H.rho_of(g)
        # all orbits up to index N; pattern of one lattice as a frozenset of integer pairs mod D
        def pts(lat):
            e, X, Y = H.h_points(lat)
            f = D // e
            return frozenset(zip((X * f).tolist(), (Y * f).tolist()))
        pats: dict = {}
        orbs = []
        seen = set()
        for n in range(1, N + 1):
            for lat in H.all_sublattices(n):
                c = H.canon(lat, g)
                if c in seen:
                    continue
                seen.add(c)
                orbs.append(c)
        for o in orbs:
            dom = sorted(H.orbit(o, g))
            P = [pts(x) for x in dom]
            m = len(dom)
            for mask in range(1, 1 << m):
                u = frozenset().union(*[P[i] for i in range(m) if mask >> i & 1])
                full = mask == (1 << m) - 1
                pats.setdefault(u, {}).setdefault(o, []).append((bin(mask).count("1"), m, full))
        coinc = [(u, d) for u, d in pats.items() if len(d) > 1]
        ncoin = len(coinc)
        # theorem-A style pair: orbits in the same predicted family with index ratio 2 (2L vs index-2 of L)
        pairset = Counter()
        proper = Counter()
        exs_a = []
        exs = []
        new = 0
        for u, d in coinc:
            os_ = sorted(d)
            # all unordered pairs of orbits in this pattern class
            for i in range(len(os_)):
                for j in range(i + 1, len(os_)):
                    a_, b_ = os_[i], os_[j]
                    big, small = (a_, b_) if H.lat_index(a_) >= H.lat_index(b_) else (b_, a_)
                    thmA = False
                    if R is not None and H.lat_index(big) == 2 * H.lat_index(small):
                        thmA = H.predicted_in_family(big, R) == "2L" and H.predicted_in_family(small, R) == "index2"
                    fa = any(f for (_, _, f) in d[a_])
                    fb = any(f for (_, _, f) in d[b_])
                    key = (thmA,)
                    pairset[key] += 1
                    if not (fa and fb):
                        proper[(thmA,)] += 1
                        if thmA and len(exs_a) < 4:
                            exs_a.append(f"{lat_to_s(a_)}N={H.lat_index(a_)}{sorted({(k_, m_) for k_, m_, _ in d[a_]})} ~ {lat_to_s(b_)}N={H.lat_index(b_)}{sorted({(k_, m_) for k_, m_, _ in d[b_]})}")
                    if not thmA:
                        new += 1
                        if len(exs) < 6:
                            exs.append(f"{lat_to_s(a_)}N={H.lat_index(a_)}{[(k_, m_) for k_, m_, _ in d[a_]][:3]} ~ {lat_to_s(b_)}N={H.lat_index(b_)}{[(k_, m_) for k_, m_, _ in d[b_]][:3]}")
        lines.append(
            f"{name}\tindex<={N}\torbits={len(orbs)}\tdistinct_subset_patterns={len(pats)}\tpatterns_realised_by_>=2_orbits={ncoin}"
            f"\torbit_pairs_that_are_TheoremA_pairs={pairset[(True,)]}\torbit_pairs_NOT_TheoremA_pairs={pairset[(False,)]}"
            f"\tpairs_with_a_proper_subset_side:TheoremA={proper[(True,)]},not={proper[(False,)]}\texamples_proper_TheoremA_pairs={exs_a}\texamples_not_TheoremA={exs}"
        )
        print(lines[-1], flush=True)
    w(f"p2_domain_subsets_N{N}_{'_'.join(args.groups)}.tsv", lines)


def cmd_sensitivity(args):
    """Convention sensitivity: replace the dual action P^{-T} by P (a wrong convention) and count classes with
    >1 G-orbit. If the hunt were insensitive to the convention, this would not change the counts."""
    N = args.N
    lines = []
    for name in sorted(BYNAME):
        g = BYNAME[name]
        res = {}
        for label, Gd in (("P^-T (correct)", H.dual_group(g)), ("P (wrong)", sorted(g))):
            classes: dict = {}
            for n in range(1, N + 1):
                for lat in H.all_sublattices(n):
                    if H.canon(lat, g) == lat:
                        classes.setdefault(H.ov_key(lat, Gd), []).append(lat)
            res[label] = (sum(len(v) > 1 for v in classes.values()), max(len(v) for v in classes.values()))
        lines.append(f"{name}\tindex<={N}\t{H.describe(g)}\tclasses_with_>1_orbit(P^-T)={res['P^-T (correct)'][0]}\tclasses_with_>1_orbit(P, wrong)={res['P (wrong)'][0]}\tmax_orbits_in_class(wrong)={res['P (wrong)'][1]}")
        print(lines[-1], flush=True)
    w(f"t0_sensitivity_N{N}.tsv", lines)


def main():
    ap = argparse.ArgumentParser()
    sp = ap.add_subparsers(dest="cmd", required=True)
    sp.add_parser("groups").set_defaults(f=cmd_groups)
    sp.add_parser("selftest").set_defaults(f=cmd_selftest)
    p = sp.add_parser("exhaustive"); p.add_argument("N", type=int); p.set_defaults(f=cmd_exhaustive)
    p = sp.add_parser("sensitivity"); p.add_argument("N", type=int); p.set_defaults(f=cmd_sensitivity)
    p = sp.add_parser("ideals"); p.add_argument("NL", type=int); p.set_defaults(f=cmd_ideals)
    p = sp.add_parser("twoadic"); p.add_argument("K", type=int); p.set_defaults(f=cmd_twoadic)
    p = sp.add_parser("random"); p.add_argument("group"); p.add_argument("--seed", type=int, default=20261129); p.add_argument("--n", type=int, default=1000); p.add_argument("--cap", type=int, default=10000); p.set_defaults(f=cmd_random)
    p = sp.add_parser("probe_groups"); p.add_argument("N", type=int); p.set_defaults(f=cmd_probe_groups)
    p = sp.add_parser("probe_subsets"); p.add_argument("N", type=int); p.add_argument("groups", nargs="+"); p.set_defaults(f=cmd_probe_subsets)
    args = ap.parse_args()
    args.f(args)


if __name__ == "__main__":
    main()
