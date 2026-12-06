"""Driver: sanity checks, Q1 (broken mimics), Q2 (new coincidences). `uv run python run.py [Q1_BOUND] [Q2_BOUND]`.
Deterministic; no randomness (seed: none used). Outputs in out/ (written to .partial then renamed)."""

from __future__ import annotations

import hashlib
import os
import sys
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F

import glide as g

H = g.H
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "out")
Q1_BOUND = int(sys.argv[1]) if len(sys.argv) > 1 else 64  # index of 2L
Q2_BOUND = int(sys.argv[2]) if len(sys.argv) > 2 else 24
BF_BOUND = 12  # brute-force window check on every pattern class of index <= this
W = 2  # window half-width; asserted >= max |u|_inf over all reflection lines
GROUPS = g.groups()
HEXM = ["p6mm", "p3m1", "p31m"]

lines_out: dict[str, list[str]] = defaultdict(list)


def emit(fname, line=""):
    lines_out[fname].append(line)


def fmt_pat(r):
    a, b, d = r["S"]
    gl = r["gl"]
    s = f"S=cols(({a},0),({b},{d})) N={r['N']}"
    if gl is None:
        return s + " no glide"
    (sg, lam) = gl
    return s + f" glide sigma={sg} lam={lam}"


def beam_diff(ra, rb, G):
    """Explicit beams in overlay(ra) xor overlay(rb), as strings (lines only: torus parts must agree)."""
    lines = g.lines_of(G)
    res = []
    if ra["ov"][0] != rb["ov"][0]:
        res.append("torus part differs")
    for u, A, B in zip(lines, ra["ov"][1], rb["ov"][1]):
        for t in sorted(set(A) ^ set(B)):
            who = "only in first" if t in A else "only in second"
            res.append(f"beam t*u = ({F(t, g.D) * u[0]}, {F(t, g.D) * u[1]}) [u={u}, t={F(t, g.D)}] {who}")
    return res


def ov_equal(a, b):
    return a["ov"] == b["ov"]


# ---------------------------------------------------------------------------------------------
def _recs(name_bound):
    name, bound = name_bound
    return name, g.classes_to(GROUPS[name], bound, name)


def _bf(args):
    name, S, gl = args
    return g.brute_window(S, gl, GROUPS[name], W)


def brute_check(name, recs, pool, label):
    """ov -> window beams must be a well-defined bijection on the given pattern classes."""
    G = GROUPS[name]
    assert max(max(abs(c) for c in u) for u in g.lines_of(G) or [(0, 0)]) <= W
    rl = list(recs)
    ws = list(pool.map(_bf, [(name, r["S"], r["gl"]) for r in rl], chunksize=4))
    m1, m2 = {}, {}
    ok = True
    for r, w in zip(rl, ws):
        ok &= m1.setdefault(r["ov"], w) == w and m2.setdefault(w, r["ov"]) == r["ov"]
    return ok, len(rl), len(set(m1))


def main():
    t0 = time.time()
    # ------------------------------------------------------------------ sanity 3: square glide
    f = "sanity.txt"
    Gs = GROUPS["p4mm"]
    Ls = g.lines_of(Gs)
    S = (2, 0, 1)  # p(2x1): a1 doubled
    sg, lam = ((1, 0), (0, -1)), (1, 0)  # glide line parallel to a1 (sigma^{-T}=sigma fixes (h,0)), translation a1/2*... (1,0)
    p, q = g.parts(S, (sg, lam), Ls), g.parts(S, None, Ls)
    emit(f, "p4mm substrate, S = p(2x1) (basis (2,0),(0,1)); glide {sigma=diag(1,-1) | lam=(1,0)}: lam+sigma*lam=(2,0) in S")
    for u, a, b in zip(Ls, p[1], q[1]):
        ext = sorted(F(t, g.D) for t in set(b) - set(a))
        emit(f, f"  line u={u}: extinct t (mod 1) = {[str(t) for t in ext]}")
    ext = [F(t, g.D) for t in set(q[1][Ls.index((1, 0))]) - set(p[1][Ls.index((1, 0))])]
    assert ext == [F(1, 2)], ext
    emit(f, "  => beams (h/2, 0), h odd, are absent; the (h,0) h-even (substrate/integer) beams are present: textbook rule for a glide line")
    emit(f, "     parallel to a1 with translation a1/2 (superstructure index h of (h 0) odd absent).  PASS (asserted)")
    # pure mirror (lam=(0,0)) extinguishes nothing
    pm = g.parts(S, (sg, (0, 0)), Ls)
    assert g.canon_parts(pm) == g.canon_parts(q)
    emit(f, "  pure mirror {sigma | 0}: no extinction.  PASS (asserted)")
    # two domains on p4mm: overlay lacks (1/2,0)? (rotated domain has (0,1/2), (1/2,1/2)... but not (1/2,0))
    _key, ov = g.pattern_info(S, (sg, lam), Gs, Ls)
    _key0, ov0 = g.pattern_info(S, None, Gs, Ls)
    emit(f, f"  p4mm overlay of p(2x1) with that glide vs without: torus parts equal={ov[0]==ov0[0]}; line parts equal={ov[1]==ov0[1]}")
    emit(f, f"  -> the glide is visible in the 2-domain p4mm overlay (overlay differs from the no-glide one: {ov != ov0}); (1/2,0) is not supplied by the 90-degree domain")
    emit(f, "")

    # ------------------------------------------------------------------ enumerations (parallel over groups)
    jobs = [(n, Q1_BOUND if n in HEXM else Q2_BOUND) for n in GROUPS]
    with ProcessPoolExecutor() as pool:
        R = dict(pool.map(_recs, jobs))
        emit(f, "enumerated pattern classes: " + ", ".join(f"{n}:{len(R[n])} (index<={b})" for n, b in jobs))
        t_enum = time.time() - t0

        # -------------------------------------------------------------- sanity: plain mimic counts
        emit(f, "plain mimic classes (glides ignored): classes of S-orbits with equal torus overlay, >1 orbit")
        plain_classes = {}
        for n in GROUPS:
            byplain = defaultdict(set)
            for r in R[n].values():
                byplain[r["plain"]].add(r["S"])
            cl = [sorted(v) for v in byplain.values() if len(v) > 1]
            cl.sort()
            plain_classes[n] = cl
            ref = [len(c) for c in cl]
            emit(f, f"  {n}: index<={Q1_BOUND if n in HEXM else Q2_BOUND}: {len(cl)} classes, orbit counts {sorted(set(ref))}")
        # compare against the hunt's exhaustive table (index <=600), members' index <= bound
        tsv = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "counterexample_search", "out", "t1_exhaustive_N600_classes.tsv")
        defaultdict(int)
        hunt_by_bound = {}
        import re

        with open(tsv) as fh:
            next(fh)
            for ln in fh:
                parts = ln.rstrip("\n").split("\t")
                Ns = [int(x) for x in re.findall(r"N=(\d+)", ln)]
                hunt_by_bound.setdefault(parts[0], []).append(max(Ns))
        for n in ["p6mm", "p3m1", "p31m", "p3", "p6"]:
            bnd = Q1_BOUND if n in HEXM else Q2_BOUND
            h = sum(1 for m in hunt_by_bound[n] if m <= bnd)
            mine = len(plain_classes[n])
            emit(f, f"  hunt table (independent code, exhaustive to 600) classes with all members index<={bnd}: {h}; mine: {mine}; equal={h == mine}")
            assert h == mine, (n, h, mine)
        h200 = sum(1 for m in hunt_by_bound["p6mm"] if m <= 200)
        emit(f, f"  (p6mm classes with members <=200 in the hunt table: {h200}; expected 21 -> {'agrees' if h200 == 21 else 'DISAGREES, see README'})")
        emit(f, "  no-glide-only restriction of my overlay = plain overlay by construction; the class counts above are that sanity check.")
        emit(f, "")

        # -------------------------------------------------------------- brute-force window cross-check
        for n in GROUPS:
            sub = [r for r in R[n].values() if r["N"] <= BF_BOUND]
            ok, nr, nd = brute_check(n, sub, pool, "bf")
            emit(f, f"brute-force window check [-{W},{W}]^2 ({n}, all pattern classes index<={BF_BOUND}): {nr} patterns, {nd} distinct overlays, window partition == exact partition: {ok}")
            assert ok
        emit(f, "")

        # -------------------------------------------------------------- Q1
        q1s = "q1_summary.txt"
        q1c = "q1_pairs.csv"
        emit(q1c, "group,classA_S(2L),classB_S(S0),patA,patB,relation")
        emit(q1s, f"Q1: mimic classes {{2L, S0}} of the plain model with [Lambda:2L] <= {Q1_BOUND}; every pattern (no glide or one glide) of each member")
        for n in HEXM:
            G = GROUPS[n]
            byS = defaultdict(list)
            for r in R[n].values():
                byS[r["S"]].append(r)
            for v in byS.values():
                v.sort(key=lambda r: (r["gl"] is not None, repr(r["gl"])))
            cl = [c for c in plain_classes[n] if max(H.lat_index(s) for s in c) <= Q1_BOUND]
            assert all(len(c) == 2 for c in cl)
            tot = {"classes": len(cl), "glide_patterns": 0, "a_nomatch": 0, "b_nomatch": 0, "a_match_plain": 0, "a_match_glide_only": 0, "all_ok": 0}
            rows = []
            for c in cl:
                SA, SB = sorted(c, key=lambda s: -H.lat_index(s))  # SA = 2L, SB = S0
                assert H.lat_index(SA) == 2 * H.lat_index(SB)
                PA, PB = byS[SA], byS[SB]
                broken = False
                emit(q1s, f"  class {n}: 2L={SA} (N={H.lat_index(SA)}, glide patterns {sum(r['gl'] is not None for r in PA)}), S0={SB} (N={H.lat_index(SB)}, glide patterns {sum(r['gl'] is not None for r in PB)})")
                for X, Y, nameX, nameY in ((PA, PB, "2L", "S0"), (PB, PA, "S0", "2L")):
                    for a in X:
                        if a["gl"] is None:
                            continue
                        tot["glide_patterns"] += 1
                        none_partner = next(b for b in Y if b["gl"] is None)
                        matches = [b for b in Y if ov_equal(a, b)]
                        if not matches:
                            broken = True
                            tot["a_nomatch" if nameX == "2L" else "b_nomatch"] += 1
                            d = beam_diff(a, none_partner, G)
                            rows.append(f"  BROKEN {n}: {nameX} {fmt_pat(a)} -> no pattern of {nameY} (checked {len(Y)} incl. no glide) has the same overlay; vs {nameY} no glide, e.g. {d[0]}")
                            emit(q1c, f'{n},"{SA}","{SB}","{fmt_pat(a) if nameX=="2L" else "-"}","{fmt_pat(a) if nameX=="S0" else "-"}",broken')
                        else:
                            if nameX == "2L":
                                tot["a_match_plain" if any(b["gl"] is None for b in matches) else "a_match_glide_only"] += 1
                            emit(q1c, f'{n},"{SA}","{SB}","{fmt_pat(a) if nameX=="2L" else "-"}","{fmt_pat(a) if nameX=="S0" else "-"}",matched by {len(matches)} ({"incl. no glide" if any(b["gl"] is None for b in matches) else "glide only"})')
                if not broken:
                    tot["all_ok"] += 1
                # also: does the no-glide/no-glide pair survive?
                assert ov_equal(PA[0], PB[0])
            emit(q1s, f"{n}: {tot}")
            for r in rows[:12]:
                emit(q1s, r)
            emit(q1s, f"  ({len(rows)} broken patterns in total for {n}; first 12 listed, all in q1_pairs.csv)")
            # brute-force check of the Q1 patterns, all classes with 2L index <= 32
            sub = [r for c in cl if max(H.lat_index(s) for s in c) <= 32 for S_ in c for r in byS[S_]]
            ok, nr, nd = brute_check(n, sub, pool, "q1")
            emit(q1s, f"  brute-force window check of the Q1 patterns with 2L index <= 32 ({nr} patterns): {ok}")
            assert ok
        emit(q1s, "")

        # -------------------------------------------------------------- Q2
        q2 = "q2_counts.txt"
        q2e = "q2_examples.txt"
        emit(q2, f"Q2: pattern classes (S, no glide or one glide) with index(S) <= {Q2_BOUND}; pairs of distinct pattern classes with non-equivalent S")
        emit(q2, "group | S-orbits | pattern classes | aware-equal pairs: plain-equal | plain-DIFFERENT (new) | plain-equal but aware-different (broken) | same-S glide pairs with equal overlay")
        for n in GROUPS:
            rs = [r for r in R[n].values() if r["N"] <= Q2_BOUND]
            rs.sort(key=lambda r: (r["N"], r["S"], repr(r["gl"])))
            byov = defaultdict(list)
            byplain = defaultdict(list)
            for r in rs:
                byov[r["ov"]].append(r)
                byplain[r["plain"]].append(r)
            eq_plain = new = broken = sameS = 0
            ex_new, ex_sur, ex_same, ex_broken = [], [], [], []
            for v in byov.values():
                for i in range(len(v)):
                    for j in range(i + 1, len(v)):
                        a, b = v[i], v[j]
                        if a["S"] == b["S"]:
                            sameS += 1
                            ex_same.append((a, b))
                        elif a["plain"] == b["plain"]:
                            eq_plain += 1
                            if a["gl"] is not None or b["gl"] is not None:
                                ex_sur.append((a, b))
                        else:
                            new += 1
                            ex_new.append((a, b))
            for v in byplain.values():
                for i in range(len(v)):
                    for j in range(i + 1, len(v)):
                        a, b = v[i], v[j]
                        if a["S"] != b["S"] and a["ov"] != b["ov"]:
                            broken += 1
                            ex_broken.append((a, b))
            nS = len({r["S"] for r in rs})
            emit(q2, f"{n} | {nS} | {len(rs)} | {eq_plain} | {new} | {broken} | {sameS}")
            emit(q2e, f"== {n} ==  new coincidences (aware-equal, plain-different): {new}")
            for a, b in ex_new[:5]:
                emit(q2e, f"  NEW: {fmt_pat(a)}  ~  {fmt_pat(b)}")
            emit(q2e, f"  aware-equal & plain-equal pairs with a glide on at least one side: {len(ex_sur)}")
            for a, b in ex_sur[:3]:
                emit(q2e, f"    {fmt_pat(a)}  ~  {fmt_pat(b)}")
            emit(q2e, f"  same S-orbit, different glide, same overlay (glide invisible in overlay): {sameS}")
            for a, b in ex_same[:3]:
                emit(q2e, f"    {fmt_pat(a)}  ~  {fmt_pat(b)}")
            emit(q2e, f"  plain-equal, aware-different (mimic broken by a glide): {broken}")
            for a, b in ex_broken[:3]:
                emit(q2e, f"    {fmt_pat(a)}  vs  {fmt_pat(b)}: {beam_diff(a, b, GROUPS[n])[:1]}")

    t = time.time() - t0
    os.makedirs(OUT, exist_ok=True)
    for fname, ls in lines_out.items():
        p = os.path.join(OUT, fname)
        with open(p + ".partial", "w") as fh:
            fh.write("\n".join(ls) + "\n")
        os.replace(p + ".partial", p)
    with open(os.path.join(OUT, "SHA256SUMS.txt"), "w") as fh:
        for fn in sorted(os.listdir(OUT)):
            if fn != "SHA256SUMS.txt":
                with open(os.path.join(OUT, fn), "rb") as src:
                    fh.write(hashlib.sha256(src.read()).hexdigest() + "  " + fn + "\n")
    print(f"done in {t:.1f}s (enumeration {t_enum:.1f}s)")


if __name__ == "__main__":
    main()
