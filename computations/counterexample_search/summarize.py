"""Aggregate numbers from out/*.tsv for SUMMARY.md (deterministic)."""
import glob, os, re
from collections import Counter

OUT = os.environ.get("SEARCH_OUT") or os.path.join(os.path.dirname(os.path.abspath(__file__)), "out")
rd = lambda f: open(f).read().splitlines()

print("== t1 exhaustive ==")
for f in sorted(glob.glob(f"{OUT}/t1_exhaustive_N*[0-9].tsv")):
    print(os.path.basename(f))
    for ln in rd(f):
        c = ln.split("\t")
        print("  ", c[0], c[2], c[3], c[4], c[6], c[7], c[9])

print("== t134 ideals ==")
for f in sorted(glob.glob(f"{OUT}/t134_ideals_NL*.tsv")):
    rows = rd(f)
    print(os.path.basename(f), rows[-1])
    ch = Counter()
    for r in rows[:-1]:
        c = r.split("\t")
        ch[(c[0], c[4], c[5], c[6], c[8].split("=")[1])] += 1
    for k in sorted(ch):
        print("  ", k, ch[k])

print("== t3 twoadic ==")
for f in sorted(glob.glob(f"{OUT}/t3_twoadic_K*.tsv")):
    rows = rd(f)
    tot = Counter()
    maxk = {}
    for r in rows:
        if r.startswith("VIOLATION"):
            print(r)
            continue
        c = r.split("\t")
        g = c[0]
        orb = int(c[2].split("=")[1]); wp = int(c[3].split("=")[1]); pf = int(c[4].split("=")[1]); v = int(c[6].split("=")[1])
        tot[g, "orbits"] += orb; tot[g, "with_partner"] += wp; tot[g, "pred"] += pf; tot[g, "viol"] += v
        m = re.match(r"index=(\d+)=2\^(\d+)\*(\d+)", c[1])
        mk = (g, int(m.group(3)))
        maxk[mk] = max(maxk.get(mk, 0), int(m.group(2)))
    print(os.path.basename(f))
    for g in sorted({k[0] for k in tot}):
        print("  ", g, {k[1]: v for k, v in tot.items() if k[0] == g})
    print("   max 2-exponent per odd m:", sorted({(m, k) for (g, m), k in maxk.items()}))

print("== t25 random ==")
tot = Counter(); N_all = []
bygroup = {}
for f in sorted(glob.glob(f"{OUT}/t25_random_*.tsv")):
    rows = rd(f)
    s = rows[-1]
    g = s.split("\t")[1]
    n = int(re.search(r"samples=(\d+)", s).group(1))
    v = int(re.search(r"violations=(\d+)", s).group(1))
    wp = int(re.search(r"with_partner=(\d+)", s).group(1))
    nc = int(re.search(r"noncyclic=(\d+)", s).group(1))
    pr = int(re.search(r"in_predicted_family=(\d+)", s).group(1))
    Ns = [int(re.search(r"\tN=(\d+)\t", r).group(1)) for r in rows[:-1]]
    Es = [int(re.search(r"\te=(\d+)\t", r).group(1)) for r in rows[:-1]]
    cand = [int(re.search(r"\tcand=(\d+)\t", r).group(1)) for r in rows[:-1]]
    bygroup[g] = (n, v, wp, nc, pr, max(Ns), sum(x > 200 for x in Ns), sum(x > 1000 for x in Ns), max(Es), max(cand))
    N_all += Ns
print("group: samples, violations, with_partner, noncyclic, in_predicted_family, max_index, #index>200, #index>1000, max_exponent, max_candidates_tested")
for g in sorted(bygroup):
    print("  ", g, bygroup[g])
print("   total samples:", len(N_all), "violations:", sum(v[1] for v in bygroup.values()))
edges = [1, 10, 100, 200, 300, 1000, 3000, 10001]
h = [(edges[i], edges[i + 1] - 1, sum(edges[i] <= x < edges[i + 1] for x in N_all)) for i in range(len(edges) - 1)]
print("   index distribution (lo, hi, count):", h)

print("== probes ==")
for f in sorted(glob.glob(f"{OUT}/p*.tsv")):
    print(os.path.basename(f))
    for ln in rd(f):
        print("  ", ln[:700])
