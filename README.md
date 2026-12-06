# Positional ambiguity of LEED patterns from rotational domains

Code, Lean 4 proofs, exact computations, and LaTeX sources for *Positional ambiguity of LEED
patterns from rotational domains of commensurate superstructures* (D. Erős).

The compiled paper is in [`paper/main.pdf`](paper/main.pdf) (rebuilt from source by `make paper`).

## Overview

- **Lean 4 proofs (`lean/`).** The main results are formalized in Lean 4 with Mathlib and checked by
  the Lean kernel: aperture reduction, the covering lemma, the classification of mimic pairs, the
  index and domain-count formulas, and the answer to Sobrero's four open cases. Exact statement
  texts are pinned in `pins.toml`, and every theorem uses only the standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- **Exact enumerations (`computations/`).** Deterministic integer and rational enumerations up to
  index 49, 200, or 600 (depending on the script). They agree with the theorems within their bounds
  and serve as independent numerical checks, not inputs to the Lean proofs.
- **Scope.** The theorems treat exact spot positions of a single commensurate structure with all
  symmetry-equivalent domains present and no systematic extinctions. Intensities, finite resolution,
  and measured patterns are outside the scope of this work.

## How the results fit together

```mermaid
%%{init: {"theme": "base", "themeVariables": {"lineColor": "#5b6b7c", "edgeLabelBackground": "#e8edf2", "textColor": "#1e293b", "primaryTextColor": "#1e293b"}, "flowchart": {"curve": "basis", "nodeSpacing": 34, "rankSpacing": 42, "wrappingWidth": 280}}}%%
flowchart TB
  Q(["<b>Question</b><br/>When do two inequivalent superlattices share the exact<br/>same multi-domain LEED spot positions?"])

  subgraph RED["1. Reduction to lattices"]
    direction TB
    H0["<b>Aperture reduction</b> (§4)<br/>Agreement in a large enough disk implies equality everywhere<br/><i>visible_eq_iff_eq · square_covering · hex_covering</i>"]
    DEF["<b>Mimic pair</b> (§2)<br/>Equal domain overlays, not related by G<br/><i>overlay · IsMimicPair</i>"]
    H1["<b>Covering lemma</b> (§4, Cohn 1994)<br/>Single-domain cyclic patterns are never imitated<br/><i>mem_of_iUnion_eq_cyclic · cyclic_not_imitated</i>"]
  end

  subgraph CORE["2. Classification"]
    direction TB
    SUFF["<b>Sufficiency</b> (§5, Sobrero 2002 / Jehne 1977)<br/>3-fold ρ, ρL = L ⇒ 2L and index-2 sublattice of L coincide<br/><i>mimic_of_pair</i>"]
    CONV["<b>Converse</b> (§5.1)<br/>No other mimic pairs exist for any finite G and any index"]
    MAIN{{"<b>Classification theorem</b><br/>Mimic pair ⇔ G has a 3-fold rotation ρ and the pair is<br/>{2L, index-2 sublattice of L} with ρL = L<br/><i>mimic_iff</i>"}}
  end

  subgraph NUM["Independent exact computations (finite index bounds)"]
    direction TB
    C1["<b>Reference enumeration</b> · index ≤ 49 · <i>exact_mimics/</i>"]
    C2["<b>FLINT / GAP cross-check</b> · index ≤ 200 · <i>tool_crosscheck/</i>"]
    C3["<b>17 plane groups (GAP/Cryst)</b> · index ≤ 200 · <i>gap_kroute/</i>"]
    C4["<b>Counterexample search</b> · index ≤ 600, L ≤ 1000 · <i>counterexample_search/</i>"]
    C5["<b>Derivation checks</b> · <i>derivation_a_checks/, derivation_b_checks/</i>"]
    C6["<b>Glide-extinction probe</b> · <i>glide_extinctions/</i>"]
    C1 ~~~ C2 ~~~ C3 ~~~ C4 ~~~ C5 ~~~ C6
  end

  subgraph CONS["3. Consequences"]
    direction LR
    NOC3["<b>No 3-fold axis, no mimic</b><br/>Square, rectangular and centred<br/>lattices are unambiguous<br/><i>order_three_of_mimic</i>"]
    THMA["<b>Index and orbit structure</b><br/>Index a² − ab + b², ratio 2<br/>2 orbits; 1 vs 3 or 2 vs 6 domains<br/><i>mimic_index · mimicPair_index<br/>overlay_class · ncard_domains_*</i>"]
    SOB["<b>Sobrero's four open cases</b><br/>Two superlattices with ≥ 3 domains<br/>each never coincide<br/><i>mimic_domain_counts<br/>equivalent_of_three_le_domains</i>"]
  end

  OUT["<b>Not treated:</b> intensities · finite resolution · missing spots · measured data"]

  Q --> H0
  H0 -->|"exact pattern = overlay"| DEF
  DEF --> H1
  DEF --> SUFF
  H1 -->|"covering dichotomy"| CONV
  SUFF --> MAIN
  CONV --> MAIN
  NUM -. "agree within bounds" .-> MAIN
  MAIN --> NOC3
  MAIN --> THMA
  NOC3 --> SOB
  THMA -->|"domain counts"| SOB
  CONS ~~~ OUT

  classDef q fill:#f8f9fa,stroke:#475569,stroke-width:1.5px,color:#1e293b
  classDef lean fill:#f2f8f5,stroke:#2b7a5b,stroke-width:1.3px,color:#123524
  classDef main fill:#e1f1e8,stroke:#1b5e3f,stroke-width:2.5px,color:#0d2b1d
  classDef num fill:#f2f6fa,stroke:#1f4e79,stroke-width:1px,color:#122d47
  classDef out fill:#fafafa,stroke:#94a3b8,color:#475569,stroke-dasharray:3 3
  class Q q
  class H0,DEF,H1,SUFF,CONV,NOC3,THMA,SOB lean
  class MAIN main
  class C1,C2,C3,C4,C5,C6 num
  class OUT out
  style RED fill:#ffffff,stroke:#cbd5e1,color:#334155
  style CORE fill:#f7fbf9,stroke:#86b89e,color:#1b5e3f
  style CONS fill:#ffffff,stroke:#cbd5e1,color:#334155
  style NUM fill:#f7fafd,stroke:#93b4d4,color:#1f4e79,stroke-dasharray:4 3
  linkStyle default stroke:#5b6b7c,stroke-width:1.8px
```

Green boxes are proved in Lean (italics give the declaration names in `lean/SurfaceLattice/`). Blue
boxes are exact computations that agree with the theorems within their stated bounds. Section
numbers refer to [`paper/main.pdf`](paper/main.pdf).

## Repository layout

```
.gitignore
.python-version
LICENSE
LICENSE-docs
Makefile
README.md
computations/
    derivation_a_checks/
    derivation_b_checks/
    exact_mimics/
    counterexample_search/
    gap_kroute/
    glide_extinctions/
    tool_crosscheck/
lean/
    SurfaceLattice/
    SurfaceLattice.lean
    lake-manifest.json
    lakefile.toml
    lean-toolchain
pins.toml
pyproject.toml
src/
    leedamb/
tools/
    check_axioms.py
    check_pins.py
    install_gap.sh
uv.lock
paper/
```

- `lean/`: Lake project for `SurfaceLattice` (`Identifiability.lean`: aperture reduction and
  covering lemma; `Mimic.lean`: mimic classification and its consequences). Mathlib is the only
  dependency.
- `pins.toml`: pinned Lean statement texts, one entry per result in the paper.
- `computations/<name>/`: scripts, recorded outputs in `out/`, `SHA256SUMS`, and a short `README.md`.
- `src/leedamb/`: shared helpers imported by the scripts (`kinematic`: lattice and point-group
  geometry; `gap`: GAP runner).
- `tools/`: `check_pins.py` (statement pin check), `check_axioms.py` (kernel check and axiom audit),
  and `install_gap.sh` (pinned GAP installer).
- `paper/`: LaTeX sources (`main.tex`, `sections/`), generated tables (`scripts/sync.py`), figures
  (`scripts/fig_*.py`, which check every displayed equality in exact arithmetic), and the IUCr
  template files.

## Requirements

| Component | Version |
|---|---|
| [uv](https://docs.astral.sh/uv/) | 0.11.2 (any recent version reads `uv.lock`) |
| Python | 3.12 (installed by uv; recorded outputs used 3.12.0) |
| Python packages | pinned in `pyproject.toml` and `uv.lock` (`python-flint` 0.9.0, `numpy` 2.5.5, `sympy` 1.14.0, `scipy` 1.18.1, `pandas` 3.1.1, `matplotlib` 3.11.2) |
| [elan](https://github.com/leanprover/elan) + Lean | v4.36.0 (`lean/lean-toolchain`) |
| Mathlib | v4.36.0, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lean/lake-manifest.json`) |
| GAP | 4.16.1 with Cryst 4.1.32 (`72df6ca6`) and CrystCat 1.1.13 (`a1be671e`), needed only for `tool_crosscheck` and `gap_kroute`; `make gap` installs them via conda-forge and git under `~/.local/share/leedamb-gap` (override with `LEEDAMB_GAP_HOME`) |

`make verify` uses `shasum`.

## Commands

```sh
uv sync --frozen        # Python environment
make lean               # fetch Mathlib cache and build SurfaceLattice
make check              # verify statement pins, run axiom audit, check recorded hashes
make computations       # rerun all computations (make -j runs independent ones in parallel)
make verify             # verify computations/*/out against SHA256SUMS
make gap                # install pinned GAP, Cryst and CrystCat
make paper              # rebuild tables, figures, and paper/main.pdf
```

Approximate runtimes (the Lean time is for `SurfaceLattice` on top of the Mathlib cache):

| Task | Target / directory | Time |
|---|---|---|
| Lean build | `make lean` | ~1 min after cache download |
| Pins and axiom audit | `make check` | ~1 min |
| Reference enumeration (index ≤ 49) | `computations/exact_mimics` | 6 s |
| FLINT / GAP cross-check (index ≤ 200) & Sobrero cases | `computations/tool_crosscheck` | 20 s + 30 s |
| GAP/Cryst route, 17 plane groups (index ≤ 200) | `computations/gap_kroute` | 70 s |
| Counterexample search (index ≤ 600) | `computations/counterexample_search` | ~70 min CPU (parallelized) |
| Glide extinctions | `computations/glide_extinctions` | 1.5 s |
| Derivation A checks | `computations/derivation_a_checks` | 30 s |
| Derivation B checks | `computations/derivation_b_checks` | 1 min |

## Verifying the hashes

Every recorded output in `computations/*/out/` is deterministic and reproduces from the scripts in
this repository. Run `make verify` to check all outputs against their `SHA256SUMS` files, or check
one directory directly with `cd computations/<name> && shasum -a 256 -c SHA256SUMS`. Rerunning a
computation rewrites `out/` and its `manifest.json` (where present); the output hashes should remain
identical.

## Licences

- **Code and Lean sources** (everything except `paper/`): MIT, see [`LICENSE`](LICENSE) (copyright
  2026 Dániel Erős).
- **Paper text and figures** (`paper/`): CC BY 4.0, see [`LICENSE-docs`](LICENSE-docs), except the
  third-party template files below.
- **Third-party files**: `paper/iucrjournals.cls` and `paper/iucr.bst` (IUCr journal template, CC0
  1.0) and `paper/harvard.sty` (Peter Williams, 1994, distributed with that template), unmodified,
  under their own terms. Mathlib (Apache-2.0), GAP/Cryst/CrystCat, and Python packages are installed
  from their own sources under their own licences.
