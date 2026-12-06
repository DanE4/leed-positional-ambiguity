# Targets: make lean | check | computations | verify | paper | gap.   `make -j` runs independent computations in parallel.
UV   := uv run --frozen
PATH := $(HOME)/.elan/bin:$(PATH)
COMP := exact_mimics counterexample_search derivation_a_checks derivation_b_checks tool_crosscheck gap_kroute glide_extinctions

.PHONY: all lean check pins axioms computations verify paper gap $(COMP)

all: lean check computations verify

# Lean proofs: Mathlib cache, then build (about 3 minutes with the cache, much longer without).
lean:
	cd lean && lake exe cache get && lake build

# Pinned statements match the Lean sources; kernel check and axiom audit; recorded outputs match their hashes.
check: pins axioms verify
pins:
	python3 tools/check_pins.py
axioms:
	python3 tools/check_axioms.py

# Rerun every computation, rewriting computations/*/out. Needs GAP (make gap) for tool_crosscheck and gap_kroute.
computations: $(COMP)
exact_mimics:
	$(UV) python computations/exact_mimics/exact_mimics.py
counterexample_search:
	$(UV) sh computations/counterexample_search/run_all.sh
	$(UV) python computations/counterexample_search/manifest.py
derivation_a_checks:
	$(UV) sh computations/derivation_a_checks/run.sh
derivation_b_checks:
	$(UV) sh computations/derivation_b_checks/run.sh
tool_crosscheck: exact_mimics counterexample_search
	$(UV) python computations/tool_crosscheck/run.py
	$(UV) python computations/tool_crosscheck/sobrero_cases.py
gap_kroute:
	$(UV) python computations/gap_kroute/run.py
glide_extinctions: counterexample_search
	$(UV) python computations/glide_extinctions/run.py 64 24

# Compare every computations/*/out with the recorded SHA-256 hashes.
verify:
	@for d in computations/*/; do (cd $$d && shasum -a 256 -c --quiet SHA256SUMS && echo "$$d ok") || exit 1; done

# The paper (LaTeX sources and figures).
paper:
	$(MAKE) -C paper

# Pinned GAP 4.16.1 with Cryst and CrystCat under ~/.local/share/leedamb-gap (or $$LEEDAMB_GAP_HOME).
gap:
	sh tools/install_gap.sh
