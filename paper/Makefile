# The paper: tables from ../computations and ../pins.toml, figures, then the PDF.
UV := uv run --frozen --project ..
all: sync figures pdf
sync:
	$(UV) python scripts/sync.py
figures:
	$(UV) python scripts/fig_anchor.py
	$(UV) python scripts/fig_chiral.py
pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
clean:
	latexmk -C
.PHONY: all sync figures pdf clean
