# Build the manuscript with pdfLaTeX (or containerized TeX Live via podman).
#
#   make            build main.pdf via podman (always runs two passes)
#   make local      build main.pdf with local pdflatex (always runs two passes)
#   make clean      remove LaTeX aux files (keep main.pdf)
#   make realclean  remove aux files and main.pdf

DOC       ?= main
RUNNER    ?= podman
TEX_IMAGE ?= docker.io/texlive/texlive:latest

MOUNT    = --security-opt label=disable -v "$(CURDIR)":/work -w /work
TEX      = $(RUNNER) run --rm $(MOUNT) $(TEX_IMAGE)
PDFLATEX = pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error

.PHONY: all pdf local clean realclean

all: pdf

pdf:
	$(TEX) bash -c "$(PDFLATEX) $(DOC).tex && $(PDFLATEX) $(DOC).tex"

local:
	$(PDFLATEX) $(DOC).tex && $(PDFLATEX) $(DOC).tex

clean:
	rm -f $(DOC).aux $(DOC).bbl $(DOC).blg $(DOC).fdb_latexmk $(DOC).fls $(DOC).log $(DOC).out $(DOC).synctex.gz $(DOC).toc

realclean: clean
	rm -f $(DOC).pdf
