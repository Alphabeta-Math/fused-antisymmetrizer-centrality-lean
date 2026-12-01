# English manuscript

The LaTeX source and compiled eight-page PDF prove Conjecture 9.3 with its
precise algebra-inverse convention. The abstract identifies the problem and
the role of Ian Xiao’s string diagrams and parabolic Mackey theory.

Run `../scripts/build-english.sh` from any directory. It calls pdfLaTeX twice.
A standard TeX Live installation with `lmodern`, `microtype` and PGF/TikZ is
sufficient. On Debian/WSL with a minimal TeX installation, the script can
download and unpack `texlive-pictures` and `texlive-latex-recommended` in the
project’s ignored `.cache/texlive` directory; no sudo or system installation
is used. pdfLaTeX, the base fonts, `apt-get` and `dpkg-deb` must already exist.

The checked PDF and source hashes are recorded in `../sources/manifest.json`.
Future PDF builds may differ in creation-time metadata while using the same
LaTeX source. Formal verification status is recorded separately; the PDF
does not assert completion of a Lean proof.

The combined manuscript `fused-antisymmetrizer-kernel-and-centrality.tex`/`.pdf` adds the full original kernel-generation argument. It has passed two independent English reviews; new kernel-generation Lean certification remains pending. Build it with `../scripts/build-english.sh fused-antisymmetrizer-kernel-and-centrality`. The old centrality manuscript is retained as the source of the already verified33 endpoints.
