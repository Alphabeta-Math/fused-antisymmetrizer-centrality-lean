# English manuscript

The complete twelve-page [PDF](fused-antisymmetrizer-kernel-and-centrality.pdf)
and matching [LaTeX source](fused-antisymmetrizer-kernel-and-centrality.tex)
prove Conjecture 9.2 (kernel generation) and Conjecture 9.3 (centrality).
The abstract states the full problem and the role of Ian Xiao’s string diagrams
and parabolic Mackey theory. This is the sole current English manuscript.

All 43 Lean endpoints have compiled and passed native dependency-graph
verification. See the [completion record](../verification/KERNEL_COMPLETION.md)
and [replay instructions](../verification/WORKSPACE_REPLAY.md).

Run `bash scripts/build-english.sh` from the repository root, or invoke that
script by its full path from any directory. It builds the complete manuscript
with two pdfLaTeX passes. A standard TeX Live installation with `lmodern`,
`microtype` and PGF/TikZ is sufficient. On Debian/WSL with a minimal TeX
installation, the script can download and unpack `texlive-pictures` and
`texlive-latex-recommended` into the ignored `.cache/texlive` directory;
no sudo or system installation is used. pdfLaTeX, base fonts, `apt-get` and
`dpkg-deb` must already exist.

The [reviewed manuscript receipt](../docs/kernel-generation/english-receipt.json)
records the full paper’s source and PDF hashes. Future builds can differ in
creation-time metadata.

The superseded centrality-only PDF and source were removed from the current
tree. Historical review and source records still describe that earlier
manuscript; their exact source remains available in
[Git history](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/tree/16af9ef448fa44a9702d115c419ee5007c56cd68/english).
