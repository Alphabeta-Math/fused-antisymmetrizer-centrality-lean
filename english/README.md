# English manuscript

The complete twelve-page [PDF](fused-antisymmetrizer-kernel-and-centrality.pdf)
and matching [LaTeX source](fused-antisymmetrizer-kernel-and-centrality.tex)
prove Conjecture 9.2 (kernel generation) and Conjecture 9.3 (centrality).
The abstract states the full problem and the role of Ian Xiao’s string diagrams
and parabolic Mackey theory. This is the current complete manuscript.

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

The [earlier centrality-only PDF](earlier-centrality-only/fused-antisymmetrizer-centrality.pdf)
and [source](earlier-centrality-only/fused-antisymmetrizer-centrality.tex) are retained
with the requested AI usage disclaimer and ticked Lean verification label.
Build that version with `bash scripts/build-english.sh fused-antisymmetrizer-centrality`.
It covers centrality, while the complete manuscript also covers kernel generation.
Historical source and review records remain in Git history.
