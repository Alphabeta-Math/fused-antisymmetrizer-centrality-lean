#!/usr/bin/env bash
set -euo pipefail
project_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
tex_tree="$project_dir/.cache/texlive/root/usr/share/texlive/texmf-dist/tex"
if [[ -d "$tex_tree" ]]; then
  export TEXINPUTS="$tex_tree//:${TEXINPUTS:-}:"
fi
if ! kpsewhich tikz.sty >/dev/null || ! kpsewhich microtype.sty >/dev/null; then
  bash "$project_dir/scripts/bootstrap-tex.sh"
  export TEXINPUTS="$tex_tree//:${TEXINPUTS:-}:"
fi
cd -- "$project_dir/english"
pdflatex -interaction=nonstopmode -halt-on-error fused-antisymmetrizer-centrality.tex
pdflatex -interaction=nonstopmode -halt-on-error fused-antisymmetrizer-centrality.tex
