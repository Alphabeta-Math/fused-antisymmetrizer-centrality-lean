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
document="${1:-fused-antisymmetrizer-centrality}"
case "$document" in
  fused-antisymmetrizer-centrality|fused-antisymmetrizer-kernel-and-centrality) ;;
  *) printf '%s\n' 'Choose the centrality or combined kernel manuscript.' >&2; exit 2 ;;
esac
cd -- "$project_dir/english"
pdflatex -interaction=nonstopmode -halt-on-error "$document.tex"
pdflatex -interaction=nonstopmode -halt-on-error "$document.tex"
