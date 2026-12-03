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
document="${1:-fused-antisymmetrizer-kernel-and-centrality}"
case "$document" in
  fused-antisymmetrizer-kernel-and-centrality) ;;
  fused-antisymmetrizer-centrality) ;;
  *) printf '%s\n' 'Choose the complete manuscript or the earlier centrality-only manuscript.' >&2; exit 2 ;;
esac
if [[ "$document" == fused-antisymmetrizer-centrality ]]; then
  cd -- "$project_dir/english/earlier-centrality-only"
else
  cd -- "$project_dir/english"
fi
pdflatex -interaction=nonstopmode -halt-on-error "$document.tex"
pdflatex -interaction=nonstopmode -halt-on-error "$document.tex"
