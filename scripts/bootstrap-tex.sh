#!/usr/bin/env bash
set -euo pipefail
project_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
tex_cache="$project_dir/.cache/texlive"
mkdir -p "$tex_cache/downloads" "$tex_cache/root"
cd -- "$tex_cache/downloads"
# Download and unpack user-local data packages; no system installation or sudo.
apt-get download texlive-pictures texlive-latex-recommended
for package in ./*.deb; do
  dpkg-deb -x "$package" "$tex_cache/root"
done
