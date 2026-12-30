#!/usr/bin/env bash
# Run from the project root. BibTeX and the table of contents can shift page numbers.
set -euo pipefail

compile_pdf() (
  cd "$1"
  name="$2"
  pdflatex -interaction=nonstopmode -halt-on-error "$name.tex"
  bibtex "$name"
  for pass in 1 2 3 4; do
    pdflatex -interaction=nonstopmode -halt-on-error "$name.tex"
    if (( pass >= 2 )) && ! grep -Eq 'undefined (references|citations)|Warning: (Citation|Reference) .* undefined|Rerun to get|Label\(s\) may have changed|multiply defined' "$name.log"; then
      return 0
    fi
  done
  echo "LaTeX references did not stabilize in $1/$name.log" >&2
  exit 1
)

compile_pdf paper main
compile_pdf blueprint/src print
