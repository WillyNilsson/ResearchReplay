set -eu
T=${PDFLATEX:-pdflatex}
for f in curvature slow profiles ball girth endpoint; do
for i in 1 2 3; do "$T" -halt-on-error -no-shell-escape -interaction=batchmode "$f.tex" >/dev/null || { tail -20 "$f.log";exit 1; };done
grep -E 'Warning|Overfull|Output written' "$f.log"
done
