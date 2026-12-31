# Four pieces for a square with any finite set of nails

[Read the paper](veneer.pdf) · [LaTeX source](veneer.tex) · [Optional finite checks](check.py)

**Four pieces are necessary and sufficient for Dudeney’s Square of Veneer.** A five-inch square carries 16 nails at the interior inch marks. The task is to cut it into the fewest pieces that can form two unequal squares without a cut hitting a nail. Dudeney’s squares have sides 25/13 and 60/13 inches.

The lower bound holds for every pair of positive output sizes, including equal sizes. Each piece moves by a single plane isometry into one of the two separate output squares. Reflections, disconnected pieces and arbitrary boundaries are allowed. The proof permits null sets of overlap.

The upper bound allows **any finite set of forbidden points**. Choose the grid denominator from the family `2m(m+1)+1` to miss the forbidden points. The resulting four connected polygons form squares with side ratio `(2m+1) : 2m(m+1)`. The construction chooses the ratio. Whether four suffice for every prescribed ratio is a separate question.

## Evidence and sources

* [Knuth’s index](https://cs.stanford.edu/~knuth/dudeney-twd.txt) identifies the puzzle with no. 300 in *The Weekly Dispatch* on 12 November 1899. The [1917 book, no. 159](https://www.gutenberg.org/files/16713/16713-h/16713-h.htm#X_159_THE_SQUARE_OF_VENEER) explicitly asks for the fewest pieces and gives a four-piece construction.
* [Dudeney, Audited](https://github.com/zach7036/dudeney-audited/blob/dee617c398acfb4d13276638353457d3b1b249a9/audit/p159.json) checks the construction and ten discrete searches for three pieces. [Timmermans](https://pyth.eu/uploads/user/ArchiefPDF/Pyth44-3.pdf#page=30) describes families of four-piece constructions.
* The proof uses the relative motion of two pieces and the signed edge invariant from [DannyExperiments’ treatment of the Joiner’s Problem](https://doi.org/10.5281/zenodo.24831124). The paper gives the argument and further references.

To reproduce the finite checks run `python3 check.py` with Python 3.8 or later. This checks the small integer cases in the fixed-point argument and verifies the four-piece layouts for `m` from 1 through 12, including the original nails. The general theorems are proved in the paper. Build the paper with `latexmk -pdf veneer.tex` and a TeX Live installation with TikZ.

Research draft by Willy Nilsson with substantial AI assistance. No priority claim, independent peer review or formal verification.
