# Extreme rays of squared CAT(0) distances on five points

Research draft by Willy Nilsson, 29 December 2026. Prepared with substantial AI assistance. [Paper](Extreme.pdf) · [LaTeX source](Extreme.tex) · [Five-point checks](check_extreme.py) · [Tree checks](check_trees.py) · [Saved output](checks.log)

## Main result

[Dylan Thurston asked in 2015](https://mathoverflow.net/q/204724) for the extreme rays of squared distance tables from CAT(0) spaces. The draft gives a classification for up to five labels. After identifying coincident labels, there are three types.

- A star with marked center and other marks on its rays, including line configurations.
- A tripod with **unmarked** center and two, two and one marks on its respective arms.
- A plane quadrilateral with an extra segment attached at a corner. Writing p for the corner, w for its opposite vertex and u,v for the remaining vertices, the segment pw crosses the open segment uv. The endpoint w itself may lie on uv.

[Anton Petrunin](https://mathoverflow.net/a/406833) already pointed out the quadrilateral with attached segment as an obstruction to representing every squared table by trees. Our question is which tables generate the entire cone as its extreme rays. The argument relies on [Toyoda’s five-point theorem](https://arxiv.org/abs/1907.09074) and uses the associated form viewpoint of [Lebedeva and Petrunin](https://arxiv.org/abs/2009.09522).

## A test for trees of every size

Take the smallest subtree containing the marks. Start with at least three distinct marks. Its squared table generates an extreme ray exactly when **every path between leaves contains a further mark**. Theorem 2 gives the whole face dimension. If all marks are leaves, every sufficiently small perturbation of the distance list is possible in a hyperbolic space. Otherwise the dimension is one plus the number of leaf pairs whose connecting path has no internal mark. The proof uses a hyperbolic realization after cutting at the internal marks.

**Correction during review.** An early private argument excluded the unmarked tripod. Its mistake was to infer that interlaced values with equal weighted means must coincide. The pairs $(0,2)$ and $(1,3)$ both have mean $3/2$ with respective weights $(1/4,3/4)$ and $(3/4,1/4)$. Section 4.2 handles this case directly. Neither the problem nor its answer can be reduced to the valences of the unmarked tree alone.

## Consequences

The boundary family, where the opposite vertex lies on the other diagonal, gives exactly the nonexposed extreme rays. An example takes the planar marks p = (0,0), u = (3,4), v = (3,−4) and w = (3,0) with an interval of length two attached at p. All other five-point extreme rays are exposed.

The cone has a lifted semidefinite description with 3 × 3 positive semidefinite blocks, and block size three is optimal even for four marks. For five marks a direct linear matrix inequality in the original coordinates is impossible. The lower bound adapts the two-zero pattern studied by [Fawzi](https://arxiv.org/abs/1610.04901) and [Averkov](https://arxiv.org/abs/1806.08656).

Under the [spectral comparison and book inputs](https://github.com/SofiaXu/beyond-cut-bounds/tree/1efcbd13397abcb662b2092a05e1cd0e713a1a0c/paper/sections) and [Grenfell’s opposite-groupings theorem](https://github.com/macklpgr/shared-label-prices/blob/17e99620a7ebd7129174dffd065ee2f1da740adf/paper/gluing.tex#L33-L52), each extreme ray is represented by one spectral point over any field. The companion manuscript on individual wire metrics uses a separate argument to address all five-point tables. The geometric classification in this paper does not need the tensor results.

## Reproduce

```sh
shasum -a 256 -c SHA256SUMS
python3 -B check_extreme.py
python3 -B check_trees.py
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Extreme.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Extreme.tex
```

The first script enumerates the possible labeled contact graphs and their supports subject to the necessary conditions in the proof. It independently computes the perturbation ranks of 81 stars, 81 controls where two arms initially coincide and 128 planar examples. At 32 boundary examples it also constructs a second table preserving the vanishing evaluations. Finally it checks 1,920 evaluations of the two-zero pattern.

The tree script enumerates all 1,441 labeled trees on two through six vertices. For 13,165 choices of marked sets containing the leaves, it compares the predicted dimension with the number of classes forced by tight triples. It also checks 1,005 hyperbolic Gram signatures and 168 unmarked tripods with a four-coordinate kernel relation.

These are finite checks using the Python standard library. The continuous geometry and external inputs are written arguments. No Lean verification, peer review or priority claim is implied. The general question for six or more marks remains beyond this draft.
