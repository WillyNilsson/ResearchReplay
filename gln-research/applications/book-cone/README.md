# The cone of five-point CAT(0) distances and tensor conversion over arbitrary fields

Research draft by Willy Nilsson, 29 December 2026. Prepared with substantial AI assistance. [Read the paper](BookCone.pdf) or inspect the [source](BookCone.tex).

**Main result.** A homogeneous linear inequality on ordinary five-point distances holds throughout CAT(0) spaces if and only if it holds for placements in a three-page Euclidean book. After testing cuts, at most one choice of the two spine labels requires a nonlinear test. The proof combines a classical cut-cone reduction with a second variation at a maximizing configuration.

**Beyond five points.** With two designated anchors, the same book tests work for independently weighted tip pairs whenever each connected component of the tip demand graph is bipartite or has a single cycle. This includes an odd cycle with arbitrary attached trees and arbitrary demand weights. The two anchor coefficients at any tip can differ.

**Tensor application.** Under the [network rate and book realization theorems used by Xu](https://github.com/SofiaXu/beyond-cut-bounds/tree/1efcbd13397abcb662b2092a05e1cd0e713a1a0c/paper/sections), the cone gives an exact, field-independent feasibility test for all five-site graph-to-graph tensor conversions under asymptotic exact restriction. The paper also treats disconnected supply graphs. The test on the real rate and demand parameters is semialgebraic. It need not be computationally efficient.

**Scope.** The result concerns positive sums of ordinary distances. [Toyoda](https://arxiv.org/abs/1907.09074) and [Lebedeva–Petrunin](https://arxiv.org/abs/2009.09522) study individual five-point metrics. [Andoni–Naor–Neiman](https://arxiv.org/abs/1509.08677) discuss separation with squared distances. Our argument establishes equality of convex cones and makes no claim that every five-point CAT(0) table is a single spectral price table. The literature screen includes [Whetstone Math](https://hexagonmath.org/2612.02354v2) and [Winters](https://hexagonmath.org/pdf/2612.04670v1). No priority claim or peer review is implied.

## Reproducibility

```sh
python3 -B check_book.py
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error BookCone.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error BookCone.tex
```

[Exact checks](check_book.py) use the Python standard library. The [saved output](book-checks.log) lists the cut facet enumeration, coordinate identities, rational chord calculations and finite graph checks. These checks cover named steps in the written argument. They give no formal certification of the continuous maximization proof or the external theorems.
