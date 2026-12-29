# Every five-point CAT(0) metric is a spectral wire metric

[Paper](Single.pdf) · [LaTeX source](Single.tex) · [Exact checks](check_single.py) · [Output](checks.log)

Willy Nilsson with substantial AI assistance from ChatGPT and Codex · 29 December 2026

**A single measuring rule.** A spectral point gives a consistent way to price resources that connect pairs of sites. The proposed theorem says exactly which price lists are possible, up to scale, on two to five sites over any field. They are the distances of points in CAT(0) spaces. Testing the four-point box inequalities suffices.

This would settle the five-site case of [Xu’s question §7.3(1c)](https://github.com/SofiaXu/beyond-cut-bounds/blob/1efcbd13397abcb662b2092a05e1cd0e713a1a0c/paper/sections/07-open-problems.tex#L171-L174). It goes beyond knowing which inequalities hold on sums of price lists, as in the [book-cone paper](../book-cone/). A single price list must realize all ten distances simultaneously.

## What to check

- **Sections 1–4** propose a geometric decomposition. Remove as much length at the individual marks as possible. An indefinite residual form forces two planar configurations with three common marks. Translating one supporting line realizes the last distance exactly in a three-page book. Page 4 illustrates the construction.
- **Section 5** combines this with the cited spectral results to reattach the lengths.
- **Section 6** turns minimum certificate support into a semialgebraic test for graph targets. For algebraic input there is a decision procedure. The one-point optimum is a semidefinite program with blocks of order at most three. No efficient general algorithm or test for transcendental equalities is claimed.
- **Section 7** bounds the best one-point certificate below by the separate routing cost divided by $\sqrt2$. This factor is sharp. On the two-hub example with unit spokes and demands 2, 1, 1 the best single point gives $4\sqrt2$, while two cuts give the full cost 8. This does not mean every five-site optimum requires at most two points.
- **Section 8** extends the coherent direct-sum limit formula to five sites with connected target union. There is a quantitative finite-parameter error bound.

## Dependencies and scope

[Houlberg](https://aixiv.online/pdf/2612.06599) treated the four-site case, including a prescription for which pendant label to use. Our inputs include [Toyoda’s criterion](https://arxiv.org/abs/1907.09074), [Lebedeva and Petrunin’s associated form](https://arxiv.org/abs/2009.09522), the [OpenAI spectral book theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra/SpectralBooks/SpectralBookTheorem.lean#L29-L49), [Grenfell’s interpolation](https://github.com/macklpgr/shared-label-prices/blob/17e99620a7ebd7129174dffd065ee2f1da740adf/paper/gluing.tex#L33-L52) and [Xu’s duality theorem](https://certxiv.org/abs/certxiv:2612.00137v3). The geometric method behind the distortion estimate has prior work in [Hirai’s folder complexes](https://doi.org/10.1137/090767054). The [companion on squared distances](../extreme/) treats a separate extreme-ray question.

These are proposed written proofs. Independent review, a comprehensive priority check and end-to-end formalization have not been done. There is no claim of a characterization on six or more sites.

## Reproduce

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B check_single.py
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode Single.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode Single.tex
~~~

The standard-library Python script enumerates the 162 independent five-edge systems at positive generic tight-span vertices, computes all link angles with rational arithmetic and checks their shortest cycles. It also checks 2,025 translated spines, 1,215 samples of the triangular box decomposition and the sharp five-site certificate. These finite checks leave the continuous arguments and cited realization theorems to the reader.
