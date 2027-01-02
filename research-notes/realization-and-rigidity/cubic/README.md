# A cubic intersection criterion for Kottwitz cohomology

**Willy Nilsson** · January 2027 · Research draft with substantial AI assistance from ChatGPT and Codex.

[Manuscript](cubic.pdf) · [LaTeX](cubic.tex) · [Exact finite checks](check_cubic.py) · [Output](check_cubic.txt) · [Related descent paper](../realizations/)

## Proposed equivalence

Work over an algebraic closure of a finite field of characteristic $p$. At every finite prime $v$, use geometric étale cohomology for $v\ne p$ and rational crystalline cohomology at $p$. Let $T_v^j(X)$ denote the sum of the **generalized** Frobenius eigenspaces for roots of unity on $H_v^{2j}(X)(j)$. At $p$ take semilinear fixed vectors on this slope-zero summand, obtaining a vector space over $\mathbb Q_p$.

Theorem 1 proposes that the following two conditions are equivalent.

1. There is a Weil cohomology as in [Scholze, Conjecture 9.5](https://arxiv.org/abs/1712.03708), on smooth projective varieties with all finite local comparisons, with real grade equal to cohomological degree.
2. For every smooth connected center $Z\subset\mathbb P^{3r}$ of dimension strictly between zero and $r$, put $Y=\operatorname{Bl}_Z\mathbb P^{3r}$. The cubic forms

   $$x\longmapsto\int_Y x^3,\qquad x\in T_v^r(Y),$$

   have a **common rational form up to similarity**. This means that one cubic over $\mathbb Q$ for this $Y$ gives every local cubic after scalar extension, a linear change of variables and multiplication by a nonzero scalar.

There are no marked classes, specified isomorphisms or compatibility requirements between the test varieties. The test only uses rational varieties of Picard number two. One can restrict $r$ to any unbounded set.

## How the proof works

- The cubic encodes the ungraded generalized Tate ring of the center. A maximal-rank nilpotent multiplication operator recovers the grading.
- Projective bundles of distinct ranks encode any list of divisor classes. Blowing up disjoint graphs then encodes finite diagrams of varieties and maps. The Chern character supplies arbitrary cycles.
- An inverse-limit lemma for linear algebraic stabilizers gives simultaneous rational models. It allows failure of stabilization of the images on local points.
- The extension to the other Frobenius eigenvalues uses the classical Honda–Tate theorem to obtain lines after enlarging coefficients. The remaining descent is for tori, without numerical semisimplicity, positivity assumptions or the Tate conjecture.

Related blow-up techniques occur in work of Voisin, Charles, Schreieder and [Hu–Zhang](https://arxiv.org/abs/2607.18588). Hu and Zhang exhibit a full étale cohomology ring without a rational model. Their obstruction uses the action on an odd-degree space. The cubic criterion takes the generalized Tate summand in a single even degree.

**Status.** The proof is a research draft for review. The common rationality of the cubics is open. No unconditional solution to the comparison conjecture, to independence of $\ell$ or to a standard conjecture is claimed here.

## Reproduction

From this directory, with latexmk, Python 3.10 or later and SymPy (tested with 1.14.0), run

```sh
latexmk -pdf -latexoption=-no-shell-escape -outdir=build cubic.tex
python3 check_cubic.py
```

Expected output

```text
cubic product comparisons 196
weight filtration cuts 44
divisors and truncated-line tests (4, 284)
primitive string positions and odd pairs (1296, 357)
recovered graph degrees [0, 1, 2, 5]
```

The checks use exact rational algebra, including basis changes, a ring with a primitive degree-two generator and explicit models of graph blow-ups. They illustrate steps of the proof and do not test equality across cohomology theories.
