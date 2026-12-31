# Sharp Schatten thresholds in algebraic K-theory from the Gauss–Manin connection

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Read the paper](universal.pdf) · [LaTeX entry point](universal.tex)

The proposed classification applies to every smooth projective complex variety $X$, every degree $i$ and every two-sided ideal $J$ of compact operators containing some finite Schatten class. The group on the algebraic side is the split fibre with discrete coefficients and algebraic tensor products.

## How to read the result

Given an integral class in $KU^{-i}(X)$, let $v$ be its degree-$m$ Chern component and put $a=(m+i)/2$. For the weak Schatten ideal of index $P\ge2$ an integer, the test in every component and derivative order $s$ is

$$
\nabla^s v\in F^{a-s-b_s}H^m_{\rm dR}(X/\mathbb C),
\qquad b_s=\max(0,\lfloor(P+1-2s)/3\rfloor).
$$

Here $\nabla^s$ means every iterated directional derivative for the absolute Gauss–Manin connection. The test stops when $b_s$ first reaches zero. The order zero condition is the Hodge level bound. Sections 9 and 10 give the formula and exact threshold for arbitrary ideals in the stated class. All torsion lifts.

For example, on a single elliptic cube we give two integral topological classes of cohomological degree three, both of level one. For $i=1$ the first needs weak Schatten index 2 and the second needs index 4. On elliptic powers the number of distinct answers in the same degree and level is unbounded. The examples realize exactly the possible positive thresholds, 2 and all integers from 4 on. At a positive threshold the weak ideal works and the ordinary Schatten ideal of that index fails.

The kernel calculation in Theorems 1 and 7 is separate. It applies to ordinary cyclic homology, including smooth nonproper varieties in Theorem 1. Its proof uses a finite portion of a resolution, with one circle step costing three powers and one step resolving scalar differentials costing two.


## Scope and dependencies

The integral conclusion depends on the companion drafts on [trace-class lifts](../trace-levels/), [Betti comparison](../betti/), [absolute Hochschild homology](../rapid-homology/), [positive](../positive/) and [negative](../negative/) K-theory and their cited inputs. The proof uses the algebraic de Rham comparison, hard Lefschetz and the absolute Gauss–Manin connection. The appendix explains the equivariant normalization used in passing to forms. We invite independent review, particularly of the filtered equivariant factorizations, the periodic character comparison and the degeneration in Lemma 17. No claim of priority.

This calculates the image with operator coefficients. The ordinary rational Hodge conjecture, which requires algebraic cycles, remains open. Even for a fixed variety the tests require actual information about de Rham classes and their periods.

## Reproducing the checks

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error universal.tex
python3 checks.py
python3 examples.py
```

The scripts use the Python standard library. The first checks filtration bounds, signs, Taylor multiplication and the derivative test in split models. The second checks the leading terms of the elliptic examples in a cubic number field and compares the predicted thresholds with a direct search over the allowed columns. These are finite calculations. They do not verify any comparison theorem, spectral sequence argument, transcendence input or infinite-dimensional assertion.
