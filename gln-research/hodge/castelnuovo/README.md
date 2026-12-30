# The optimal Castelnuovo bound on complete intersection Calabi–Yau threefolds

**Willy Nilsson** · Research draft with substantial AI assistance · 30 December 2026

[Manuscript](genus.pdf) · [LaTeX](genus.tex) · [Finite checks](check_genus.py)

This draft proposes a proof of [Zhiyu Liu’s Conjecture 5.1](https://arxiv.org/abs/2407.20161v1). It asks for the largest possible arithmetic genus of a curve of degree $d$ on each smooth complete intersection Calabi–Yau threefold in ordinary complex projective space. The conjecture gives a quadratic bound with a periodic correction. The proof covers all positive degrees, including reducible and nonreduced curves.

[Yangcheng Li](https://hexagonmath.org/pdf/2612.02636v1) gives the examples attaining $G(d)$ in every degree, and proves the upper bound for hyperplane curves, for the quintic, and for $d\ge 22n$ in the other four types, where $n$ is the degree of the threefold. The present argument bounds the sum of Hilbert function defects on a very general hyperplane section. The short-length step uses our [Eisenbud–Green–Harris companion draft](../eisenbud-green-harris/). This input is also contained in [OpenAI’s earlier characteristic-zero result](https://github.com/openai/math/tree/main/preprints/Commuting-Division-Coefficient-Forms-and-the-Artinian-Eisenbud-Green-Harris-Conjecture-September-23-2026) (Corollary 1.3).

For pure curves outside hyperplanes, the proposed bound is $G(d-1)$ and is attained for $d\ge n+2$. Above the last degree in the table, every such extremal curve has a unique hyperplane carrying degree $d-1$, with a line left over. In that last degree there are examples on every smooth member that violate this description.

| Type | $n$ | Last exceptional degree |
| --- | ---: | ---: |
| Quintic | 5 | 15 |
| Quadric and quartic | 8 | 20 |
| Two cubics | 9 | 21 |
| Two quadrics and a cubic | 12 | 27 |
| Four quadrics | 16 | 34 |

Sections 7–9 extend Li’s projective bundle comparison for stable pairs and the corresponding highest-genus Gopakumar–Vafa formula to $d>n$ and $0\le j<G(d)-G(d-1)$. The vanishing for $g>G(d)$ holds in every positive degree. Existence of an extremal curve alone does not establish nonvanishing of its virtual count.

Run `python3 check_genus.py` with assertions enabled and build with `latexmk -pdf genus.tex`. The script checks the integer comparisons, including 1,370 short Hilbert function triples and the initial ranges of the long estimates. The geometric arguments, enumerative inputs and the companion paper require mathematical review. This is an unrefereed draft with no priority claim. The literature search is incomplete.
