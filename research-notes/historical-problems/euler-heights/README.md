# Small rational points on genus-one curves and four questions of Euler

[Paper, 21 pages](euler.pdf) · [LaTeX](euler.tex) · [Algebra checks](check_euler.py) · [Companion on local obstructions](../euler-products/)

Willy Nilsson, with substantial AI assistance. Research draft, 31 December 2026. No claim of priority, independent peer review or formal verification.

**These results depend on the preprint theorems below.** We prove deductions from their statements. We have not independently verified those sources. The companion on local obstructions has a separate proof.

## What the bounds say

How far might one have to search for a point when even its class modulo multiples is prescribed? For the integral elliptic curve $y^2=x^3+Ax+B$, put $M=\max(2,|A|^{1/4},|B|^{1/6})$. Theorem 2.1 gives a representative of every class modulo $d$ with canonical height $O_\varepsilon(d^2M^{1+\varepsilon})$. Corollary 2.3 supplies a much larger numerical cutoff. Heights here are **logarithmic**. The resulting exhaustive search can be impractical.

* Theorem 2.5 gives an ordered Mordell–Weil basis bound. In particular the maximum canonical height is at most $C_\varepsilon \mathcal N^\varepsilon \exp(h_{\rm Fal}(E/\mathbb Q))$ with $\mathcal N$ the conductor. This gives the ground-field version of [Lang's 1983 Conjecture 3](https://doi.org/10.1007/978-1-4757-9284-3_7) as formulated by [Surroca Ortiz, equation (3) and Remark 5.2](https://arxiv.org/abs/0801.1054), without the two rank factors. [Pham](https://hexagonmath.org/abs/2612.09529) already gives closely related leading-coefficient and regulator estimates. The deduction uses individual successive minima.
* Section 3 transfers the bound to soluble genus-one models of degrees two through five. It gives a uniform counting result and a separate numerical bound for diagonal pairs of quadrics.
* Section 4 treats [Euler E696](https://scholarlycommons.pacific.edu/euler-works/696/) and [E702](https://scholarlycommons.pacific.edu/euler-works/702/). For the symmetric quartic, simultaneous squares and both rational products, a soluble parameter $m$ has a witness of logarithmic height $O_\varepsilon((2+|m|)^{1/2+\varepsilon})$. The paper includes the torsion and degenerate cases and distinguishes solutions on the diagonal. [Hua, Problems 17–18](https://hexagonmath.org/abs/2612.07130) already points out decidability of the two homogeneous questions. [Pham](https://hexagonmath.org/abs/2612.04924) treats decidability of rational points on general abelian torsors.
* Sections 5–7 give density and joint parity laws. Each homogeneous question has infinitely many ratios for at least half the parameters in lower density on every fixed progression. The exact soluble density for the varying-$j$ families remains undetermined.

## Dependencies and checks

The numerical height results use strong BSD and the Riemann hypothesis for elliptic curves over the rationals. Theorem 2.5 separately uses $abc$. The short central-value decision method needs strong BSD alone. See the [pinned OpenAI collection](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/history.md) and the bibliography for individual preprints.

The integer and three-curve parity laws use rank equality and ordinary two-point Liouville cancellation. The prime result uses [Hughes](https://arxiv.org/abs/2612.15815). Only the general graph formula and the arbitrary runs use the [all-orders result of Vojdanovski, version 2](https://hexagonmath.org/abs/2612.02033v2). The twist section uses rank equality and the signed squarefree Goldfeld density and mean theorems.

Run `python3 check_euler.py` for 1,024 product specializations, 336 halving identities and 384 pairs of diagonal equations. This is a finite diagnostic of algebraic identities only. Rebuild with `latexmk -pdf euler.tex`.
