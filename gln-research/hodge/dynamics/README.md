# Multidegrees and cohomological growth of correspondences

**Willy Nilsson** · Research draft with substantial AI assistance · 29 December 2026

[Manuscript](degrees.pdf) · [LaTeX source](degrees.tex) · [Exact examples](check_degrees.py)

If we follow several rational maps in succession, their graphs on a projective variety give two possible calculations. We can compose the pullbacks as matrices, or form the graph on the common domain of definition, close it, and then take its pullback. Even the quadratic Cremona involution gives different answers. The dynamical problem concerns the second calculation.

## Proposed results

| Result | Scope |
| --- | --- |
| Theorem 1 | The numerical $G_r$ inequality of Hu–Truong, in Truong’s stronger form for effective correspondences, over the algebraic closure of a finite field. Over any algebraically closed field the algebraicity clause alone implies the inequality. We use the product polarization. |
| Theorem 2 | Unconditional bounds for traces of words and simultaneous semisimplifications in each cohomological degree. The full ordinary norm comparison follows under $D^n(X\times X)$ for the chosen realization. |
| Theorem 3 and Corollary 7 | Individual spectral radii, joint radii and peripheral Jordan bounds for finite correspondences. The individual even equalities include mixtures whose numerical radii are not log-concave. |
| Theorems 4 and 12, Corollary 13 | Dynamical degree comparison for arbitrary dynamical correspondences in dimension at most three, including odd upper bounds. In arbitrary dimension this covers degrees $0,1,2,3$ and their duals, hence all odd degrees on fourfolds. The degree-four comparison also holds on the span of algebraic classes. A sufficient condition for all degrees involves fixed pairs of varieties two dimensions lower. |
| Theorem 10 | On products of any number of factors, a bound for one Künneth component in terms of just the neighboring multidegrees. The pairing form needs no algebraic Künneth conjecture. |
| Theorem 12 and Corollary 14 | A uniform bound for products cut into blocks of bounded length. It gives comparison for a finite set of generators in arbitrary order, almost sure growth for stationary sequences, and moment estimates under the same hypotheses as Theorem 12. |
| Proposition 15 | An ample divisor on the square of a genus-five curve gives negative degree in the proposed inequality. This rules out the unrestricted choice of polarization. Hu and Truong explicitly use a product polarization after Remark 1.8. |

## Inputs and limitations

The draft builds on [Hu and Truong](https://arxiv.org/abs/2102.04405v3), [Xie](https://arxiv.org/abs/2412.01216v2), [Hu, Truong and Xie](https://arxiv.org/abs/2503.09432v1) and [Truong](https://arxiv.org/abs/2508.13882v5). The finite-field step uses Katz–Messing, Deligne and Jannsen. The general-base argument specializes a varying finite list of cycles to one fixed reduction. It compares scalar contractions and makes no assumption that the numerical groups of different fibers coincide.

The ordinary theories here are rational étale and crystalline cohomology, with the coefficient conventions in §1. The semisimplification is for the algebra of all correspondence actions in one degree. The general bound for the original matrices and semisimplicity of arbitrary geometric Frobenius remain outside the proof. In particular for fourfolds the middle-degree argument still has to control certain maps on the second cohomology of surfaces. A birational involution on a smooth rational threefold shows why an odd limsup need not be a limit.

No dependence on a recent formal arithmetic archive. No priority claim, external peer review or formal verification.

## Replay

Run `python3 check_degrees.py` with Python 3.10 or later and assertions enabled. It checks 36,090 pairs of blocks and 83,646 triples in the unsigned-minor model of monomial graphs on products of three projective lines. Of these, 29,226 pairs and 60,747 triples have nonzero defects. It also checks 1,793 half-integral coefficient identities against an independent feasibility test, including 1,157 vanishing cases. These examples do not test the specialization argument or prove the general estimates.

Rebuild the PDF with `latexmk -pdf degrees.tex`.
