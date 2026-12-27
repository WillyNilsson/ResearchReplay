# Universal embeddings and separable duals

## Problem 27 and its Lean proof

[Paper](paths.pdf) · [LaTeX](paths.tex) · [Lean project and instructions](lean/) · [Kernel replay](lean/replay.txt)

**Research draft for independent review. We make no claim of priority.** The literature searches are incomplete. Prepared for Willy Nilsson with substantial AI assistance.

The question is **Problem 27 in Chapter 11, page 256, of [Baudier and Lancien](https://arxiv.org/abs/2512.00817v1)**. The numbering comes from that book. ProofAtlas rank 27 concerns the Fontaine–Mazur conjecture, which is outside this project.

Can a Banach space whose continuous bidual is norm separable contain a coarse copy of c₀? The paper gives an affirmative construction. A single uniform and coarse embedding satisfies

    d/3 ≤ d′ ≤ max(d, √d).

Here d is the usual supremum distance and d′ is distance in the image. The factor three is optimal among all such targets, even if additive errors are allowed at large distances. [Bidual.exact_problem27 and Bidual.optimality](lean/Bidual/Optimal.lean) prove these statements from the definitions using mathlib. The label “verified” applies to the precise formal statements, with the qualifications in the verification guide.

The published questions also appear in [Baudier, Lancien, Motakis and Schlumprecht, Problem 5.15](https://arxiv.org/abs/2004.04806v1) and the broader [Braga, Lancien, Petitjean and Procházka, Problem 1.1](https://arxiv.org/abs/1909.12132v1). See [Sarı](https://arxiv.org/abs/2608.04117v2) for the related question concerning a separable dual target. His sign test inspires our lower bound. A separable dual and a target with separable bidual impose different requirements.

The proof of the main result in paths.pdf stands alone. To rebuild the PDF, run `pdflatex -halt-on-error paths.tex` three times.

## Comparison with Jim Broadbent's preprint

[Jim Broadbent, *Universal snowflakes in a Banach space with separable third dual*, v1](https://hexagonmath.org/abs/2612.09354v1) also answers Problem 27. One target with separable **third** dual works for every separable metric space and every power 0 < α < 1, with bi-Lipschitz distortion depending on α. Taking the source to be c₀ gives both a coarse and a uniform embedding. This also overlaps the universality question in the companion papers.

The distinction is quantitative. Broadbent explicitly observes that his construction does not give linear compression at infinity. Our [formalized result](lean/Bidual/Optimal.lean) for c₀ gives linear compression into a target with separable **second** dual, with sharp factor three. The [written extension](metrics.pdf) prescribes any finite number of separable duals, studies linear compression and gives exact isometry thresholds for snowflakes. These are separate claims with different verification status. This comparison was added to the guide on 27 December 2026 after the papers were archived. We make no inference about priority.

## Three related manuscripts

| Draft | Question | Scope |
|---|---|---|
| [Sharp metric universality with finitely many separable duals](metrics.pdf) · [TeX](metrics.tex) | Can one target work for **every** separable metric space while the first n duals are separable? | Yes, for any fixed finite n. The optimal universal coarse Lipschitz distortion is n + 1, or n + 2 if the target must itself be a dual. The paper also treats general changes of metric, including cases where an infimum is unattained. |
| [Sharp embeddings of c₀ with finitely many separable duals](duals.pdf) · [TeX](duals.tex) | What happens when only c₀ or its integer grid needs to embed? | A separate construction based on tail suprema. The constants for c₀ improve on the universal ones for odd n. It also treats concave changes of distance. |
| [Sharp universal embeddings into a separable dual](gauges.pdf) · [TeX](gauges.tex) | Can the embedding into a separable dual be made linear on the corresponding Lipschitz-free space? | Yes, under the paper's assumptions on the change of distance. For all countable uniformly discrete spaces a common target works with optimal distortion two. |

For a separable bidual the largest exponent α such that **every** separable metric with distances raised to α embeds isometrically is log(2)/log(6), about 0.387. For a separable dual target, the exponent is 1/2, even for the linear version in the third paper. These are different target classes.

The four manuscripts share results and techniques. They should not be counted as four independent solutions of Problem 27. The three extensions are written proofs. The Lean project checks the separate proof in [paths.pdf](paths.pdf), with its own guide to the exact declarations. Each manuscript can be compiled with three pdfLaTeX passes.

### Literature

[Sarı, Remark 9](https://arxiv.org/abs/2608.04117v2) gives an earlier universal bound arbitrarily close to four for the free spaces of uniformly discrete separable spaces, and his obstruction gives a lower bound of two. [Baudier and Lancien, §4.5](https://arxiv.org/abs/2512.00817v1) discuss the free spaces for gauges, their Schur and Radon–Nikodým properties and a possible application to Problem 10. Our third companion treats that class directly. A different construction is needed for Problem 10. Some searches of recent preprints were limited by index coverage and availability.
