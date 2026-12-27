# A sharp embedding of c₀ with a separable bidual

[Paper](paths.pdf) · [LaTeX](paths.tex) · [Lean project and instructions](lean/) · [Kernel replay](lean/replay.txt)

**Research draft for independent review. We make no claim of priority.** The literature searches are incomplete. Prepared for Willy Nilsson with substantial AI assistance.

The question is **Problem 27 in Chapter 11, page 256, of [Baudier and Lancien](https://arxiv.org/abs/2512.00817v1)**. The numbering comes from that book. ProofAtlas rank 27 concerns the Fontaine–Mazur conjecture, which is outside this project.

Can a Banach space whose continuous bidual is norm separable contain a coarse copy of c₀? The paper gives an affirmative construction. A single uniform and coarse embedding satisfies

    d/3 ≤ d′ ≤ max(d, √d).

Here d is the usual supremum distance and d′ is distance in the image. The factor three is optimal among all such targets, even if additive errors are allowed at large distances. [Bidual.exact_problem27 and Bidual.optimality](lean/Bidual/Optimal.lean) prove these statements from the definitions using mathlib. The label “verified” applies to the precise formal statements, with the qualifications in the verification guide.

The published questions also appear in [Baudier, Lancien, Motakis and Schlumprecht, Problem 5.15](https://arxiv.org/abs/2004.04806v1) and the broader [Braga, Lancien, Petitjean and Procházka, Problem 1.1](https://arxiv.org/abs/1909.12132v1). See [Sarı](https://arxiv.org/abs/2608.04117v2) for the related question concerning a separable dual target. His sign test inspires our lower bound. A separable dual and a target with separable bidual impose different requirements.

The proof of the main result in paths.pdf stands alone. To rebuild the PDF, run `pdflatex -halt-on-error paths.tex` three times.
