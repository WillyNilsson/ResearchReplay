# The Eisenbud–Green–Harris conjecture through socle degree six

**Willy Nilsson** · Research draft with substantial AI assistance · 30 December 2026

[Manuscript](quadrics.pdf) · [LaTeX](quadrics.tex) · [Finite checks](check_quadrics.py)

The proposed theorem realizes the Hilbert function of any homogeneous ideal containing a regular sequence of degrees $d_i$ with $\sum_i(d_i-1)\le6$ by the lex-plus-powers ideal. This includes six quadrics and the mixed sequences $(2,2,3,3)$ and $(2,2,2,2,3)$. It allows more ambient variables than equations and works over an arbitrary field.

The six-quadric proof varies a regular subsystem inside the quadratic equations. When the remaining products avoid zero, the Chow form of a Segre variety would have to vanish only on a particular incidence divisor. The degrees rule out equality in the critical dimension. A separate argument with the minors of a two-row matrix gives the predicted **one growth step** for two extra equations of any common degree in any Artinian complete intersection. This includes Chen’s Problem 3.6. The estimate was stated by Güntürkün and Hochster. [Abedelfatah](https://arxiv.org/abs/2607.20035) questions a step of their proof. The paper gives an independent proof and credits the earlier work.

The draft uses Clements–Lindström, standard complete-intersection duality, Chow forms and Eagon–Northcott. It gives the reductions in detail following [Caviglia, De Stefani and Sbarra](https://arxiv.org/abs/2106.14759).

**Literature correction, 30 December 2026.** The previous README missed three earlier preprints. [OpenAI, Corollary 1.3](https://github.com/openai/math/tree/main/preprints/Commuting-Division-Coefficient-Forms-and-the-Artinian-Eisenbud-Green-Harris-Conjecture-September-23-2026) treats characteristic zero. [Wu and Peng, Theorem A](https://hexagonmath.org/abs/2612.07700) treats equal degrees over every field, including all quadrics, and certain mixed degrees. [Chi’s preliminary note](https://doi.org/10.5281/zenodo.25142464) claims the general mixed result over every field. We have not independently verified these complete proofs. The present draft gives a short, different argument for the range stated above. We make no claim of a new resolution of the six-quadric case.

Run `python3 check_quadrics.py` for the finite case list, monomial counts and Chow degrees, including a bounded sample of 2,588 pencil counts. The script does not check the geometric proof. Build with `latexmk -pdf quadrics.tex`. This work is unrefereed. No priority claim or exhaustive literature search is intended.
