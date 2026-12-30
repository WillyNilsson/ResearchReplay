# Stability on categories of K3 type without spherical objects

**Willy Nilsson** · Research draft with substantial AI assistance · 30 December 2026

[Paper](components.pdf) · [LaTeX source](components.tex) · [Integer and rational checks](check_components.py)

## Proposed classification

Consider the Kuznetsov component of a smooth complex cubic fourfold or a smooth complex Gushel–Mukai fourfold or sixfold. Suppose its numerical lattice has no vector of square $-2$, equivalently the category has no spherical objects. The space of stability conditions with the full numerical support property is then connected and contractible. The original locally finite space has the following additional components.

| Numerical rank | Additional components | Example for a cubic fourfold |
| --- | --- | --- |
| 2 | None | Very general, with lattice $A_2$ |
| 3 | Countably infinitely many | $A_2\oplus\langle -12s^2\rangle$ |
| At least 4 | Continuum many | $A_2\oplus A_2(-6s^2)$ |

Here $s$ is any positive integer. The last two examples have no nonzero rational null vector, ruling out derived equivalence with a twisted K3 surface. In these examples the [surface proof](../stability/) using point objects is unavailable.

Every extra component is a free orbit of the universal covering group of $\mathrm{GL}^+(2,\mathbb R)$, indexed by an oriented semidefinite plane of rank one in the distinguished closure with an irrational radical and a rational positive line. With spherical objects the lower bounds on the number of additional components still hold. Exhaustiveness in that case is left open here.

## How to read the argument

* Theorem 2 gives the abstract hypotheses. They include a distinguished covering and generic nonemptiness in nonnegative square. Section 8 checks them against [Bayer et al.](https://arxiv.org/abs/1902.08184v4) and [Perry–Pertusi–Zhao](https://arxiv.org/abs/1912.06935v2). It also explains why locally finite charges are automatically numerical in these examples.
* Section 2 alternates extreme stable factors. The self-extension dimension strictly decreases at every change. The distance between slicings is detected exactly by objects stable for both. This formula by itself measures phases alone.
* Sections 3–5 use objects of minimum nonnegative square, approximation on quadrics and a local vanishing lemma to determine possible periods. Sections 6–7 build the missing components, including a simultaneous arithmetic construction avoiding the root hyperplanes. Section 9 realizes the two anisotropic series via the cubic period theorem.

## Checks and limitations

Run `latexmk -pdf -interaction=nonstopmode -halt-on-error components.tex` and `python3 check_components.py` (Python 3.10 or later, standard library). The script checks lattice embeddings, 8,690,704 pairs of values of binary forms at 16 scales, and the two-axis example with roots, including the prime 47 and the integral powers of the Pell transformations. These finite checks illustrate Sections 7 and 9. They do not verify the geometric or categorical arguments.

[Fan–Lee–Li](https://arxiv.org/abs/2612.42107v1) give a convexity criterion for contractibility of a distinguished component. [Ouchi](https://arxiv.org/abs/2612.44494v2) treats supported components on twisted K3 surfaces. This draft uses neither of those results and makes no claim to priority or external certification.
