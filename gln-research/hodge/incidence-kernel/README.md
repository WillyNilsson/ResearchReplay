# Nonprincipal incidence polarizations on unirational threefolds

Willy Nilsson · Research draft with substantial AI assistance · 30 December 2026

[Read the paper](kernel.pdf) · [LaTeX source](kernel.tex) · [Exact checks](check_kernel.py)

## Result proposed for review

For every prime $p$, the paper gives smooth projective threefolds over $\overline{\mathbb F}_p$ parametrized by projective space by a purely inseparable rational map of degree $p$. Their codimension-two algebraic representative is an ordinary curve Jacobian $J$ of arbitrarily large dimension $g$. They have a universal codimension-two cycle.

* The polarization fixed by cup product is $p$ times the usual principal Jacobian polarization. Its group scheme kernel is $J[p]$ of degree $p^{2g}$, with $p^g$ geometric points. The underlying Jacobian still has its ordinary theta polarization.
* The cycles invisible to every correspondence to divisors form a group isomorphic to $(\mathbb Z/p)^g$. This group is a stable birational invariant of smooth projective threefolds. The least universal annihilator of degree-zero zero-cycles in the examples is $p$. This is also the least degree of a parametrization by a ruled threefold, even after stabilization by projective space.
* For any smooth projective threefold with a universal cycle and such an annihilator $N$, the incidence kernel lies in the full $N$-torsion. The examples attain this bound.

## Comparison and review priorities

The proposed counterexamples address [Benoist and Wittenberg, Property 2.4 and p. 702](https://doi.org/10.14231/AG-2020-025) and [Achter, Casalaina-Martin and Vial, Question 13.4(2),(4), Theorem 12.12(2) and Theorem 1(1),(2)](https://arxiv.org/abs/2007.07470v2). The comparison with the latter work concerns the pure-inseparability assertion **in the linked arXiv version**. A pairing of finite group schemes at $p$ need not be perfect on geometric points. The paper makes no claim against the conclusions for stably rational threefolds. It leaves separable rational connectedness open.

The key independent checks to make are the integral logarithmic product detector in §3, the sheets above partially ramified strata in §5, the multiplicity of the reduced family in §6 and the use of universality to control the connected kernel in §2. The argument does not depend on other research drafts in this repository. There is no priority claim, external referee report or formal proof.

## Reproduction

Run these commands from this directory with Python 3.9 or later and a current TeX Live installation.

~~~sh
python3 check_kernel.py
latexmk -pdf -interaction=nonstopmode -halt-on-error kernel.tex
~~~

The script checks 48 pairs of a prime and a cyclic order, 1,944 Cartier blocks at the polynomial specializations, 486 character lines, 656 local pair indices, 4,608 substitutions in the conic calculation and the coefficients of both small examples. It tests discrete algebra in the proof. It cannot certify the geometric or universal claims.
