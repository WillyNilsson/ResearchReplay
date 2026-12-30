# Stability conditions without the support property on abelian and K3 surfaces

**Willy Nilsson** · Research draft with substantial AI assistance · 30 December 2026

[Read the 19-page paper](stability.pdf) · [LaTeX source](stability.tex) · [Arithmetic checks](check_stability.py)

## Which space is disconnected?

We use Bridgeland’s original **locally finite** stability conditions over the complex numbers. In this convention Huybrechts, Macrì and Stellari [after Theorem 1](https://arxiv.org/abs/math/0608430v2) expected connectedness. The draft proposes a negative answer. Their theorem on the unique component of maximal dimension stands. The additional components have complex dimension two. Every one of them is excluded by the support property widely required today.

* For every projective abelian surface, including every Brauer twist, and for projective twisted K3 surfaces without spherical objects, we give a proposed complete list. In addition to the supported component there is one component for each oriented boundary plane of rank one with irrational radical and a rational positive line. This gives countably infinitely many for Picard number one and continuum many otherwise.
* On an untwisted abelian surface with integral polarization and irrational twist parameter $b$, the height-zero slicing is locally finite precisely for quadratic irrationals. In the other cases we construct infinite strict chains in arbitrarily short intervals about phase $1/2$. This uses [Lahoz, Theorem B](https://arxiv.org/abs/2612.06615v1) for the existence of the slicing.
* On every twisted or ordinary projective K3 surface we construct infinitely many extra period planes. With spherical objects, even one such plane gives infinitely many distinct components by taking powers of a spherical twist. We leave exhaustiveness with spherical objects open here.
* Numericality of the central charge is automatic for locally finite conditions on smooth projective complex surfaces with any Brauer twist. In every component we construct outside the supported space, stable objects of a single phase have arbitrarily small positive mass. This rules out support on **any** finite-rank lattice and violates the mass–Hom bound, even with both the source and the target phase fixed.

## Inputs and limits

The paper specifies its dependencies in Sections 1–2 and 9. These include the distinguished period covering, nonemptiness at generic periods and stability of semi-rigid objects in the absence of spherical objects. The final supported mass–Hom implication uses the recent preprints of [Zhirui Li](https://arxiv.org/abs/2611.16953v1) and [Genki Ouchi](https://arxiv.org/abs/2612.44494v2). The classification without spherical objects and the construction of the extra components are independent of these two preprints.

[Li’s example on a ruled surface](https://arxiv.org/abs/2612.34546v1) already gives a two-dimensional non-full component and failure of the mass–Hom bound. It retains support for a rank-two quotient. Our additional components lie outside the supported convention of Ouchi’s transitivity result. No claim is made here about Bridgeland’s conjecture concerning the distinguished K3 component.

## Reproduction

Run `latexmk -pdf -interaction=nonstopmode -halt-on-error stability.tex` and `python3 check_stability.py` (Python 3.10 or later, standard library). The script checks 64 sample axes, all their modular exclusions, the corresponding Pell isometries, and 64,000 positive-rank instances by direct integer arithmetic. These tests cover examples in Section 8. They do not verify the general arguments or the categorical inputs.

This is a research manuscript open to correction. No priority claim or independent external certification is asserted.
