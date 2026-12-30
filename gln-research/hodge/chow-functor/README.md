# The Chow functor of a separably rationally connected threefold

Willy Nilsson · Research draft with substantial AI assistance · 30 December 2026

[Paper](functor.pdf) · [LaTeX source](functor.tex) · [Finite checks](check_functor.py)

## Proposed result

For a smooth projective geometrically separably rationally connected threefold over **any field**, the fppf codimension-two Chow functor of Benoist and Wittenberg is represented by a smooth separated group scheme locally of finite type. Its identity component descends the geometric algebraic representative and its principal polarization, even to an imperfect field. The geometric component group is the group of curves modulo algebraic equivalence. The paper also treats the fppf sheafification of the full relative $K_0$ functor.

This is the separably rationally connected case of [Benoist and Wittenberg, Remark 3.2(iii)](https://arxiv.org/abs/1909.12668v5). Their question includes a wider class of threefolds. The proof uses the [very free curve](../very-free/) and [integral incidence](../incidence/) drafts. In particular it uses the positive-characteristic principality theorem.

## How to check the argument

- Sections 2–3 compare cycles on smooth parameter schemes with their geometric fibers. A finite flat cover can be needed to extract roots.
- Section 4 expresses classes over singular or nonreduced bases using families from smooth schemes. Attaching rational curves removes an obstruction to deforming a Hilbert point.
- Sections 5–6 test the kernel left over on nonreduced schemes. The order of torsion is chosen **after** fixing one scheme on which the relation holds in $K_0$.
- Section 7 descends the group scheme and polarization over possibly imperfect fields.

Run `python3 check_functor.py` with standard Python 3. It tests binary matrix counts, signs from the order of determinants and nilpotence bounds in truncated polynomial rings. These checks cover finite models. They do not verify the geometry or descent. Rebuild with `latexmk -pdf functor.tex`.

Representability of a sheafification does not supply a universal integral cycle. This manuscript has not received external peer review. The literature search is incomplete and no priority is claimed.
