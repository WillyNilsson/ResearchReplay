# Centres and evaluation on Serre orbits

**Willy Nilsson** · Research draft with substantial AI assistance · 30 December 2026

[Read the paper](centre.pdf) · [LaTeX](centre.tex) · [Arithmetic checks](check_centre.py)

[Lin and Zhang, Section 22, Question 5](https://arxiv.org/abs/2612.41236v1) asks whether evaluation reaches the centre of an orbit algebra in high degrees. Their reconstruction takes the centre **after** a nilpotent quotient. The [earlier draft](../serre-algebra/) shows that positive invariant classes have zero image there. This paper studies the centre **before** the quotient.

* For the high syzygy tests on surfaces in Theorem 1 the centre contains a two-sided annihilator of dimension at least $c a^6 m^2$. The full evaluation image has dimension at most $C a^4 m^2$. Here $a$ is the size of the twist in the construction and $m$ is sufficiently large depending on $a$. The argument includes the indicated ordinary Barlow phantoms. In dimension at least three these tests have zero centre in high degrees.
* Theorem 2 gives a different test, from a line bundle on the quintic Beauville surface. For **every** $m\ge2$ its evaluation is zero and its centre has dimension $(10m-3)^2$. Even the source without the invariance condition maps to zero.
* Section 7 gives the same calculation on a two-dimensional family. The graded algebra on the canonical ray, including conjugation, stays constant. The triangulated orthogonal distinguishes the surfaces by Lin and Zhang's theorem. Multiplication in a different degree also distinguishes them by the earlier draft.

The claims refer to the specified classes of exceptional sequences and tests. The proof does not challenge the reconstruction from the centre of the quotient. There is no priority claim or external certification.

Run `python3 check_centre.py` with Python 3.10 or later. This checks the numerical implications of the line cohomology rules and the trace polynomial through 100. It also enumerates pairs of positions under cyclic rotation through 32 slots, including the sign at a half-turn. It does not check the geometric or categorical arguments. Rebuild with `latexmk -pdf centre.tex`.
