# When a wave class has no balanced representative

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Read the paper](curves.pdf) · [LaTeX source](curves.tex)

An oriented edge in a tropical curve has a direction and a signed weight. All the weighted directions at a vertex must balance. Recording a curve in homology loses some of this geometry. The wave measures a necessary condition on the resulting class using actual edge displacements. Is it sufficient?

## Proposed answer

For **compact integral affine manifolds without singularities**, the answer is yes in dimensions at most three. It is no in dimension four. In the first counterexample the underlying smooth manifold is a four-torus. One has to specify its affine structure. It has shears in its linear holonomy. The affirmative results for translation tori still apply in their original setting.

Theorem 1 is the shortest way to check the negative answer. For any $m\ge2$ there is an explicit integral curve class on a complete affine $2m$-torus. Its first obstruction occurs at differential $d_m$ in the affine filtration. It passes the wave test and no nonzero multiple has a signed rational representative, even allowing arbitrary offsets.

| Paper | Further results |
| --- | --- |
| Theorems 2–4 | A geometric proof of the affine lifting and saturation criterion, the low-dimensional theorem, and a direct construction of curves using a finite list of directions on the universal cover. |
| Theorem 5 | The complete sequence of obstructions for curves on these affine tori. The signed integral image has rank $m^2+m$. Effective curves are vertical. |
| Theorems 6, 8 and 9 | For a family of six-dimensional nilmanifolds an elementary trace obstruction leads to a classification of all curve classes by a plane scheme, including multiplicities. The calculation of the integral pairing with divisors shows an eight-dimensional rational kernel on the curve side even for rational periods. |
| Theorem 11 | When the six symmetric offsets together with 1 are rationally independent, the middle rational wave kernel has dimension 53. The image of signed integral cycles has rank 16. |
| Theorem 12 | For products of $r$ such manifolds with independently scaled periods, the $r$th root of the ratio of cycle rank to rational wave kernel dimension in the middle tends to a number between 0.60046 and 0.60047. The ratio tends to zero. |

## Scope and prior work

- [Mikhalkin and Zharkov](https://arxiv.org/abs/1302.0252) define the eigenwave and its vanishing on straight classes. [Ruggiero and Shaw](https://arxiv.org/abs/1509.03787v1), Proposition 5.5 and Remark 5.6, already disprove the unrestricted wave **isomorphism** with a tropical Hopf manifold. Its intermediate diagonal groups vanish. The **representation of a class in the kernel** is a distinct question.
- [Jell, Rau and Shaw](https://arxiv.org/abs/1711.07900v4) prove the divisor theorem. [Liu with Danus](https://jihaoliu.org/abs/2609.0006/) and [Adkins with OpenAI Codex](https://github.com/dannyadkins/vibemath/blob/1807be665fab3b99f04fb11414fa15e20866e5d5/collection/iv/integral-tropical/integral.tex) have earlier manuscripts on translation tori. We use ideas from Adkins on the affine filtration, saturation and varying the periods. This paper includes proofs of the lifting statements it needs.
- [Amini and Piquerez](https://arxiv.org/abs/2012.13142v1) state the higher-codimension tropical Hodge question for **projective** spaces in their sense. The present counterexamples lie outside that setting and the scope of our [companion draft](../tropical-hodge/). They give no counterexample to the classical Hodge conjecture.

This manuscript has had internal AI-assisted review and finite checks. The literature search is incomplete. **No priority claim, external peer review or formal verification.**

## Reproduction

Run `latexmk -pdf curves.tex`. The scripts use Python 3.10 or later, standard library only. Run them with assertions enabled.

- `python3 late.py` checks all coefficients of the dual obstruction rows and the explicit surviving chains for $2\le m\le14$.
- `python3 late-check.py` computes the page dimensions directly using exterior matrices for $2\le m\le5$.
- `python3 check_curves.py` compares generator matrices with the trace, Jacobian and ideal calculations on 17 examples. It also checks the affine divisor cocycles and relation matrix on 300 integer samples.
- `python3 rank-ce.py` computes the rational ranks in the diagonal Lie algebra complexes, including every row of the rank table.
- `python3 products.py` computes the bidegree matrices in the product theorem and verifies its rational rate intervals. When the wave kernel is zero, the zero image follows from the inclusion in that kernel.

The checks establish finite matrix and arithmetic calculations. They do not verify the general geometric arguments.
