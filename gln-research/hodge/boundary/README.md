# Simultaneous local comparison at ramified places

**Willy Nilsson** · Research draft with substantial AI assistance · 29 December 2026

[Manuscript](ramification.pdf) · [LaTeX source](ramification.tex) · [Finite orthogonal examples](check_tuples.py)

How much local arithmetic is the same at different coefficient primes? Even if every individual symmetry can be matched, one change of basis might fail to match all of them. At bad places, passing to a field where an abelian variety has semistable reduction can discard exactly this information.

**Status.** The main comparison is a proposed proof using [OpenAI’s rationality theorem for pairings on abelian varieties, Theorem 1.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Milnes-rationality-conjecture-for-abelian-varieties-October-7-2026/paper.pdf) as Hypothesis 1. We have not independently verified that manuscript in full. This argument does not use the GLn archive. No priority claim, external peer review or formal verification. The literature search is incomplete.

## Contributions and attribution

* [Kisin and Zhou](https://arxiv.org/abs/2505.02165v1) state the group-valued comparison in Conjecture 1.1 and prove the semistable abelian case. [Henriksson, Appendix C](https://hexagonmath.org/2612.10554) gives the mixed trace argument and isolates the second input, Hypothesis 124 on boundary tensors. We retain his trace argument.
* Proposition 7 compares the graded tensors up to one algebraic change of coordinates, enough for that argument. We compare finite torsion on a monomial path inside the completed toroidal chart. The appendix gives another proof of the necessary step using periods on a complex disc. Both use the integral chart and the same finite subgroups.
* Theorem 2 gives the resulting comparison for abelian varieties at every finite place. It keeps the original inertia action, including wild inertia, all Weil elements and the monodromy operator in one orbit. It includes the coefficient characteristic. Rationality means invariance of the orbit under field automorphisms. The integral result excludes finitely many primes for a fixed place.
* Theorem 11 descends the comparison through a potential isogeny. Corollaries 12–14 apply [Ito and Zou](https://arxiv.org/abs/2610.07890v1) to hyper-Kähler varieties. The Mumford–Tate group assertion for total cohomology uses connected arithmetic monodromy and second Betti number at least four. Without connectedness the number-field result keeps the normalizer of the Mumford–Tate group. The general linear assertion applies degree by degree over the original local field.
* Proposition 15 concerns motivated factors of abelian type. Proposition 16 is separate and also assumes the joint rational monodromy statement (G1) of Henriksson.
* Proposition 17 is independent of the rationality input. For finite abelian images the minimum dimension for two special orthogonal actions to agree up to conjugacy on every list of $k$ elements while differing globally is $2(2^{k+1}-1)$. Local examples can already be distinguished on wild inertia. This is a result on parameter orbits, with no assertion of incompatible realizations of one variety.

## Replay

Run the following with a LaTeX installation and Python 3.10 or later, keeping assertions enabled.

~~~sh
latexmk -pdf -interaction=nonstopmode -halt-on-error ramification.tex
python3 check_tuples.py
~~~

The script checks character exponents and counts ordered tuples by the set of planes where a correcting reflection is available. It uses exact integer arithmetic on 11 examples at 2, 3 and 5. The count aggregates lists with the same set of planes. It tests the finite constructions only. The lower bound, local realization and all arithmetic comparisons are written arguments.
