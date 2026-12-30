# The standard conjectures over the algebraic closure of a finite field and its extensions

**Willy Nilsson** · Research draft developed with substantial AI assistance · 30 December 2026

[Paper](descent.pdf) · [LaTeX](descent.tex) · [Exact finite checks](check_descent.py)

The arithmetic result concerns the **surjectivity** part of the Tate conjecture. Fix a positive characteristic and a codimension. Theorem 17 proposes that surjectivity for all smooth projective varieties over the prime field implies it over every finitely generated field of that characteristic, in geometric étale cohomology. The proof does not assume arithmetic semisimplicity. Theorem 20 gives a relative crystalline version starting over all finite fields. It uses Frobenius-compatible horizontal sections on smooth models.

The key is a section of restriction on cohomology. A class fixed by Galois lifts to another class fixed by Galois on a smooth projective alteration. One can then apply the finite-field conjecture there. The lift uses the ordinary Lefschetz inverses as linear maps. Its construction allows a singular geometric generic fiber of the alteration.

## Geometric results

* Theorem 1 reduces universal Lefschetz $B$ and numerical versus homological equivalence $D$ over algebraically closed fields of characteristic $p$ to the corresponding assertions over $\overline{\mathbb F}_p$. For $D$ the reduction preserves the **dimension of the cycle**. A version for dimensions of algebraic spans in two complementary degrees preserves the lower codimension.
* Sections 3–4 use two successive perverse filtrations to recover a Lefschetz inverse on the original variety. Propositions and corollaries there give tests using one alteration of a model of its square.
* Section 5 gives a variational theorem conditional on $B$ on an alteration, a bound for the number of missing classes using two ranks, and one rational correspondence giving the invariant projection at every prime.
* Sections 6–8 give tests on restricted classes of varieties. The test in dimension $2r+1$ allows extensions of the geometric finite field. The test on the square of a rational blowup uses the [Hodge sign argument](../hodge-signs/).
* Section 10 assumes the divisorial Tate conjecture over finite fields as stated in the cited [OpenAI preprint](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf). With this assumption the argument gives $D$ on uniruled fourfolds and rationally chain connected fivefolds over arbitrary algebraically closed fields of positive characteristic. It gives the numerical Hodge sign through dimension seven for the stated support condition on zero-cycles. This last result includes smooth Fano sixfolds and sevenfolds. The middle cases of $D$ in those two dimensions are left open.

## Context and scope

The arguments use the decomposition theorem, relative hard Lefschetz and the Laurent calculation from [Algebraic splittings of perverse filtrations](../perverse/). For the arithmetic comparison see [Ambrosi, Theorem 1.2.1](https://arxiv.org/abs/1810.06480v3) and [Broe, Proposition 4.8 and Remarks 4.9–4.10](https://arxiv.org/abs/2505.00696v2). The last application addresses the field restriction in [Pham, §1, limitation (3)](https://hexagonmath.org/2612.05009).

These are proposed reductions and conditional applications. The unrestricted standard and Tate conjectures remain open here. The proofs have undergone internal AI-assisted review. External verification and a full literature review remain outstanding. No claim of priority.

## Reproduction

Run `latexmk -pdf descent.tex` and `python3 check_descent.py` from this directory. The script uses SymPy 1.14.0. Assertions must be enabled.

The replay checks 2,640 Pascal systems, 320 examples at the excluded boundary, 45,760 string equations and 210 partial inverse systems. It also constructs the Lefschetz lowering on 12 examples using the cohomology rings of blowups of projective bundles, and checks three exceptional-fiber limits. The calculations test the normalizations and the order of the limits. They do not prove the general formulas or verify the geometric inputs.
