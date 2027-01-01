# Kottwitz realizations and the finite objects in numerical motives

**Willy Nilsson** · January 2027 · Research draft with substantial AI assistance from ChatGPT and Codex.

The results are proposed arguments for review. No priority claim is made.

[Manuscript](kottwitz.pdf) · [LaTeX](kottwitz.tex) · [Exact finite checks](check_descent.py)

## What is proved conditionally

[Scholze’s Conjecture 9.5](https://arxiv.org/abs/1712.03708) asks for one Weil cohomology in representations of the global Kottwitz gerbe. It should recover crystalline cohomology at the characteristic prime and étale cohomology at every other finite prime.

Theorem 2 gives the comparison on smooth projective varieties over an algebraic closure of a finite field, under three inputs.

1. Numerical and homological equivalence agree on rational cycles in every prescribed finite realization (D).
2. Numerical primitive classes satisfy the Hodge standard sign (H). One may take this as a separate hypothesis or use the argument of [The Hodge standard sign](https://github.com/WillyNilsson/ResearchReplay/tree/af31a44df168f5ae01806d38ad8079a290ea07ba/gln-research/hodge/hodge-signs) together with the implication from (D) to algebraic Lefschetz inverses.
3. The numerical motivic group is connected. More generally one needs a rational fiber functor matching the local choices on each finite tensor subcategory (F), including the positive real choice there.

The finite-place comparisons include all cycle classes and products. They do not assume the Tate conjecture. Theorem 3 replaces (D) by algebraic Lefschetz inverses (B) **for a weaker comparison**. At the finite places it uses a tensor section of the numerical quotient. A section need not preserve the actual action of a correspondence.

## Separate results

- Proposition 9 uses invariant polynomials to show that a numerically trivial correspondence is zero in every finite realization if the trivial Frobenius-germ summand of its internal Hom has finite tensor group. In particular the finite-place input to (F) is intrinsic, independently of (D).
- Theorem 10 gives a finite-adelic descent statement for gerbes with connected reductive band and a condition at infinity. Lemma 13 turns levelwise comparisons on a countable tower into simultaneous ones. The proof uses adelic class numbers and complete metrics, with a separate argument at the real place. It allows failure of stabilization for the maps on local points.
- Proposition 14 tests whether the prescribed real realization can also be retained. At each finite stage the obstruction lies in a group killed by two.
- Theorem 16 needs only a weight- and trace-preserving additive realization in real isocrystals. This input follows from the proposed [real-isocrystal construction](https://github.com/WillyNilsson/ResearchReplay/tree/e8960564c9492cf3b74c492580706927f76b3168/gln-research/hodge/real-isocrystals). The result identifies the exact additive obstruction and supplies permutation-equivariant Künneth comparisons separately at every arity. It leaves substitution coherence open.

The draft does not prove (B), (D), connectedness or (F) for general varieties. Its principal arithmetic arguments can be read separately from the sign and real-isocrystal drafts. The bibliography identifies the results used from Kottwitz, Iakovenko, Milne, O’Sullivan and Borel.

## Reproduction

From this directory, with a LaTeX installation including latexmk, and Python 3.10 or later with SymPy (tested with 1.14.0), run

```sh
latexmk -pdf -latexoption=-no-shell-escape -outdir=build kottwitz.tex
python3 check_descent.py
```

The expected output is

```text
lattice quotients 210 (plus the order-three control)
refined divisors 6048
multiplicity tests 8640 including 220 finite-only false positives
adjusted valuation equations 2368
finite orbit vectors 363
```

The order-three control violates the real fixed-space condition. The 220 false positives are formal Brauer invariant lists that would pass a test omitting the real places. The valuation experiment tests the noncompact part of translated squaring maps. These finite checks illustrate specific calculations. They cannot establish arithmetic duality or settle the geometric hypotheses.
