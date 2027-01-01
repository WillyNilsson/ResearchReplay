# Four sheets and a sharp dimension bound for Hodge realizations

**Willy Nilsson** · Research draft with substantial AI assistance from ChatGPT and Codex · January 2027

[Manuscript](Dimensions.pdf) · [LaTeX](Dimensions.tex) · [Checks](check_dimensions.py) · [Recorded output](check_dimensions.txt)

## The question

How much of a product can a map to a variety really use? For each $q\ge2$ the proposed construction gives a smooth projective $q$-fold $T$ for which **every dominant rational map from a product factors through one projection**. Even very large factors are allowed. The same $T$ has a degree-four rational map to projective space, and the proof proposes that its covering gonality is exactly four.

The first instance is a surface with nine independent holomorphic two-forms. Eight come from a single 40-dimensional rational Hodge structure made from a curve and a fixed elliptic curve. The ninth is needed to show the canonical map is birational.

## Results and limits

- **Theorems 1.1 and 1.2.** A corrected middle exterior power occurs by split algebraic correspondences in degree $q$ of one explicit $T$. For the alternating sign sector of $s$ copies, the minimum degree on products of varieties of dimensions at most $q$, with at most $b$ factors of dimension $q$, is $sq+2\lceil\max(0,s-b)/2\rceil$. At $b=0$ the excess over the level grows unboundedly. The statement concerns the specified sector.
- **Proposition 2.3 and Corollary 2.4.** A highest-weight estimate eliminates every mixed Künneth term at the critical degree. Contraction of a decomposable top form then forces factorization of a dominant rational map.
- **Proposition 4.2.** Obtaining a constant elliptic quotient of the particular generic curve in equation (8) requires a base extension of degree divisible by eight. The paper describes all six minimal subfields. This degree measures a different map from the degree-four map to projective space.
- **Sections 4–6.** An elliptic differential and its Gale dual give two systems of top forms. The remaining invariant form comes from an intermediate double cover. The canonical image has no collinear triples on a dense open, and the trace identity excludes dominant correspondences of degrees at most three over a variety of geometric genus zero.

This is a proposed proof for very general markings over the complex numbers. It does not identify the entire anti-invariant middle cohomology. No priority claim, external peer review or formal verification.

## Where the construction starts

1. [OpenAI, *Abelian covers, Gale correspondences, and the Hodge conjecture for powers*](https://raw.githubusercontent.com/openai/math/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Abelian-covers-Gale-correspondences-and-the-Hodge-conjecture-for-powers-October-6-2026/paper.pdf), Lemma 5.5 and Theorem 6.1, for evaluation quotients and Gale association.
2. [Abelian-level definitions](https://github.com/WillyNilsson/ResearchReplay/blob/75d0d936d6d9ecf646c8dc6e027d3bb940a360af/gln-research/hodge/abelian-level/goals.tex#L1-L37) and [the cyclic power degree-lowering theorem](https://github.com/WillyNilsson/ResearchReplay/blob/75d0d936d6d9ecf646c8dc6e027d3bb940a360af/gln-research/hodge/cyclic-powers/results.tex#L11-L57). The latter already gives a split realization on **a sum** of $q$-folds and an obstruction to degree-$q$ abelian realization. See also its [character projection argument](https://github.com/WillyNilsson/ResearchReplay/blob/75d0d936d6d9ecf646c8dc6e027d3bb940a360af/gln-research/hodge/cyclic-powers/groups.tex#L16-L88).
3. [Pairing hyperplanes in the two-twist construction](https://github.com/WillyNilsson/ResearchReplay/blob/75d0d936d6d9ecf646c8dc6e027d3bb940a360af/gln-research/hodge/two-twists/twists.tex#L53-L109). The quartic field here has a residual pencil.
4. [Bastianelli, De Poi, Ein, Lazarsfeld and Ullery](https://arxiv.org/abs/1511.01359) for the trace method and measures of irrationality.

## Local checks

Run `pdflatex -halt-on-error Dimensions.tex` twice, then `python3 -B check_dimensions.py`. The latter uses only standard Python modules and includes 48 rational pencil examples, 400 elliptic substitutions, matrix group enumeration and 93,869 comparisons of degree budgets. These are checks on formulas. The general claims depend on the written arguments, in particular the smoothness and integrability proof in Lemma 5.1.
