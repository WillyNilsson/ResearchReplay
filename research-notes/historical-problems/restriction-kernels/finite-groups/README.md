# Exact restriction kernels for finite groups

Willy Nilsson · Research drafts with substantial AI assistance · 1 January 2027 UTC

A family of locally soluble torsors is given in advance. Can one choose an extension that gives all of them points, while preserving all the old classes outside the subgroups forced by these choices?

## Cyclic towers over the original ground field

**[Old and new Tate–Shafarevich groups in cyclic towers and a distribution of Selmer blocks](shift.pdf)** · [TeX](shift.tex)

Theorem 1 starts with the existing points, divisible group and reduced primary part of a fixed elliptic curve over a number field. Under the special linear image hypothesis, an old reduced cyclic factor of length b becomes one of length b + j in the layer of degree pʲ. The two summands in (I) distinguish this growth from the prescribed new fixed subgroup. Section 2 proves a binary obstruction for the full tower pattern. Theorem 2 treats several targets in one extension. Theorem 4 adds arbitrary shorter pairs using the delayed ramification of [the whole-group paper](../whole.pdf).

Theorems 3, 5 and 6 give limiting frequencies for odd p in an explicitly specified family with one varying prime, ordered by conductor norm. The second Selmer block count is a shifted doubled binomial variable. A uniform symmetric matrix controls the next count above degree three. Formula (9) describes exactly which directions in the image of σ − 1 lift from three to nine over the cubic field. Formula (F) gives the frequency of the resulting full group and residual action throughout the tower. The counting family is much smaller than the set of all cyclic fields. These results build on the [odd-prime](../odd.pdf) and [fixed-group](../universal.pdf) drafts.

## A given Galois diagram

**[Exact restriction kernels throughout finite Galois extensions](exact.pdf)** · [TeX](exact.tex)

Theorem 1 concerns an arbitrary finite Galois extension and a finite list of abelian varieties. It prescribes subgroups at every original intermediate field. The compatibility conditions are conjugation, restriction and corestriction. Under the residual hypotheses (A), the proposed proof gives one disjoint change of base with exact kernels on the full groups and their projections on the quotients by the maximal divisible subgroups.

Formula (D) concerns the valuation of the degree at each prescribed prime. All the individual minima for splitting the torsors can be attained together. Only two further prime factors are needed. There is no upper bound here for the total degree.

Sections 4–6 compute which labels can escape detection. Section 7 gives the local smoothing argument. Section 8 explains how the auxiliary primes are controlled without a finiteness hypothesis.

## Exact Selmer norms at every intermediate field

**[Selmer corestrictions at every level and every subgroup of a finite group](levels.pdf)** · [TeX](levels.tex)

Start here for the strongest preservation and higher-level results. Theorem 1 works for a finite list of elliptic curves with no rational points of order p at the primes dividing the group order. The varying bottom degree may be any sufficiently large prime. It uses both the transfer and separating-node papers below.

For one elliptic curve with special linear image modulo p² at those primes, Theorem 2 gives the exact image of Selmer corestriction at every higher level simultaneously over **every** intermediate field. The bottom degree uses two auxiliary primes. Formulas (P), (Q) and (S) describe the old reduced group inside the new one and the norm images. Section 8 applies the argument to restriction diagrams and to the fixed-group construction in [the odd-prime paper](../odd.pdf). These are separate applications.

## Arbitrary finite groups over a varying base

**[Selmer norms and unramified restriction diagrams for arbitrary finite groups](transfer.pdf)** · [TeX](transfer.tex)

Section 7 removes the solvability restriction from the earlier diagram theorem under full residual image for an elliptic curve at the monitored primes dividing the group order. The proof covers the actual groups and the quotients by their maximal divisible subgroups without any finiteness assumption. It uses the first manuscript for the final prescribed kernels.

Sections 2–5 transfer finite Selmer norm obstructions from Sylow models. Section 6 gives consequences for all intermediate fields of the initial extension, including integral retractions of Mordell–Weil groups and growth of the reduced Tate–Shafarevich group. Section 6.6 gives a separate transfer principle for exact Selmer norm images without residual assumptions.

## Prescribed bottom degree and exact divisibility

**[Unramified extensions of prescribed degrees and exact divisibility in Tate–Shafarevich groups](coprime.pdf)** · [TeX](coprime.tex)

Under local detection (L), Theorem 1 preserves all original groups over an everywhere unramified extension of arbitrary finite group. The varying bottom can have any sufficiently large admissible degree, including a single large prime. The paper computes the normal closure group and forces vanishing of the Selmer norm at the degree of every intermediate field.

Section 5 treats an elliptic curve with special linear image at the specified finite levels. It gives the position of the old reduced group inside a direct summand, exact corestriction images at all higher levels in formula (S), and a pairing result for long factors. Section 6 combines this construction with the first paper to remove the group-order term from the upper bound on the bottom valuations. It applies in particular to the curve in [the fixed-group manuscript](../universal.pdf).

## Earlier varying-base argument

**[Unramified extensions with prescribed restriction diagrams](unramified.pdf)** · [TeX](unramified.tex)

Here the bottom field can vary. Theorem A treats actual and reduced primary groups for p-solvable groups with full residual image. For solvable groups one can treat the full Tate–Shafarevich group under the stated hypotheses at the primes dividing the group order. Theorem B treats reduced groups for every finite group and gives the actual result if the original monitored primary groups are finite. The proof uses the first manuscript.

Sections 3–5 give an independent argument using simultaneous Selmer conditions. Section 8 explains why a direct local norm test can miss losses when a Sylow subgroup is noncyclic.

## Prescribing when classes die

**[Prescribing restriction kernels on trees of cyclic extensions](filtrations.pdf)** · [TeX](filtrations.tex)

Theorems 1 and 3 allow different prescriptions on different branches, with the original Galois diagram at every vertex. They give a minimum for the valuation of the bottom degree at each prescribed prime. The comparison problem (M) asks only for points on the torsors and permits more general steps. Section 1.3 computes the minimum when all losses are delayed as long as transfer permits.

Theorem 2 gives an everywhere unramified normal closure for the tree at the cost of at most one more factor of the prime in the bottom degree. The minimum here imposes additional local splitting. The key local argument in Section 3 controls earlier ramification even over nonsplit completions. The kernel formulas cover the vertex fields and the stated coordinate composita. Additional losses in the normal closure are left open.

## Reading and reproduction

These are proposed proofs under review. See the [earlier manuscripts](../README.md) and [literature and scope](../LITERATURE.md) for background. The claims carry no certification of priority. Each source is a self-contained LaTeX file. With a standard TeX Live installation run the following commands in this directory.

```sh
pdflatex -halt-on-error shift.tex
pdflatex -halt-on-error shift.tex
pdflatex -halt-on-error exact.tex
pdflatex -halt-on-error exact.tex
pdflatex -halt-on-error unramified.tex
pdflatex -halt-on-error unramified.tex
pdflatex -halt-on-error filtrations.tex
pdflatex -halt-on-error filtrations.tex
pdflatex -halt-on-error transfer.tex
pdflatex -halt-on-error transfer.tex
pdflatex -halt-on-error coprime.tex
pdflatex -halt-on-error coprime.tex
pdflatex -halt-on-error levels.tex
pdflatex -halt-on-error levels.tex
```
