# Exact restriction kernels for finite groups

Willy Nilsson · Research drafts with substantial AI assistance · 1 January 2027 UTC

A family of locally soluble torsors is given in advance. Can one choose an extension that gives all of them points, while preserving all the old classes outside the subgroups forced by these choices?

## A given Galois diagram

**[Exact restriction kernels throughout finite Galois extensions](exact.pdf)** · [TeX](exact.tex)

Theorem 1 concerns an arbitrary finite Galois extension and a finite list of abelian varieties. It prescribes subgroups at every original intermediate field. The compatibility conditions are conjugation, restriction and corestriction. Under the residual hypotheses (A), the proposed proof gives one disjoint change of base with exact kernels on the full groups and their projections on the quotients by the maximal divisible subgroups.

Formula (D) concerns the valuation of the degree at each prescribed prime. All the individual minima for splitting the torsors can be attained together. Only two further prime factors are needed. There is no upper bound here for the total degree.

Sections 4–6 compute which labels can escape detection. Section 7 gives the local smoothing argument. Section 8 explains how the auxiliary primes are controlled without a finiteness hypothesis.

## One original group

**[Unramified extensions with prescribed restriction diagrams](unramified.pdf)** · [TeX](unramified.tex)

Here the bottom field can vary. Theorem A treats actual and reduced primary groups for p-solvable groups with full residual image. For solvable groups one can treat the full Tate–Shafarevich group under the stated hypotheses at the primes dividing the group order. Theorem B treats reduced groups for every finite group and gives the actual result if the original monitored primary groups are finite. The proof uses the first manuscript.

The independence argument in Sections 3–5 and the possible loss inside the divisible subgroup for non-p-solvable groups deserve particular scrutiny. Section 8 explains a limitation of a direct norm test.

## Prescribing when classes die

**[Prescribing restriction kernels on trees of cyclic extensions](filtrations.pdf)** · [TeX](filtrations.tex)

Theorems 1 and 3 allow different prescriptions on different branches, with the original Galois diagram at every vertex. They give a minimum for the valuation of the bottom degree at each prescribed prime. The comparison problem (M) asks only for points on the torsors and permits more general steps. Section 1.3 computes the minimum when all losses are delayed as long as transfer permits.

Theorem 2 gives an everywhere unramified normal closure for the tree at the cost of at most one more factor of the prime in the bottom degree. The minimum here imposes additional local splitting. The key local argument in Section 3 controls earlier ramification even over nonsplit completions. The kernel formulas cover the vertex fields and the stated coordinate composita. Additional losses in the normal closure are left open.

## Reading and reproduction

These are proposed proofs under review. See the [earlier manuscripts](../README.md) and [literature and scope](../LITERATURE.md) for background. The claims carry no certification of priority. Each source is a self-contained LaTeX file. With a standard TeX Live installation run the following commands in this directory.

```sh
pdflatex -halt-on-error exact.tex
pdflatex -halt-on-error exact.tex
pdflatex -halt-on-error unramified.tex
pdflatex -halt-on-error unramified.tex
pdflatex -halt-on-error filtrations.tex
pdflatex -halt-on-error filtrations.tex
```
