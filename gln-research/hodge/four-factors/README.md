# Four factors and split determinants in the Hodge conjecture for abelian varieties

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Read the paper](four.pdf) · [LaTeX entry point](four.tex) · [Finite checks](check_four.py)

**Status.** Proposed proofs in rational Hodge theory, awaiting external review. No priority claim or formal verification. The two remaining cycle constructions in Corollary 2 are open inputs to the geometric application. The paper does not solve the Hodge conjecture.

## Main claims

* **Theorem 1 and Corollary 2.** For all complex abelian varieties the rational Hodge conjecture reduces to codimension two plus a specified family of split Weil classes. Each required long determinant is on a product with a CM companion carrying the opposite Hermitian form. The tensor argument itself assumes neither conjectural input.
* **Theorem 18 and Corollaries 20–21.** For a regular Kuga–Satake abelian variety, one degree-four Hodge class on that variety and divisors on its powers suffice to generate all Hodge tensors. The argument works for the regular even Clifford construction too. It supplies neither algebraicity of the test class nor a correspondence back to a K3 surface.
* **Theorems 22 and 24.** An input of length $s$ uses $s$ factors of degree-one cohomology. Allow tensor products, contractions, permutations and rational linear combinations, with arbitrary auxiliary abelian varieties. For a $g$-fold with $g\ge4$ the sharp worst minimum length across all powers is $\max(4,2g-6)$. On $m$ copies in codimension $j$, for $2\le j\le mg-2$, it is

$$
2\min\left(j,mg-j,\left\lfloor\frac{m(g-2)+2}{m+1}\right\rfloor\right).
$$

For instance, on powers of an eightfold there are Hodge tensors which cannot be generated even with all eight-slot Hodge tensors on all complex abelian varieties. Ten slots suffice. These bounds concern the specified operations. They put no limit on what might be achieved by another construction of cycles.

* **Theorems 25 and 27.** The minimum length for an individual variety can be read from its Hodge group and representation. Divisors and all split determinants generate exactly the Hodge tensors fixed by the derived group of the connected Lefschetz group. They miss a projector already in the seven-dimensional quadratic space example of Remark 28.
* **Theorems 29 and 30.** Which ranks and CM fields must be allowed? For the restricted inputs an exact test requires fields containing every prescribed Galois CM field at each rank separately. For unrestricted split determinants with a fixed bound on the other tensors the exact test uses an integral lattice. A finite-index example explains the need for the integral condition.

## Checking the arguments

The most useful targets for review are the rational polarization in Proposition 7, the simultaneous comparison of all conjugates in Section 5, the finite components of the stabilizer in Section 6, the lift of the lower-bound obstruction to every auxiliary product in Section 8, and the two directions of the lattice test in Section 12. Section 1 discusses related results. The four-factor argument for CM types used in Section 2 comes from the OpenAI manuscript of 6 October 2026 cited there.

Run `latexmk -pdf four.tex` in this directory to rebuild the PDF and `python3 check_four.py` for the finite arithmetic checks. The latter uses only the standard library. The recorded run checked 2,961 fundamental widths across 71 root systems, 1,708 dimension and power pairs, 1,323,996 prescribed codimensions and 20,600 sign tests. These computations do not verify the structural or geometric arguments.
