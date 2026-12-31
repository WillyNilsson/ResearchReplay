# Two twists on diagonal intersections and sixth-root Jacobians

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Read the paper](twice.pdf) · [LaTeX entry point](twice.tex) · [Finite checks](check_twice.py)

Proposed proofs, awaiting outside review. No priority claim or formal verification. The companion [single-lowering paper](../cyclic-powers/) is part of the argument.

## Main claims

* **Theorem 1** gives an algebraic splitting for a specified character on every smooth diagonal intersection of sixth powers in the stated dimensions. Ratios of hyperplanes reduce the two required Tate twists to a sextic surface over six lines.
* **Theorem 2** gives the generalized Hodge conjecture with Chow motive splittings on all powers of the Hodge-generic Jacobians of the sixth-root covers in the paper. For $q=2$ a 140-dimensional corrected Hodge structure of level two comes from surfaces even though every nonzero simple constituent requires degree six for realization on any abelian variety. It occurs on a power of an abelian ninefold, attaining the bound of the [abelian realization draft](../abelian-level/).
* **Theorem 5** gives a mixed all-powers result for very general intersections of two diagonal equations, including cubics through dimension eight and quartics and sextics through dimension four.
* **Theorems 6–9** allow unbounded covering orders. Take an order divisible by six, six branch fractions $1/6$, and arbitrarily many complementary pairs $u,1-u$, with all denominators dividing the order and the list defining a connected cover. Theorem 9 gives generalized Hodge and Chow splittings on mixed powers of the Hodge-generic Jacobians using only the two elliptic CM types as extra factors. Its proof removes the extra preprint input needed by the broader Theorem 7 with arbitrary CM companions.

The paper credits the evaluation construction of OpenAI, related work of the rStation authors on the middle cube and the cited classical inputs. A specified geometric splitting can persist under specialization while the all-powers conclusion requires a group hypothesis. Arbitrary signature gaps and the full Hodge conjecture are open here.

Run `latexmk -pdf -halt-on-error twice.tex` and `python3 check_twice.py` from this directory. The script tests 100 corrected Hodge profiles, 560 plane restrictions over a finite field, 10,859 characters of sample towers and 128 cone pairing matrices. These calculations cannot verify the geometric arguments.
