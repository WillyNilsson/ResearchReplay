# Paired correspondences from two matched branch points

Research draft by Willy Nilsson with substantial AI assistance, 31 December 2026.

This is a proposed proof without external peer review or formal verification.

## Main results

1. On a product of cyclic covers, two matching pairs of opposite branch residues can leave a residual curve of scalar CM type. Theorem 1 gives a splitting by algebraic correspondences from curves for a specified weight-one tensor at every pair of configurations.
2. Theorem 2 applies this to the two independently varying fourfolds in the second Hermitian datum of rStation Hodge 59, Section 9. The arithmetic and the change of CM correction are proved directly. The extension to lists containing both of that paper's data uses its Theorems 1, 2 and 5.
3. Theorem 3 gives ordinary rational Hodge on the specified mixed powers, and generalized Hodge with splittings under a sign condition on the simple CM isogeny classes. Every single fourfold is covered, as are arbitrary collections of non-CM fourfolds. The same condition and conclusions apply separately within each quartic cyclotomic row of Section 6.
4. The unbounded order family in Section 6 has the paired splitting. The draft makes no assertion about every power in that whole family.

## Reading and reproducing

Read `ratio.pdf` or compile the section sources from this directory. The verification script requires Python 3.10+ and SymPy.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error ratio.tex
python verify.py
```

The script verifies the finite lists of characters, the order-fifteen quotient and both determinant characters, discriminant computations, the unbounded family through order 132, and 52,813 parity-compatible degree inputs. The general identities, geometric arguments, period maps and specialization remain mathematical proofs in the text.

The bibliography identifies earlier work on the two fourfold data, individual Eisenstein fourfolds and the antecedent constructions. The companion drafts cited for comparison are not needed as inputs.
