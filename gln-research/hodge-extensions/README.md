# Hodge signs and split hypersurfaces

**Willy Nilsson · Research drafts with substantial AI assistance · 30 December 2026**

These arguments are open for review. No manuscript here claims a resolution of the full Hodge standard conjecture or the Millennium Prize Hodge conjecture. The computational checks test finite steps. The drafts have had targeted AI review. They have no independent human certification or formal verification.

## [A square-root gap for numerical and homological equivalence](growth.pdf)

[Source](growth.tex) · [Checks](growth_check.py) · [Output](growth_checks.txt)

If a cycle on any power is invisible to all intersections but visible in cohomology, the draft predicts a large price. On the middle degrees of all sufficiently high even powers, the fraction of the algebraic span detected by intersections would be at most a constant divided by the square root of the exponent. The finite-field proof on pages 2–5 gives an explicit constant. Pages 6–8 give a separate proposed extension without algebraic parity projectors. These pages use the representation theory of algebraic supergroups and deserve separate scrutiny. The paper does not establish that the fraction stays large in general.

## [How much positivity is needed?](bridge.pdf)

[Source](bridge.tex) · [Checks](check.py) · [Output](checks.txt) · [Underlying sign argument](../hodge/hodge-signs/)

* With algebraic degree projectors, the Lefschetz standard conjecture reduces to a trace identity on the numerical centralizer of the polarization. A failure would give a strictly negative middle intersection on the square.
* Over finite fields the trace test can be expressed by one divisibility per indecomposable numerical block. Finding and controlling the blocks remains a major difficulty.
* A conditional improvement of the dimension hypothesis for numerical signs uses the high-primitive result from the [specific draft at af31a44](https://github.com/WillyNilsson/ResearchReplay/tree/af31a44df168f5ae01806d38ad8079a290ea07ba/gln-research/hodge/hodge-signs).
* A fixed-dimension reduction uses a generic section through a detecting cycle. The abstract ring on page 7 explains a limitation of arguments using only one graded algebra.
* The new calculation for an individual class quantifies the failure of a primitive lift. There is also a reduction to a comparison of node counts for two linear systems. The comparison remains open. See [string calculation](local_check.py) and [output](local_checks.txt).

## [Determinants and the growth of numerical correspondences](determinant.pdf)

[Source](determinant.tex) · [Checks](determinant_check.py) · [Output](determinant_checks.txt)

Over finite fields a single determinant line detects the obstruction to an algebraic Lefschetz inverse. If the inverse fails, the numerical dimension on large powers loses at least a factor of order √m against a count of Frobenius eigenvalue relations. A restricted system of classes attains this exponent. It is an illustration of the method's limits, with no geometric counterexample.

## [A tangent-rank test for Hodge classes on sums of binary forms](binary.pdf)

[Source](binary.tex) · [Checks](binary_check.py) · [Output](binary_checks.txt)

For an individual rational Hodge class, the proposed test controls the ranks of the infinitesimal Hodge conditions when one binary form varies at a time. Applications include two fixed arbitrary binary forms, sparse systems, and a common one-parameter family. In nonexceptional degree there is a dimension formula in terms of a fixed surface.

[Lin and Zhang](https://arxiv.org/abs/2609.03784) already cover independently very general binary forms in degrees at least seven. No firstness claim is made. The low-degree cases and comparison with recent preprints require care. The degree-eleven calculation independently counts the fixed surface characters. Sections 8–11 extend the pencil argument to transcendental parameters and all but finitely many of any bounded algebraic degree. There is also a pointwise test by reduction modulo 23. For the degree-eleven pencil with fixed Fermat surface, the argument predicts 2,700 primitive rational Hodge dimensions for every integer parameter congruent to 1 modulo 23. The [exact check](frobenius_check.py) verifies the finite-field part only. See its [output](frobenius_checks.txt).

## Reproduce

From this directory, check distributed file digests before rebuilding. The Python scripts use the standard library only. PDFs rebuilt with different toolchains may have different bytes.

```sh
shasum -a 256 -c SHA256SUMS
python3 check.py | diff - checks.txt
python3 binary_check.py | diff - binary_checks.txt
python3 local_check.py | diff - local_checks.txt
python3 determinant_check.py | diff - determinant_checks.txt
python3 frobenius_check.py | diff - frobenius_checks.txt
python3 growth_check.py | diff - growth_checks.txt
tectonic growth.tex
tectonic determinant.tex
tectonic bridge.tex
tectonic binary.tex
```
