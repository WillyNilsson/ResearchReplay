# Exponential controlled dimension growth

**Research draft for independent review. We make no claim of priority.** Literature searches are incomplete. Prepared with AI assistance for Willy Nilsson.

The eight-page paper is in [diameter.pdf](diameter.pdf). [diameter.tex](diameter.tex) builds with two passes of pdfLaTeX. The [literature note](literature.md) explains the problem statements, earlier work, and limits of the priority check.

## What is proved

* Theorem 1 gives a two-generator, residually 2, locally finite-by-cyclic group with ordinary asymptotic dimension one. Given any nondecreasing diameter and cardinality controls, the group can be chosen so that the required number of colors and the expansion ratio on sets below the cardinality bound grow exponentially at every sufficiently large scale. One explicit group works for all exponential diameter bounds.
* Section 1.2 gives an elementary example for a single exponential control using an iterated binary lamplighter.
* Theorem 2 gives a sparse version. Two colors with linear component diameter work at arbitrarily large scales. At other arbitrarily large scales, exponentially many colors are needed even with a prescribed superexponential diameter allowance.
* The paper gives polynomial-time word tests, statements for finite quotients and a profinite action, and a multiplicity variant. These additional results have written proofs. The Lean project checks the two main results.

## Lean proof

The dependency-pinned Lean 4.28.0 package is in [lean](lean). The entry point [Contour.lean](lean/Contour.lean) lists the main results and their axiom dependencies. From that directory, with Lean installed and the dependencies available, use

```sh
lake exe cache get
lake build Contour
lake env python3 verify.py
```

The cache command is optional with an existing build of the pinned mathlib revision. For this run the package was built against locally staged copies of those dependencies. The verification script compiles into an empty temporary directory with warnings treated as errors, checks the axiom report, and runs Lean's kernel checker on all local modules. No compiled Lean files are supplied.

The two key modules are [Main.lean](lean/Contour/Main.lean) and [RealScales.lean](lean/Contour/RealScales.lean).

| Theorem | Scope |
|---|---|
| Contour.prescribed | Both lower bounds and an exponential upper bound at integer scales. The integer controls can be arbitrary. |
| Contour.prescribed_real | Real-scale version with lower bound \(2^{r/40}\) on the number of colors and the neighborhood estimate. Controls can be extended constantly to the left of 1. |
| Contour.all_exponentials | A single group works for all exponential diameter bounds. |
| Contour.oscillation | Two unbounded scale sequences with the quantitative gap of Theorem 2. |
| Contour.linear_gap | Real-scale separation of the two linear-control notions for a finitely generated group. |

`Example` includes generation by two elements, separation by finite quotients of 2-power order, a surjective homomorphism to the integers with locally finite kernel, and the uncontrolled dimension statement. `Colors` uses **q colors**, so the dimension bound is q minus one. The word ball is defined as a finite power of the generators and their inverses with identity padding. `Chain` uses the reflexive transitive closure of the monochromatic step relation. `ColorsR` floors real radii and diameters because the word metric is integer-valued. The intended radii and diameter bounds are nonnegative.

The Lean and paper constructions use equivalent conventions, with some freedom in the choice of finite groups and cutoffs. The code acts by permutations on the left. It uses a shift by minus one, so conjugation by the ith shift still acts at offset i. The marked involutions act on binary vectors in labelled blocks. The gate at position j adds the preceding bit if the tag at j is the requested letter and its predecessor has a different tag. This directly realizes the triangular-matrix argument, with inactive slots splitting a block into smaller blocks. The code may use the convenient ball bound \(5^D\) to choose girth cutoffs. The sharper exponential upper bound uses a separate count. Sparse scales are chosen via a finite maximum over prefix representatives of differences between a switch word and its ordered form.

## Independent finite checks

Run `python3 finite_checks.py` with Python 3.10 or later. This compares the matrix products and the polynomial-time test for 23,493 label sequences, checks 484 reduced witness words, and exercises involutions and commutation on finite models. Supply a single word argument, for example `python3 finite_checks.py WTTWttwTTwtt`, for the word test of Proposition 7. Lowercase letters are inverses. These computations are checks on the construction and algorithm. The proofs do not rely on the samples.
