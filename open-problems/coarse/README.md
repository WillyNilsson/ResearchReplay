# Coarse and uniform embeddability differ for Banach spaces

**Research draft for independent review. We make no claim of priority.** Literature searches are incomplete. Prepared with AI assistance for Willy Nilsson.

Read [the paper](coarse.pdf). The [TeX source](coarse.tex) is standalone. Compile twice with pdflatex. The main separation argument through Section 4 is independent of the companion papers, except for contextual references to reflexive spaces and related results. Section 6 uses their averaging lemma.

The source question is [Baudier and Lancien, Problem 1](https://arxiv.org/abs/2512.00817v1). See [sources and related work](literature.md). The implication from uniform to coarse embeddability is outside the result.

## Formal results

The Lean proof gives a direct counterexample. Both spaces in the existential theorem are separable real Banach spaces. A continuous expansive map preserves every distance at least one exactly. Every uniformly continuous map into the same target from the source ball has arbitrarily small image distances on pairs at distance two. The formal proof also treats the case of one target for all separable metric sources.

* [Embeddings/Main.lean](lean/Embeddings/Main.lean) contains Coarse.kalton. It states both control conditions for coarse embeddability, the failure of uniform embeddings of the space and ball, and collapse on every sphere for uniformly continuous maps.
* [Embeddings/Universal.lean](lean/Embeddings/Universal.lean) contains Coarse.one_target. It gives a single separable real Banach space, the exact assertion at any positive threshold for arbitrary separable metric sources, and the obstruction for the fixed source ball.
* [Embeddings/Sums.lean](lean/Embeddings/Sums.lean) contains Coarse.sum_collapse, valid without a uniform bound on the distortions of the individual summands.
* [Embeddings/Target.lean](lean/Embeddings/Target.lean) contains Coarse.exact_target, the combination for each separable Banach source. The metric version uses [Embeddings/Cantor.lean](lean/Embeddings/Cantor.lean).

The source X is presented as the closed span of profiles in bounded real sequences. These profiles are finitely supported. Their one-index special cases span all finitely supported sequences, so this is a model of c₀. No external identification of this span is needed in the quantified Lean theorem. The Lean target uses a graph norm model, described in Section 7. The identification of the paper's more specific target with an equivalent norm on the free space of the integer grid, its isomorphism properties, the variant with positive disjoint supports, and the extension to general weakly Cauchy sequences are paper arguments.

## Reproduction

Use Lean 4.28.0 and the mathlib revision pinned in the Lean package. The project includes only source files and the verification transcript. It contains no local compiled Lean modules.

From the lean directory, with mathlib dependencies and their compiled library available, run

    lake env python3 verify.py

On a fresh system with network access the usual preparation is

    lake exe cache get

The verifier compiles all 20 project modules from source to a temporary directory, treats warnings as errors, checks the axiom lists for the four main declarations, and runs leanchecker on the project. Its captured output is in [replay.txt](lean/replay.txt). The only foundational axioms reported are propext, Classical.choice and Quot.sound. The project verification is relative to the installed Lean and mathlib dependencies.
