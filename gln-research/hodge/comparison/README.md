# A common local parameter from good-place polynomials

**Willy Nilsson** · Research draft with substantial AI assistance · 29 December 2026

[Paper](common.pdf) · [LaTeX source](common.tex) · [Arithmetic test on crystalline periods](../interface/) · [Local comparison](../compatibility/) · [Finite-field construction](../realization/)

**This is a conditional deduction.** We use the arithmetic statement file at [constantterm/gln revision 2e2c0bf](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474). It has intentional proof placeholders. We have not rebuilt the upstream proof library. The period-ring interpretation of the statements and all the geometric applications are on paper. There is no claim of priority or external peer review.

## The comparison

Fix geometric Galois representations over one number field. Transport their good Frobenius polynomials to the complex numbers. Suppose any two agree outside a finite set of places that can depend on the pair.

* [Theorem 2](common.pdf) gets one common family of local parameters, chosen before varying the coefficient prime, identification and representation. For a completely reducible global input it identifies the actual unfiltered local pair. For a pure input it identifies the Frobenius-semisimplified pair, including monodromy, and gives weight–monodromy.
* Corollary 3 applies complete reducibility only to special double covers. Through the companion construction this would give Frobenius semisimplicity over finite fields. It would also give comparison of the actual local pairs of smooth proper varieties over finite extensions of ℚₚ at every coefficient prime, including p. The last part treats projectors and correspondence traces.

## What Lean checks

[Common.lean](Common.lean) checks a matrix implication. The theorem `commonOfClauses` takes the existence and compatibility fields as inputs. The theorem `common` extracts them using projections of `Results.words` and `Results.galois_to_automorphic`. Both printed axiom reports contain `sorryAx` because the types also depend on supporting declarations supplied with placeholders.

[TraceCommon.lean](TraceCommon.lean) reports the declarations directly mentioning the placeholder axiom reachable from the final theorem through types and proof terms. All 157 distinct names reported in this run occur in the pinned [comparator list](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/comparator.json). The two results above are the only names in that list of 157 under `Results`. This is a syntactic diagnostic. It does not measure a minimal set of mathematical assumptions or validate the external proofs.

## Replay

From a clean checkout of the upstream GLn repository, with Git, Python 3 and Lean via elan, run

~~~sh
git checkout --detach 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474
lake exe cache get
lake env bash /absolute/path/to/ResearchReplay/gln-research/hodge/comparison/replay.sh
~~~

[The script](replay.sh) expects Lean 4.34.1 and mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. We ran it with the corresponding compiler on `PATH` and the prebuilt dependencies on `LEAN_PATH`. Run with Python assertions enabled. It checks the source pin and specification digest, then compiles the specification and this deduction in a fresh temporary directory. It prints that path and leaves the reports there. It does not invoke the solution comparator. See [the independent verification materials](https://math.mit.edu/~drew/gln/) for a separate investigation of the upstream library.

Build the paper with `latexmk -pdf -interaction=nonstopmode -halt-on-error common.tex`.
