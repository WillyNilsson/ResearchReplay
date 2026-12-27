# Odd cycle transversals above the square root

[Manuscript](width.pdf) · [LaTeX](width.tex) · [Wiring diagram](wiring.tex) · [Local replacement](triple.tex) · [Source checks](literature.md)

AI-generated research draft prepared for Willy Nilsson, December 2026. We make no claim of priority. Literature searches are incomplete.

## Result

[Esperet and Stehlík](https://arxiv.org/abs/1509.07716v2) proposed that every nonbipartite projective quadrangulation on n vertices has an odd cycle transversal of size at most √n. For every integer k ≥ 7 the manuscript constructs an example on k² − 1 vertices with minimum transversal size k. These maps have maximum degree six, two vertices of degree two, and at most 27 vertices whose degree differs from four. All faces have four distinct vertices. The exact least order when k = 7 follows from their upper bound. The general least order is unknown to us.

## Three verification routes

1. [width.py](width.py) reconstructs the family from an adjacent-swap word. It checks cellular embeddings using edge incidences, circular vertex links, connectivity and Euler characteristic. A parity-cover search computes odd girth and face-width, using the equality between face-width and transversal size proved in the manuscript. Two stand-alone face lists [48.json](48.json) and [63.json](63.json) are checked separately. The second list differs from the generated 63-vertex graph even in its degrees. See [examples.txt](examples.txt).
2. [direct.py](direct.py) works directly with undirected edges. It verifies selected induced odd cycles, branches on all ways of meeting them with too few vertices, and verifies bipartiteness after deleting the specified optimal sets. It also checks that the Lean face table agrees with 48.json. The two lower bounds use 3,071 and 14,023 cycles respectively. See [direct.txt](direct.txt).
3. [Width.width_counterexample](lean/Width.lean) is a Lean 4.28.0 proof for the 48-vertex graph. It proves that all pairs of odd closed walks meet, that the chromatic number is four, that the odd girth is seven and that the minimum transversal size is seven. It uses no surface assumptions. Its graph is defined on Fin 48 by the consecutive pairs of [47 cyclic quadruples](lean/Width/Seed.lean). The finite tables are checked by ordinary kernel reduction. [certificate.py](certificate.py) independently regenerates the height and intersection tables. See [certificates.txt](certificates.txt).

The formalization covers the graph-theoretic finite example. The embedding and the proof for all k remain written mathematics. The Python checks and the arrangement search that led to the seed word are independent of Lean. The Lean theorem uses only the standard library and reports propext, Classical.choice and Quot.sound. See the [build](lean/lake-build.txt) and [kernel replay](lean/replay.txt).

## Reproduction

Use Python 3.10 or later with assertions enabled. No Python packages are needed.

    python3 width.py
    python3 width.py 7 11 15 --save maps
    python3 direct.py
    python3 certificate.py

The formal proof can be rebuilt with the pinned Lean toolchain. The verifier compiles all source modules in a fresh directory, checks the axiom report and replays all project declarations through the Lean kernel.

    cd lean
    lake build
    lake env python3 verify.py

Build the PDF by running pdflatex twice on width.tex in this directory. The two TikZ figures are included as source files.
