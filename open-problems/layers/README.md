# Optimal property Q without reflexive embeddability

**Research draft for independent review. We make no claim of priority.** Literature searches are incomplete. Prepared for Willy Nilsson with substantial AI assistance.

[Read the paper](layers.pdf) · [LaTeX](layers.tex) · [Lean declarations](lean/Layers.lean) · [Replay](lean/replay.txt) · [Axioms](lean/axioms.txt)

[Baudier and Lancien, Problem 33](https://arxiv.org/abs/2512.00817v1) asks whether property Q implies coarse embeddability into some reflexive Banach space. [Kalton, Problem 6.5](https://doi.org/10.1093/qmath/ham018) concerns both coarse and uniform embeddings of Banach spaces or their balls.

A graph test for property Q measures the diameter of the image of a suitable infinite family of interlaced tuples. This paper constructs a countable metric space that passes the test with constant one but fails to embed coarsely into any reflexive Banach space. Fixed tuple lengths and lengths chosen during sampling give different tests. On the level of diameter k ≥ 2 the best distortions are k in stable metrics and k/2 in reflexive spaces, both attained.

The Banach-space construction in Section 5 has the Schur property. Its property Q constants have infimum one. It works for every constant greater than one and fails at one itself. An explicit two-entry map in ℓ₁ proves the failure. The [companion paper](../wsc/) uses a different obstruction and treats duals of asymptotic c₀ spaces.

## Prior results and verification

[Baudier, Schlumprecht and Zsák](https://arxiv.org/abs/2309.11391v1) related Hamming-type interlacing estimates to comparisons between different orderings of the index choices. See their paper and the book for the conventions. The comparison in Section 5 concerns two copies of the **same** map. Stability permits two different maps.

The Lean project proves Theorem 1 for the metric example, with the obstruction at arbitrary target density, the attained constant and both optimal distortion formulae. See [the conclusion](lean/Layers.lean), [the distortion estimates](lean/Layers/Distortion.lean) and [the axiom list](lean/axioms.txt). The proof includes the needed separable stable-metric estimates. The Banach-space example and the ℓ₁ endpoint argument are written proofs.

Use Lean 4.28.0 via elan, Python 3 and the pinned mathlib version. From this folder, run

    cd lean
    lake exe cache get
    lake build
    lake env python3 verify.py

The replay builds the local sources afresh, checks theorem dependencies and uses the Lean kernel to replay local modules. Compile the paper with three passes of pdfLaTeX.
