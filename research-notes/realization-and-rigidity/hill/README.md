# Confluent Heun equations and two-harmonic Hill operators

**Willy Nilsson** · Research drafts with substantial AI assistance from ChatGPT and Codex · January 2027

## Inverse monodromy for confluent Heun equations and their degenerations

[Manuscript](confluent.pdf) · [LaTeX](confluent.tex) · [Scope and numerical checks](confluent_scope.md)

Theorem 1 gives the full permutation group of the energy sheets for the confluent equations in the paper. Theorem 2 computes a second exponential scale when one factor in the leading term vanishes. The proof uses two solutions at each irregular end and an identity for their Wronskians. The ordinary differential equation results do not settle continuation of nonlinear integral-equation contours.

This draft uses the [regular Heun companion](https://github.com/WillyNilsson/ResearchReplay/blob/2d5f259fa2641f3af3d780a83970d8357b6832e6/research-notes/realization-and-rigidity/continuation/sheets.pdf) for continuation and the fixed-resonance test. The [walk paper](https://github.com/WillyNilsson/ResearchReplay/blob/f1f97f8e6159bdfca8abfb68c5f6ac4811104cec/research-notes/realization-and-rigidity/walks/walks.pdf) gives a separate calculation in one of the vanishing cases.

## Hill projections with two harmonics

[Manuscript](hill.pdf) · [LaTeX](hill.tex) · [Scope and numerical checks](hill_scope.md)

The second paper applies the first to potentials with frequencies among $-4,-2,2,4$ on $[0,\pi]$. Its high-energy criteria include the integer-square parameters excluded in [Djakov and Mityagin, Theorem 21](https://arxiv.org/abs/0911.3218v1). The uniform projection test extends the two-coefficient case of [Veliev, Theorem 10](https://arxiv.org/abs/1906.04912v2). With frequencies of both signs present, the larger norm of a high pair of simple spectral projections converges to one in angle average in $L^p$ for $1\le p<2$. The second moment can already be infinite.

The recorded numerical runs use finite Fourier matrices. The point estimates have no interval error bound. Proposed arguments for review, with no priority claim or formal verification.
