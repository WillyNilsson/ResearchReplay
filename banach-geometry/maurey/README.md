# Arbitrary distortion in subquotients of superreflexive Banach lattices

Willy Nilsson, with substantial AI assistance from OpenAI ChatGPT and Codex. Research draft, 28 December 2026. No claim of priority or external peer review.

[Read the paper](distortion.pdf) · [Standalone TeX](distortion.tex) · [Lean sources](lean/) · [Earlier edition](../embeddings/papers/distortion.pdf)

Theorem 1 proposes an affirmative answer to [Maurey's question on page 9](https://arxiv.org/pdf/math/9306212#page=9). For each distortion threshold one norm is chosen in advance, and every infinite-dimensional subspace must contain the two witnesses on the original unit sphere. Section 8.4 gives the direct proof after the simultaneous tests. The stronger finite-dimensional statement is Theorem 7.

Proposition 2 sharpens the curvature estimate. Theorem 16 characterizes simultaneous witnesses for a particular family of norms. Appendices A and B give sharp growth criteria and the asymptotic minimum cost of averages with restricted support.

## Scope of verification

Four Lean modules compiled and passed local kernel replay under Lean 4.36.0. The real norm construction assumes simultaneous tests. The trial formulation deduces passing witnesses from moment hypotheses. The frame deduction assumes coverage of directions. The construction of those inputs, analytic estimates and the full theorem remain written proofs. The Lake wrapper still needs a clean build.

With Python 3, pdfLaTeX and Poppler on the path, run

    python3 preflight.py
    python3 checks.py
    shasum -a 256 -c SHA256SUMS.txt

The finite diagnostics test the sign matrices, conditional averaging and slot offsets. They are separate from the proofs. The preflight compares extracted PDF text and citation keys, without checking literature priority.
