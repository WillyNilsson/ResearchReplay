# Sharp growth bounds for embeddings into Lq

**Research draft for independent review. We make no claim of priority.** Literature searches are incomplete. Prepared for Willy Nilsson with substantial AI assistance.

[Read the paper](growth.pdf) · [LaTeX source](growth.tex) · [Related paper on sequence targets](../lp/)

For a coarse embedding, how far can points move from the image of the origin when the input lies in a ball of radius t? How much can **any** two points at distance at most t be separated? These two upper bounds have different optimal powers.

For 2 < p ≤ q < ∞, source Lₚ or ℓₚ and target Lq on the unit interval, the two growth bounds with respective exponents 0 < β ≤ γ ≤ 1 are possible together exactly when

    β(q − 2/γ) ≥ p − 2.

Thus for L₃ into L₆, linear expansion allows radius growth of order t to the power 1/4. The smallest possible expansion power 1/2 forces radius growth of at least the same power. The paper also gives a necessary bound for maps into the sequence space, and finite-dimensional snowflake bounds with a logarithmic gap at α = 2/q. It does not settle all mixed-exponent sequence targets.

The paper builds on [Mendel and Naor](https://arxiv.org/abs/math/0406349), [Naor and Schechtman](https://doi.org/10.1017/fmp.2016.1), Naor's sharp metric inequalities and the recent work of Siyuan Li on [snowflake exponents](https://hexagonmath.org/abs/2612.04560v1) and [dimension dependence](https://hexagonmath.org/abs/2612.04563v1). See the first section for the precise overlap.

This paper is a written proof. The companion Lean project covers [Baudier and Lancien's Problem 24](https://arxiv.org/abs/2512.00817v1) and selected related results. Compile this paper with three passes of pdfLaTeX.
