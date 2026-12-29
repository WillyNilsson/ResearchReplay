# Can reversible walks and martingales have different best exponents?

**Proposed answer – yes.** Read [the 28-page manuscript](../../banach-geometry/embeddings/papers/separation.pdf), especially pp. 1–4, 14–16 and 18–22. This written proof has had AI-assisted mathematical checks. There has been no external referee report or end-to-end formal verification. We make no priority claim. [Public version of 29 December 2026](https://github.com/WillyNilsson/ResearchReplay/commit/26930e922814860d5be1d6a94dd6f925f0f4c816).

## What changes

A reversible random walk, started in equilibrium, looks statistically the same when played backwards. A martingale can use its entire history to decide how to make its next fair wager. In a Banach space both tests ask how the distance traveled can grow relative to the sizes of the individual steps. A larger type exponent gives stronger control.

- [Naor, Peres, Schramm and Sheffield](https://arxiv.org/abs/math/0410422), together with Pisier’s smooth renorming theorem, give the implication from martingale type at a power to Markov type at that power. [OpenAI](https://doi.org/10.83295/8u3k-23gp) shows that the existence of *some* exponent above one is equivalent for the two tests. That answers Naor’s earlier qualitative question.
- The present question asks whether the **suprema** of the exponents agree. Theorem 1 gives examples for every $1<p\le2$. For any prescribed upper bound $1+\epsilon$ on the Markov constant at $p$, one can set the supremal martingale exponent to any $r$ in a sufficiently short interval immediately below $p$. At $r$ the martingale inequality itself can hold or fail. In particular Markov type two can coexist with failure of martingale type even at an exponent strictly below two.
- Theorem 2 handles arbitrarily slow divergence at a missing martingale endpoint. Remark 12 describes making the Markov endpoint itself fail. Proposition 13 gives matching bounds up to universal factors on the largest possible gap in reciprocal exponents as $M_2$ tends to one. Corollary 14 gives the dual separation and an extension application.
- The paper leaves open which pairs are possible far from the diagonal. It gives an order estimate for quadratic stability, without determining a leading constant. It gives no general characterization of power-type smoothness by metric conditions.

## Where to look hardest

On a binary tree each new martingale sign chooses the next branch, leaving a long signed sum perfectly aligned. The norm tests even a branch chosen after the whole trajectory has been seen. The hard step is proving that no reversible chain can produce a comparable effect on too many nested scales. Proposition 3 uses a strict saving when combining smaller subtrees. An estimate with an uncontrolled multiplicative constant at every generation would be insufficient.

1. In Section 3, check the change of path weights for a walk killed at a state-dependent rate. A cut can fall where the original killing rate is zero. The reversed suffix formula explains why the denominator is the total exit rate.
2. In Section 4, the positivity on comparisons of an unflagged order is essential. The appendix gives a second, finite proof with a rate. The condition restricting the lifetime relative to a time scale is imposed only on the flags.
3. In Sections 5–6, check the order of the supremum, random cuts, changes of measure and averaging. The compensator argument runs under the original walk. The central interval uses two independent observations of the same prefix. The remaining intervals are ordered separately on the two sides.
4. In Section 7, equation (39) handles all finite lengths, including the endpoint. The replacement along a chosen continuation in each bin must be odd in the current array. Proposition 13 uses approximate polarization and averages of independent copies to handle centered differences that may be asymmetric.

## Review and reproduction

[Recursion](review/audit_recursion.md), [order](review/audit_order.md) and [exponents](review/audit_exponents.md) refer to the [earlier source snapshot](review/reviewed-version.tex) and the [quadratic improvement](review/sharp.tex). They are included to make objections and derivations traceable. Their line numbers refer to those files. In the revised manuscript the extra summand in Remark 12 has its dimensions tied to the growth profile. Unrestricted dimensions could have destroyed the slow growth bound. The revision also clarifies the small-length range, the two-cut calculation, the stopping intervals, the projection to metric cotype and the polarization argument. The order report summarizes the literature search and its limits.

From the manuscript source directory compile [separation.tex](../../banach-geometry/embeddings/source/separation.tex) with pdfLaTeX three times or use latexmk. The file [shared.tex](../../banach-geometry/embeddings/source/shared.tex), TikZ and caption are required. In the [checks directory](../../banach-geometry/embeddings/checks/) run `python3 separation_check.py` with standard Python 3 to check identities using exact fractions on 36 reversible networks and seven binary tree examples. These examples test the formulas. They cannot establish estimates uniform over all chains and depths.
