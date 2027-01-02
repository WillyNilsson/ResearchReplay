# Monodromy and lines on self-associated intersections of diagonal quadrics

Willy Nilsson with substantial AI assistance from ChatGPT and Codex. Research draft for independent review. No priority claim or formal verification.

[Manuscript (PDF)](Gale.pdf) · [LaTeX](Gale.tex) · [Finite checks](check_gale.py) · [Recorded output](check_gale.txt)

## The question

What happens to the cohomology of a double cover of projective $g$-space branched in $2g+2$ hyperplanes when the arrangement is its own Gale dual? Take a maximal isotropic $(g+1)$-plane $L$ for the dot product in $\mathbb C^{2g+2}$ with every maximal minor nonzero. The smooth simultaneous square-root cover $X_L$ is a complete intersection of $g+1$ diagonal quadrics. It also carries many smaller character spaces.

## Proposed results

- The full sign character splits into two summands of dimensions $\frac12(\binom{2g}{g}\pm 2^g)$. The smaller summand comes from lines on $X_L$ for every allowed $L$. Section 3 computes the diagonal multiplicity and specializes the cycle when the family of lines has excess dimension.
- The connected algebraic monodromy is the full product of the classical groups on the individual pieces, including all the nonzero proper characters. One can see it by varying a line bundle of degree $2g$ on a **fixed** hyperelliptic curve. The key distinction is between the convolution group in Section 5 and ordinary monodromy in Section 7.
- For very general members this gives the generalized Hodge conjecture on a single member. In odd dimension it gives the rational Hodge conjecture on all powers. In even dimension the all-powers problem reduces to specific determinant classes. For $g\ge3$, the dimension needed from an individual factor in a product realization is sharp.
- Section 9 treats a smooth crepant model of the double cover. In dimension three the ranks are 14 and 6. In dimension four they are 43 and 27, and the rank-27 piece is realized by a surface.

## Inputs and comparison

The coordinate multiplication map, the evaluation quotient and the perfect pairing are from [OpenAI, *Abelian covers, Gale correspondences, and the Hodge conjecture for powers*](https://raw.githubusercontent.com/openai/math/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Abelian-covers-Gale-correspondences-and-the-Hodge-conjecture-for-powers-October-6-2026/paper.pdf), Lemma 5.5 and Theorem 6.1. The source's Theorem 1.2 concerns codimension at most two. This draft uses the involution on a constrained higher-codimension family. The six-dimensional contribution for regular Cayley octads has a direct precedent in [Terasoma, Theorems 1.1 and 5.1](https://arxiv.org/abs/1001.4846v1).

The convolution argument draws on [Podelski, Section 4](https://arxiv.org/abs/2611.28722v2), [Krämer, Sections 4–5](https://arxiv.org/abs/1309.4726v1), [Liu–Maxim–Wang, Proposition 5.4 and Theorem 5.5](https://arxiv.org/abs/1804.05014v3) and [Weissauer, Theorem 3](https://arxiv.org/abs/1207.4039v3). For ordinary monodromy the paper uses [Xu, Propositions 4.3–4.4](https://arxiv.org/abs/1609.04165v2), a version containing the correction to Proposition 4.2, and compares [Xia–Xu, Section 3.2](https://arxiv.org/abs/2512.07488v2).

## What to check

The conclusions are conditional on the arguments surviving review. Particularly useful points to check are the specialization of the incidence cycle in Section 3, the self-twist exclusion including triality, and the rank bound on the product of two simultaneous meridians. The power statement uses independence of the groups across characters. The proof does not establish a Chow-motive decomposition.

Run `python3 check_gale.py` with the standard library. The script checks 66,194 exterior wedges, distinguishes the sets of bad partitions in dimensions 2 through 6, tests the six-coordinate K3 line intersection matrix, and computes twenty diagonal fiber examples in dimensions 2 through 5 over a prime field. The latter use exact Macaulay ranks. Individual examples do not establish any generic or Hodge-theoretic assertion.
