# Two-Selmer groups over number fields and their growth in quadratic extensions

[Paper](fields.pdf) · [LaTeX](fields.tex) · [Finite checks](check_fields.py)

Research draft by Willy Nilsson with substantial AI assistance. No priority claim, external peer review or formal verification. The arguments here require neither the Birch and Swinnerton-Dyer conjecture nor a conjectural estimate for torsion in class groups.

## What is averaged

Fix a number field K. Count elliptic curves defined over K, up to K-isomorphism, in the naive height ordering of Section 1. Theorem 1 proposes the exact first and second moments **3 and 15** of the size of the two-Selmer group. The second value is the case p = m = 2 of [Poonen and Rains, Conjecture 1.1(c)](https://arxiv.org/abs/1009.0287) in this ordering. The paper does not settle the full distribution. There is a [shorter route over the rationals](../second-moment/) using the earlier upper bound of [Bhargava, Shankar and Swaminathan](https://arxiv.org/abs/2110.09063v1).

Now fix any quadratic extension L/K. Keep sampling curves over K and take their two-Selmer groups over L. Theorem 9 gives the following limiting means, where G is the Euler product of mean local norm indices in Section 8.

| Elements counted | Mean |
| --- | ---: |
| All | G + 6 |
| Fixed by the nontrivial automorphism of L/K | G + 2 |
| Moved by it | 4 |

The last number counts elements, including both members of each orbit of size two. It is independent of the extension. The key sign cancellation is a statement about pairs of classes on the same curve. Lemma 10 and Corollary 11 give the joint count for any finite list of independent quadratic characters.

## Points for review

- The change of local condition at a multiplicative prime in Lemma 4 and its use in Proposition 7, including the weighted control of large square factors.
- The two orbital changes of variables over a number field. The short-coefficient lattice and both group volumes must use the same local measure convention.
- The oriented lifts in Lemma 10, including the number of global choices, the local central stabilizers and the Tamagawa factor.

Run `python3 check_fields.py` with Python 3.10 or later for the rational inequalities on the cusp regions, valuation cases, alternating character sums and volume ratios. These tests cover finite algebraic calculations. The counting arguments and cited results require mathematical review. Build with `latexmk -pdf fields.tex`.
