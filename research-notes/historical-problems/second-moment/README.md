# Two-Selmer groups and two-class groups

[Read the paper](moment.pdf) · [LaTeX](moment.tex) · [Finite checks](check_moment.py)

Research draft by Willy Nilsson with substantial AI assistance. This is a proposed proof. It has had internal adversarial checks only. No peer review, formal verification or priority claim.

## The claim

Take all elliptic curves over the rationals, in the usual naive height order, counted once each. If `k` is the size of the two-Selmer group then the mean of `k²` tends to **15**. The first moment is 3. Equivalently, the mean number of ordered linearly independent pairs is 8. This is a numerical prediction of [Poonen and Rains](https://arxiv.org/abs/1009.0287), Conjecture 1.1(c), in this ordering. The full rank distribution remains open here.

The [2021 paper of Bhargava, Shankar and Swaminathan](https://arxiv.org/abs/2110.09063v1) proves the upper bound. The draft uses their Theorems 1.1 and 6.1 and gives a lower bound. It needs no new result on the sizes of class groups or fields of restricted ramification.

- Lemma 2 changes the local condition at a multiplicative prime where the discriminant valuation is two. This produces many auxiliary quartics with two double roots.
- Lemma 3 and Proposition 4 use a sieve for symmetric matrices and control the curves discarded in the lower count, including the weight `k²`.
- Sections 5 and 6 count the independent pairs. The delicate points are the two successive orbit weights and the order in which the large primes and the real cutoffs are removed.
- Theorem 5 gives the joint localization law. Two independent global classes give locally independent uniform samples **given the same local curve**. Section 7 explains why averaging the square of a local fraction matters. The four-prime example there checks a general formula in [arXiv:2506.05539v1](https://arxiv.org/abs/2506.05539v1) using the first moment alone.

## Cubic fields and related work

For monogenized totally real cubic fields with normal closure of group S₃, the ordinary, mixed and narrow moments in Theorem 7 are 3, 5 and 9. In the complex case all three are 6. The convention counts a field with a chosen generator of its integers up to translation and sign.

[Bhargava, Shankar and Swaminathan, December 2026](https://hexagonmath.org/2612.08564v1) already have **3 and 6** in greater generality. Their Sections 8 and 9 contain a closely related sieve and lower count. In Lemma 8.4 they use recent field-counting and class-group results. Our argument uses an aggregate weighted estimate in place of that input. Their [separate paper on cubic fields](https://hexagonmath.org/2612.07055v1) treats ordinary, mixed and narrow moments with a different sampling rule. The 2025 paper above already states 3, 6 and 9 as upper bounds and as equalities subject to a tail estimate.

## Reproducing the checks

Run `python3 check_moment.py` with Python 3.10 or later. This checks the residue counts and exact rational inequalities, the local quadratic-space calculation in dimensions two and four, the rank-one counts at four primes, and 160 examples of the trace lattice including all minors. None of these checks establishes an asymptotic or verifies the imported theorems.

To build the paper run `latexmk -pdf moment.tex`.
