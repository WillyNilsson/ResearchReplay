# Common two-Selmer classes in a quadratic twist family

[Paper](intersections.pdf) · [LaTeX](intersections.tex) · [Finite checks](check_intersections.py)

Research draft by Willy Nilsson with substantial AI assistance. No priority claim, external peer review or formal verification.

## A counterexample on the first three pages

[Paterson, Heuristic 7.5(1), Remark 7.6 and §7.4.1](https://arxiv.org/abs/2401.08836) asks about a fixed elliptic curve and a fixed quadratic field outside its two-division field. Do almost all pairs of twists have trivial intersection of their two-Selmer groups under the natural identification of their two-torsion?

Take $E:y^2=x^3+4x^2+x$ and compare the twists by $d$ and $5d$. The two-division field is $\mathbb Q(\sqrt 3)$. For $d=721=7\cdot 103$ a common nonzero cocycle is the quadratic character of 721 times $(0,0)$.

To see why the example persists, count distinct primes $p\mid d$ outside 2, 3 and 5. Let $A$ count those where 3 is a nonsquare. Let $R$ count those where 3 is a square and 5 is a nonsquare. The common space has dimension at least $A-R-4$. The two prime densities are $1/2$ and $1/4$. The bound tends to infinity in probability. This part uses elementary descent and ordinary prime-divisor statistics. It is independent of the later distribution arguments and of the other drafts in this repository.

## Further claims in the draft

- Theorems 1 and 3 classify the density of trivial intersection as 0, 1/2 or 1 over every fixed number field, including the fluctuations in the two exceptional regimes.
- Theorems 4 through 8 study the effect on base change. In the example the common classes that lift to four-Selmer on both sides disappear with probability tending to one. The two rational point groups then generate the points over the quadratic field integrally.
- Theorems 9 through 11 concern unbalanced isogenies. The last theorem proposes a full joint law through all powers of two for any fixed list satisfying the stated disjointness condition. Its highest levels rely on an adaptation of [Smith's grid argument](https://arxiv.org/abs/2207.05674v2). The exact hypotheses of the individual results matter.

The split case over the rationals was treated by [Morgan and Paterson](https://arxiv.org/abs/2011.04374), with stronger mean estimates. The question concerns the fixed-twist prediction. It does not challenge Paterson's theorems about averaging over elliptic curves.

Run `python3 check_intersections.py` for the example, 4,096 local subspace tests and the nullity recurrence for 33,868 alternating matrices. These check finite parts of the argument only. They do not compute full Selmer groups or establish any density statement. Build with `latexmk -pdf intersections.tex`.
