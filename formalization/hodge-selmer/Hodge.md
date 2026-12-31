# Detecting the numerical radical

Source is [signs.tex, lines 275–364](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/gln-research/hodge/hodge-signs/signs.tex#L275-L364), section `positive`, Lemma `wedge` and the completion of Theorem `main`. See [the statement and equation `sign`](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/gln-research/hodge/hodge-signs/signs.tex#L95-L109). The Lean modules are `Nilsson/Hodge.lean` and `Nilsson/Rational.lean`. The latter proves the stronger combined theorem `Nilsson.Hodge.ProjectiveData.sign_and_radical` described below. All names below are in `Nilsson.Hodge`.

## What is checked

* `power_top` and `power_beyond` work in any commutative ring. If powers of a and b of exponents m+1 and n+1 kill x, the power of a+b of exponent m+n on x is precisely the binomial coefficient times a^m b^n x. The next power kills x.
* `Square.alt_power`, `Square.alt_primitive` and `Square.alt_square` prove the Lefschetz action and the trace on the alternating product. Write A=h^e a, B=h^e b, assume hA=hB=0, and let w be a⊠b−b⊠a. Then H^(2e) w = c (A⊠B−B⊠A), H^(2e+1) w=0 and the trace of w H^(2e) w is 2c times the determinant of the pairing matrix, where H=h₁+h₂ and c=binom(2e,e). Using the low representative w scales the manuscript's high class by c and its square by c². This integer normalization avoids division in the product ring.
* `Square.wedge` proves that if a,b are low, A,B are rational algebraic, hA=hB=0, the trace of aA is zero and the trace of aB is rational, then the trace of aB vanishes. It uses the universal sign input on the square stated below. No rationality of the trace of bB or algebraicity of a,b is required.
* `kill_delta`, `ProjectiveData.primitive_lift`, `algebraic_lift` and `high_lift` in the same namespace construct the complementary lift B=D_L b with D_L the manuscript's finite sum. `ProjectiveData.trace_lift` proves that pairing with the pulled-back x recovers the intersection of x and b. `ProjectiveData.primitive_pull` and `ProjectiveData.trace_power` give primitivity and the exact binomial coefficient on the diagonal.
* `ProjectiveData.numeric_of_isotropic`, `ProjectiveData.isotropic_iff_numeric` and `ProjectiveData.radical_iff_numeric` combine the computations. For every rational algebraic x in the designated low degree killed by L^(k+1), the following are equivalent.
  1. The trace of x L^k x is zero.
  2. The trace of x L^k y is zero for every primitive rational algebraic y of the same degree.
  3. The trace of x b is zero for **every** complementary rational algebraic b.

The nonzero sign (−1)^i is immaterial for these zero tests. In the intended specialization k=n−2i and l>n. The formal theorem only needs the displayed nilpotence and degree conditions.

## Inputs and boundaries

The even cohomology rings of the base, its product with projective l-space and the square of that product are abstract commutative rings R,S,T. Traces are additive maps to a characteristic-zero field K. The proof uses the following data.

* `Square` supplies two ring homomorphisms S→T for exterior products, the product trace formula, the low pieces on both spaces and closure under exterior products in those degrees. Subrings encode rational algebraic classes, also closed under exterior products.
* `Square.RationalSign h e` is the input from Proposition `rational` on the square in low degree 2r with r even. For every low class w killed by H^(2e+1) whose H^(2e) image is rational algebraic, if the trace of w H^(2e) w is a rational number q then q≥0. It is an assumption on all such classes. The proof verifies each of its premises for w. This input is discharged by the further construction below for positive even square index.
* `ProjectiveData` supplies pullback, the hyperplane class z, L^(l+1)=z^(l+1)=0, and the trace formula for each monomial of z-degree at most l. The designated low and complementary cycles are closed under the relevant cup map and have rational intersections. Their pullbacks, the pulled-back polarization and z are algebraic. Pullback respects the low degree, the complementary monomials have the specified high degree, and multiplication by (L+z)^(k+l) from the low degree surjects onto the high degree by hard Lefschetz. The inverse representative is chosen from this surjectivity.

The earlier `HodgeWedge.lean` on the separate verification branch supplies a formal pairing computation and assumes the scaling, rational sign of the wedge and compatibility with all complementary intersections. Here the binomial action, both projective coefficient computations and the construction of the class to which the sign applies are proved in Lean. No code from that branch is imported.

This first module gives a conditional algebraic proof of the radical step. The next module reduces its sign hypothesis to the earlier geometric obstruction.

## Proposition `rational` and the combined sign and radical theorem

The module `Nilsson/Rational.lean` covers [Proposition `rational`, lines 283–324](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/gln-research/hodge/hodge-signs/signs.tex#L283-L324), for i>0 and every k≥0. It uses [Lemma `forbidden`, lines 188–195](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/gln-research/hodge/hodge-signs/signs.tex#L188-L195) as an external input. The following names are in `Nilsson.Hodge`.

* `Auxiliary.square`, `primitive` and `volume` calculate the class x₀ on the 2i projective lines using only the vanishing of the hyperplane squares. The top class of these lines is the product of their hyperplanes. The integral factor of x₀² is (−2)^i.
* `pad` applies the paper's extra projective-line trick in every degree. Put n=k+2i. On the extra line with hyperplane z the cycle is z times the high class. The proof uses H^(k+1)x=(k+1)z L^k x there. This keeps the square unchanged at k=0 and introduces a harmless positive factor at larger k.
* `SignProduct.C_alg`, `left_power`, `right_power`, `C_left`, `C_right` and `detect` compute the two actions, the primitive conditions, the degree of the cycle and the separation needed for a nonzero eigenvector. The positive Lefschetz coefficients in this normalization are D₁=binom(n+1,k+1)(2i)!(k+1) and D₂=(n+1)vol. The cycle coefficients are q and (−2)^i.
* `SignProduct.rational` derives (−1)^i q≥0 for every low x killed by L^(k+1) whose high image is rational algebraic and whose trace of x L^k x equals the rational q. A negative signed value gives a square root of q(−2)^i/(D₁D₂), a negative rational. The proof invokes `Nilsson.Exchange.eigen` from `Nilsson/Exchange.lean`, verifies the strict dimension inequalities and contradicts `forbidden`.
* `Square.sign_from_forbidden` and `ProjectiveData.radical_from_forbidden` discharge the square sign assumption above, at positive even square index.
* **`ProjectiveData.sign_and_radical`** applies the construction twice. For every primitive rational class x of positive codimension i it obtains a rational q equal to the trace of x L^k x, proves (−1)^i q≥0, identifies vanishing of that number with vanishing of the pairing with every complementary rational class, and proves the same equivalence for radical membership.

### Precise extra inputs

The final result uses `Square` and `ProjectiveData` as above, plus two `SignProduct` structures for the original space and the square of its projective product. The indices are (i,k) and (2i,2(k+l)). The coefficient field has characteristic zero and contains square roots of negative rationals, as it does after passing to an algebraic closure.

Each `SignProduct` supplies pullback and the scalar map, the square-zero line classes, a positive rational volume, vanishing above the top degree, the expression of the top Lefschetz power via a point class, the point-class trace identity and nonvanishing of the total point class. It records that the two low vectors and their scalar multiples have the required degree, that rational cycles have the prescribed product and hyperplane closure and that the relevant high classes pull back algebraically. In the first product all low inputs are rational cycles. In the second product the high class must pass the algebraicity test from `Square`. Finally `forbidden` rules out a nonzero primitive eigenvector for an algebraic cycle of the computed codimension when its eigenvalue squares to a negative rational. It does not assume the sign or radical conclusion.

The geometric realization of these inputs and the proof of `forbidden` by Chern-class constructions remain external. The combined theorem omits the separate codimension-zero degree argument and the extension of positive definiteness to the real numerical quotient.

## Further reduction to bundle data

[Forbidden.md](Forbidden.md) describes the subsequent proof of Lemma `forbidden` from projective-bundle and hard Lefschetz data. The strongest combined statement is now `Nilsson.Hodge.ProjectiveData.sign_and_radical_from_bundles` in `Nilsson/Geometric.lean`. It uses `SignProductData` and `SignProductData.Realized` for both products. Neither eigenvalue exclusion is assumed there.
