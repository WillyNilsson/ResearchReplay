# Real character from primitive tests

Source is [real.tex, lines 95–112](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/gln-research/hodge/real-isocrystals/real.tex#L95-L112) and [lines 239–332](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/gln-research/hodge/real-isocrystals/real.tex#L239-L332). The results cover the algebraic proof of Lemma `proper` and Proposition `choice` in section `char`.

## Proposition `choice`

The module `Nilsson/Character.lean` proves `Nilsson.Character.real_character` for every commutative ℚ-algebra A. Assume

* a set s generates A as a ℚ-algebra, with no cardinality restriction,
* −1 is not a finite sum of squares in A, and
* for every x∈s there exist rational a and b with b>0 such that a+b x and a−b x are both sums of squares in A.

The last assumption is `Nilsson.Character.TestBounds`, the form of Lemma `bounds` used here. Equation `bd` supplies a=(s+1) binom(s,d) a₀^d and b=α(s−d+1), in the source's local notation with a₀ the twist parameter. The conclusion is existence of a single unital ring homomorphism A→ℝ. Under generation and these bounds, `real_character_iff` also proves the converse for the sum-of-squares condition.

The following declarations are in `Nilsson.Character`.

1. `maximal_preordering` uses Zorn's lemma to extend the sums of squares. `obstruction` proves the a+bz certificate for a rejected sign. `ordering_of_maximal` uses two such certificates to obtain totality and a prime support via Mathlib's ordering criterion.
2. `fractions_pointed` and `fractions_spanning` check a positive cone on the fraction field of the support quotient, allowing arbitrary signs of the original denominators. `character_of_fractions` installs the linear order from that cone.
3. `image_bound` proves |f(x)|≤a/b from the two sums of squares in any ordered field image. `finite_image` proves by algebra-generation induction that the entire image consists of finite elements. `standardCharacter` uses Mathlib's `ArchimedeanClass.stdPart` and its finite-element addition and multiplication theorems to build a ring homomorphism.
4. `real_character` constructs the required field and verifies its kernel and fraction representation. The theorem claims no injectivity.

## Lemma `proper` and the combined result

The module `Nilsson/Proper.lean` uses `Nilsson.Hodge.power_top` and `power_beyond`. In `Nilsson.Proper`, `proper` derives the second assumption above, and `real_character` combines the derivation with Proposition `choice`.

Take a ring homomorphism f:A→K to a field with t²=−1. For each n>0 and each n-tuple in A, the input `Joint` records simultaneous tests for their f-images and the corresponding product with 2(n+1) projective lines. Its `Block` data specify the following.

* There is a commutative computation ring S receiving K. The test parameters satisfy d<N<2d. The common vector u is killed by H^(d+1) and Cⱼu=f(yⱼ)H^d u for each j. These are the inputs of Lemma `joint`, after pullback. The ring need only model even multiplication and its action on u. For odd u, a square-zero extension of the even algebra by its odd module suffices.
* Each line class squares to zero. Multiplying u by the product of all line classes gives a nonzero element, the Künneth input. The designated low additive subgroup contains scalar multiples of u times each line class. The rational algebraic degree pieces are additive subgroups closed under products in the appropriate degrees. They contain 1 and 1/2 in degree zero, the hyperplanes in codimension one and Cⱼ in codimension d.
* The external Lemma `forbidden` for the product excludes eigenvalues squaring to −1 for any nonzero primitive vector in that low piece and any algebraic cycle of the required degree, when the dimension inequalities hold. This is the geometric obstruction at the preceding section of the source.

The Lean proof calculates the auxiliary cycles C′ⱼ and verifies their degrees. In particular `Lines.top` and `Lines.pair_power` give the factorial factors, `Lines.edge_swap` and `Lines.edge_kill` compute all entries of the matrix units, and `Lines.star` gives the eigenvector calculation. `Lines.vector_ne_zero` isolates the first component using a complementary monomial. `Lines.total_primitive` and `Lines.eigen` verify both product equations including the binomial normalization. `Block.sum_ne_neg_one` checks the dimension constraints and applies the obstruction. `finite_list` converts any sum-of-squares witness into a Fin-indexed tuple. The empty tuple causes no problem.

The geometric realization of the product data, Lemma `joint`, Lemma `forbidden` and the projective-bundle proof of `bounds` remain external here. No simultaneous compact realization or construction of Weil cohomology is claimed.

## Lemma `bounds` after the transpose identity

`Nilsson/Exchange.lean` further reduces the inputs. The strongest combined statement here is `Nilsson.Exchange.real_character`, using `Nilsson.Proper.proper` and two families of `BoundCase` data, one for each sign. A embeds by f into a characteristic-zero field K where each element has a square root. The generating set s, test family `Joint` and coefficients a,b are as above. The two sums of squares are conclusions of the new argument.

* `Nilsson.Exchange.eigen` constructs a nonzero primitive eigenvector for an exchange matrix with potentially zero second off-diagonal entry. For the equations H^d x=d₁X, H^d y=d₂Y, Cx=qY, Cy=bX, the construction uses (t d₂)x+qy with t²d₁d₂=qb. It requires q≠0 and a separating class killing x and detecting y.
* `Nilsson.Exchange.bound_test` proves that p=cλ² for some test value λ and positive rational c. In the source specialization x=v⊠1, y=1⊠W(u), p=P₊ or P₋ evaluated at a generator. The hypotheses `BoundData` express the two primitive identities and top-degree vanishings on the factors, positive rational volumes, the cycle action Zx=Y, Zy=(p/2^s)X obtained from the graph and transpose formulas, scalar closure in the designated low group, and separation. Taking the top class of the first factor separates x and y. The test condition says that a primitive eigenvalue of this cycle in the allowed dimension range belongs to the test set. Lean computes the Lefschetz coefficients on the product, checks dimensions, constructs the test and recovers p. This includes p=0.
* `Nilsson.Exchange.rational_sos` clears the denominator to express a nonnegative rational as a sum of squares in any ℚ-algebra. `Nilsson.Exchange.bound_sos` takes the test set to be the image of f and pulls the identity back through the embedding.

The projective-bundle geometry, the Chern class calculation, construction of W, the transpose identity at equation `W`, the representation of the graph and the geometric realization of the product data remain external. The sum-of-squares statements themselves are proved given that data.

## Further reduction to bundle data

[Forbidden.md](Forbidden.md) describes the subsequent proof of Lemma `forbidden` from projective-bundle and hard Lefschetz data. `Nilsson.Exchange.real_character_from_bundles` in `Nilsson/Geometric.lean` takes `Proper.RealizedJoint` for each finite list. It proves the needed eigenvalue exclusion and then applies the graph/transpose and real-character steps above.

## Lemma `joint` and the final character theorem

The further module [Nilsson/JointTests.lean](Nilsson/JointTests.lean) covers `real.tex` lines 95–112. Names below are in `Nilsson.Tests`.

* `Space K` is a commutative computational ring receiving K with a polarization L, vector u, integers N,d, and an additive subgroup of cycles containing L^d and its rational multiples. `Ready` means d<N<2d, u≠0 and L^(d+1)u=0. A test for y means there exists an eligible C with Cu=yL^d u.
* `System` starts with some ready space and has binary products of ready spaces. `Product` requires two ring maps agreeing on scalars, additive dimensions and degrees, sum polarization, product vector, Künneth nonvanishing and closure of cycles under exterior products. `Product.ready` proves the primitive relation on this product. `Product.mul` multiplies the tests with the binomial coefficient multiplying the exterior cycle.
* Given a ring homomorphism f from a commutative ℚ-algebra A to K, assume individual tests for the members of a generating set s. `single` derives a test for every element by algebra-generation induction. Sums are formed on the product by multiplying each test by the other factor's test for 1. `joint` realizes every finite family on a single space by finite-set induction, including the empty family.
* **`Nilsson.Tests.character`** assumes f injective, K of characteristic zero with a square root of every element, the preceding generating data and two `Exchange.BoundCase` constructions per generator as above. It requires the projective-line and bundle construction `Proper.RealizedJoint` for positive-length lists already tested on a single ready space. It concludes the existence of one unital ring map A → ℝ. Joint tests, the eigenvalue exclusion, both sums of squares and the character are derived.

A geometric application must realize this product interface, including the commutative model for the operator action when the vector is odd, the auxiliary projective and bundle data, the graph and transpose formulas and the relevant closure of the algebra of test values. The theorem does not construct an isocrystal or identify a real cohomology theory.
