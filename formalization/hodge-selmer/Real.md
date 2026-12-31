# A common real character and the norms of augmented tensors

Source is `gln-research/hodge/real-isocrystals/real.tex` at
`2da74a88ff8fc46bc67cbf6aa111aa5d31206035`, especially lines 239–459.
This series starts from the product and cyclic obstruction results in
`Character.md`. The top declaration is `Nilsson.RealDet.character_norm`.
It produces a single unital real character for the entire test algebra
and proves simultaneously that every norm with the given geometric and
coordinate data is a sum of squares in that algebra and nonnegative
under the character. The proof does not require the character to be
injective. The results are conditional algebraic implications toward
Theorem `main`.

## From primitive tests to a real character

Names in this part have prefix `Nilsson.RealBounds`. The coefficient
field K has characteristic zero. The eigenvalue arguments also use
`∀ r : K, ∃ t, t*t = r`. Ring multiplication in the geometric interfaces
models actions of even classes. The pairings on vectors are independent
bilinear maps. One can use the even ring together with a square-zero
odd module for such actions. In particular there is no assumption that
the ordinary product of arbitrary odd classes in cohomology commutes.

* `RealChern` proves `Twist.action` and `Twist.kill` from the unsigned
  splitting-principle formula for twisting, prescribed Chern classes
  in degrees 0 and d with the others zero, the test equation, primitivity
  and the relation on projective space. With s = d+l the resulting
  coefficient in (bd) is (s+1) choose(s,d) a^d + α(l+1)y. Signed α
  covers both bundles.
* `RealLift` proves `Projective.primitive`, `detect` and `pair_W` at (W).
  Inputs are the projective relation, closure under base Chern actions,
  leading pushforward, balance of the even actions and projection formula.
  `RealTranspose` proves `Lines.F_v` and `Lines.transpose_pair` from the
  projective-line relations, pullback, normalized fiber integration
  and adjunction. This computes the transpose on W(u) against every
  test vector, including the factor 2^(-s).
* `RealGraph` proves `Graph.graph_action`, `Graph.transpose_action` and
  `Product.boundData`. The inputs on Z are its bidegree support on both
  summands, balance of its action, and the graph trace identity for
  arbitrary f and g. Poincaré separation and point-class pairings on
  these degrees yield both special columns. Top-degree relations and
  positive rational volumes then give the separation and normalization
  for the two-by-two calculation in `Exchange`.
* `RealCharacter` constructs `testAlgebra G` using the set of individual
  ready test values of a system `G : Tests.System K`, proving closure by products
  and identifying the generated algebra in `adjoin_values`.
  `Registration` requires the resulting product object, cycle and
  low inputs to be available in the system before solving an
  eigen-equation. `Case` collects the preceding geometric data and
  registration. Lemma `bounds` gives both sum-of-squares statements
  from two such cases. Proposition `choice` is `character`. It uses
  both cases with α positive for each test, together with a
  `Proper.RealizedJoint` for every nonempty finite list of tests already
  on a single ready object. Lemma `joint`, the cyclic obstruction and
  the construction of the real character then apply.

The existence of a system realizing these data for varieties, including
the requisite auxiliary bundles, ample classes, projectors, projective
pushforwards, graph classes and cyclic product geometry, remains external.

## High classes, tensor products and inverses

* `RealHigh` proves Lemma `high` in `High.square_sum` and `high_zero`.
  In degree 2i > 0, N = 2i+e, `High` records the low primitive lift,
  its pairing q with the high class, the volume and top relations,
  the auxiliary product with 2i lines and projective e-space, nonzero
  top point and registration of the product cycle after one extra line.
  `High.eigenvalue` constructs the test and computes its square.
  Stabilization includes e = 0. In degree zero the low class is scalar,
  and rational trace of the high class and rational positive volume
  suffice. The positive-degree pairing can lie anywhere in K.
* `RealTensor` uses `Nilsson.RealTensor.Pair.tensor` on actual tensor
  products of `Block`s. Given a Künneth map, the actions of both even
  polarizations and the product integration rule on pure tensors, the
  proof propagates the multinomial factor and the sign of (g) through
  tensoring. `Block.algebraic_square` is Lemma `algsquare` for any such
  block. `Block.Algebraic` supplies even total low degree and either
  the degree-zero trace data or the auxiliary geometric data of Lemma
  `high` for primitive preimages. The proof constructs a normalized
  preimage and computes the pairing.
* The remaining names have prefix `Nilsson.RealDet`. `RealStrings`
  addresses Lemma `strings` in the formal homogeneous string bases.
  `String.Primitive` uses evaluation at −L and the binomial equations
  for the coefficients of L^(a+j+1+t) v z^(l−t), 0 ≤ t < j, with
  a = n−r. `String.coordinates` uses a linear retraction to ℚ and
  uniqueness. `String.coefficient_zero` computes c₀ = choose(a+l,l).
  `Lifts.strings` gives all nonzero rational column ratios. Inputs
  include invertibility of the ordinary and modified maps and the
  basis, a unique solution of the displayed primitive equations, and
  the column formula for the z^l coefficient. The basis decomposition
  and these coordinate descriptions of the geometric maps are external.
* `RealDeterminant` computes the double signed sum on all words in
  `determinantTensor_apply`. `cleared_eq` in
  `RealCofactor` replaces one factor by u ⊗ w, summing
  over all possible positions and dividing by the original factorial.
  Multilinearity and Cramer's rule give w(M₀⁻¹u) times the determinant
  tensor. `RealVolume` proves (volume) in `square_eq` and
  `volume_positive`. This calculation allows alternating forms.
* `RealCuts` proves `polynomial_eq`, `enlarged_polynomial` and
  `StringBases.positive`. There can be arbitrarily many cuts with
  unrelated finite dimensions, including repeats. Each extra pair of
  legs is optional, so unused cuts are padded by determinant tensors.
  The inverse-free polynomial equals Δ times the contraction. Its
  squared norm equals the original squared norm times a positive
  rational computed from the string bases.
* `RealClearing` proves Proposition `clearing` for those cut expressions
  in `clearing` and `scalar_mem`. `WordData` specifies the enlarged block
  with its ordinary product form, an additive subgroup of algebraic
  tensors and the geometric realization data for those tensors.
  The polynomial expression must belong to this subgroup. The scalar
  statement also uses the determinant tensor in the subgroup, then
  polarizes with the padded unit. `norm` gives (norm) for any character.
  `RealPositive` combines these results in `augmented_square` and
  `character_norm`. Witnesses may vary after the character is fixed.

The input begins with cut tensors. Passing from arbitrary syntax to
these cuts, algebraicity of the polynomial construction via geometric
tensor operations and the initial high-slot identifications remain to
be instantiated. This checkpoint ends at (norm), before simultaneous
compact realization and the construction of the cohomology theory.

## Replay

From the project directory run `lake build Nilsson.RealPositive`.
Every module includes axiom audits of its main declarations. A second
`lake env lean --stdin` check importing `Nilsson.RealPositive` and
issuing the same 34 audits reported only `propext`, `Classical.choice`
and `Quot.sound`.
