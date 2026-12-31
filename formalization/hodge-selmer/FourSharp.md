# Sharp tensor lengths and determinant tests

In the 2026-12-31 `four-factors` sources at
`32e9b0d55338393f21e27ab25af60902a5606a34`, these results cover
the linear obstructions and optimization in `sharp.tex`,
`finitepart.tex`, `individual.tex`, `splitonly.tex`, `sharpfields.tex` and `lattice.tex`. They use namespace
`Nilsson.FourSharp`. Build with
`lake build Nilsson.FourSharpList Nilsson.FourSharpMain Nilsson.FourSharpMultiplicity Nilsson.FourSharpOuter Nilsson.FourSharpReach Nilsson.FourSharpInflation Nilsson.FourSharpDescent`.

## The unitary obstruction, Proposition unbalanced

* `FourSharpTensor` models a finite joint auxiliary product over the
  splitting field in coordinates. `Generated.support` is proved by
  induction through sums, scalings, products, permutations, inverse
  and direct pairings, and actual contractions summing over two
  indices. If inputs have all nonzero coordinates in an additive
  subgroup of the weight group and P,D are supported in weight
  zero, this remains true of every generated tensor. Complex linear
  combinations are allowed, strengthening a rational obstruction.
* `FourSharpCircle` assigns each degree-one basis vector a trivial,
  standard or dual label. `shift` proves the forced circle shift
  in denominator-cleared form. `Labels.active` records the resulting
  circle action on each marked vector. A tested component has
  total circle exponent zero and equal signed multiplicities at every
  marked index, as required by the diagonal differences Ejj−Ekk.
  `Labels.balance` proves that its weight is d times an integer c
  and that the trivial-slot exponent equals −c times the sum of
  the signature signs. Thus a nonzero weight requires length at
  least d+|p−q| by `Labels.length`.
* `FourSharpLower` proves `Labels.unbalanced` for any generated
  target with a single nonzero coefficient at nonzero weight.
  `line` is the explicit signed sum over all permutations of the
  standard frame, tensored with a prescribed CM monomial.
  `Labels.determinant_bound` proves the obstruction on this line.
  `FourSharpExact` gives `Labels.exact_length` for the enlarged
  class of all inputs satisfying the diagonal and circle tests.
  Here the standard basis uses each index once, CM slots are
  unmarked with exponent −1, and their number equals p−q≥0.
  This cost is 2p.

## Finite powers and individual tests

* `FourSharpFinite` proves `exterior_weight` by counting basis
  vectors of each sign in an injective tuple. `Labels.omit_test`
  proves that when |p−q| exceeds the exterior capacity all invariant
  components have weight zero. `Labels.finite_cost` combines this
  with the sharp signature bound at capacity m(g−d).
* `FourSharpCup` proves `project_cup` and `Labels.polarized`.
  A weight-zero polarization power preserves the obstruction after
  multiplication and antisymmetrization, given injectivity on skew
  tensors from hard Lefschetz. All coefficients of the permutation
  sum are allowed. The unpolarized input needs a nonzero coefficient
  of nonzero weight and the alternating symmetry.
* `FourSharpExact` proves `finite_max` and `over_powers` as actual
  greatest-element statements. At fixed g≥4, m≥1 and 2≤j≤mg−2
  the maximum 2p over signatures with 2≤q≤p, p+q≤g, enough CM slots,
  p≤j and p+j≤mg is exactly
  2 min(j,mg−j,⌊(m(g−2)+2)/(m+1)⌋). The maximum over m and j
  is max(4,2g−6). The proofs construct attaining parameters.
* `FourSharpReflection` proves `Reflection.bound` for the
  orthogonal lower bound in Theorem individual. Every tensor of
  length less than d invariant under all double reflections is
  invariant under each single reflection. The argument allows
  repeated indices, arbitrary multiplicity spaces and trivial labels.
  The same induction through the tensor operations excludes a target
  moved by the tested reflection.

These are representation and tensor results. The geometric inputs
include existence of the Hodge structures in the asserted dimensions,
very general monodromy, width and type classifications for every
finite auxiliary product, diagonalization of the Lie and circle
actions, compatibility of the polarization, rational descent and the
construction of the geometric tensor with the indicated coefficient.
The two numerical optimizations just above concern the indicated
family of obstructions. The conditional implications below include
the stabilizer and tensor recognition inputs for the upper bounds.

## Standard inputs, Theorem field

`FourSharpField` proves `Standard.necessary` over a Galois ambient
extension, allowing an infinite one. A rational ordinary tensor is
tested at one unbalanced place of signature difference d−2, and
its nonzero weights can be transported there by conjugacy.
`Standard.ordinary_fixed` gives weight zero at every place for
lengths at most four, including d=4. Each other input is supported
on the slots of one eigenspace and neutral slots. The external
representation classification gives `Blocks`, equivariant labels on
the eigenspaces, the basis size of every marked block, and neutrality
of every inactive block. If the generated family reaches any nonzero
marked coefficient, an input of exact rank d over a field containing
E must occur. `Standard.field_le` proves the containment from
equivariance using the Galois correspondence and normality of both
intermediate fields. Existence of the signature examples, width,
transport of nonzero projections and the passage to the geometric
hypotheses are external. The extension of Hermitian forms and the
availability of the Hodge coordinate maps in the converse are
external.

## Arbitrary determinant lists, Theorem lattice

The names here have prefix `Nilsson.FourSharp.Lattice`.
`FourSharpLattice` takes one coordinate for each conjugate pair
I, so X is the free lattice I → ℤ. Signed coordinates indexed by
I × Bool have opposite entries at conjugate embeddings. `norm_sum`
identifies the sum of absolute values over all embeddings with twice
the lattice norm. A `Data` index j specifies a list entry and an
embedding of its field. The orbit relation `same j` is required to
commute with simultaneous conjugation. `Data.Y` is the integral
additive subgroup generated by all invariant vectors m with
d‖m‖≤rank(j).

* `FourSharpSupport` gives `Data.necessary` for actual tensor
  expressions, independently of any choice of characters of finite
  abelian groups. Each degree-one label has coordinates of absolute
  value at most one. For each nonzero coefficient of an ordinary
  input, d divides every total coordinate and length ≤r<d. A split
  determinant has weight d times the signed difference of
  nonnegative multiplicities fixed under the relevant stabilizer
  and of total dimension at most its rank. These are precisely the
  weight constraints needed in `Data.Inputs`. Generated tensors,
  with neutral pairings, then have all coefficients in dY. Reaching
  a weight d times each basis element forces Y=X by cancellation
  in the integral lattice. The method retains every finite-index
  obstruction.
* `FourSharpMonomial` proves `Data.build_iff` and `Data.lattice`.
  Here `Build` records monomials in determinant lines, constructed
  by allowed split inputs padded by an exact number of rank-two
  planes, neutral pairs, products and contraction of dual lines.
  For even d and even listed ranks a monomial is constructible
  exactly when its signed difference belongs to Y. This gives
  the equivalence with Y=X for all individual lines.
* `FourSharpOrbit` proves unique extension of multiplicities at
  one embedding to equivariant multiplicities on all embedding
  pairs under a transitive group action and proves the common size.
  `FourSharpLines` and `FourSharpProjection` prove the underlying
  coordinate identities for a determinant of any size. Projection
  to two specified blocks gives exactly the tensor product of
  volumes, and the total contraction with the opposite volume in
  dual bases is the factorial, nonzero in characteristic zero.
* `FourSharpPairSum` proves `pair_kernel` and `pair_index` for
  every finite set of at least three indices, including four in
  the example. All pair sums generate exactly the even coordinate
  sum subgroup and its index is two.

The weight constraints for arbitrary Hodge inputs, the construction
of varieties and split forms from orbit idempotents, availability
of the coordinate projections and dual bases by Hodge operations,
and rational descent are external. The monomial construction and the
coordinate identities give the algebraic steps of sufficiency.
There is no assertion that the geometric prerequisites hold in Lean.

## Large normal closures, Corollary gallist

`FourSharpNormal` proves that a normal subgroup with a nonzero fixed
vector in a faithful transitive monomial representation with
independent axis scalings is trivial. `FourSharpInduced` constructs
the representation on any chosen basis from the stabilizer
character and coset representatives, proving the cocycle and
composition law. `FourSharpCubic` proves faithfulness from the
quadratic sign and independent cubic character data in `Cubic`,
proves that complex conjugation acts by −1, and verifies all the
monomial hypotheses. `FourSharpCofinal` maps the signed lattice to
the representation using the odd orbit and finds a generator
with nonzero image. `FourSharpList` proves `Data.normal_closure`.
If Y is full, some list entry has rank at least d and its normal
subgroup image is trivial. The subgroup images are required to
have orbits refining the stabilizer orbits defining Y. The converse
for fields acting trivially on the entire embedding set is
`Data.sufficient`. The construction of the cubic extensions,
ramification and disjointness, the character data of the
permutation kernel and the field-theoretic interpretation of these
normal subgroup images are external.

## Theorem splitonly

`FourSharpSplit` proves `Split.splitonly` and `Split.all_powers`
in an abstract group action. Work inside the full Lefschetz group L.
Write C for its identity component and H for the Hodge group.
Each auxiliary product supplies a restriction map to L whose image
contains C. Length two has imposed the joint Lefschetz group. The
remaining finite determinant list imposes kernels of characters
on this group, and tensor recognition is an explicit hypothesis
identifying their fixed tensors with generation.

Every such list fixes the derived subgroup [C,C] in the required
sense, since the joint commutator maps onto a subgroup containing
[C,C] and lies in all character kernels. For one selected auxiliary
product the inputs are the classical determinant description of
[C,C], factorization of the split determinants into the original
and CM characters, and the ability to match all CM characters by
a joint Hodge element. `Split.Companions.adjust` obtains the
factorization through H and [C,C]. This proves the equivalence
with being fixed by [C,C], with a single selected list for every
passing tensor. Under H ≤ C, perfectness of [C,C] and pointwise
detection of H by its tensors, generation of all Hodge tensors is
equivalent to [H,H] = [C,C]. Construction of these groups, lists,
CM companions and recognition are external.

## Conditional individual and dimension-wide formulas

`FourSharpProfile` models a group L acting on targets T. A
`Profile` contains a Hodge subgroup H, an H-fixed target family,
the positive-even-length generation predicate, even test costs and
test transformations. Its inputs are the length-two criterion,
recognition at each higher even cutoff, and the normalization
statement that the stabilizer acts through the subgroup generated
by H and residual tests above the cutoff. The joint-product
hypothesis gives a coordinate realization of a proposed expression
for each test transformation. Its view of a tensor detects the
action through either the scalar weights or the reflection above,
and its projected expression uses the stated input length bound.
`Realized.lower` derives the lower bound for moved tensors from
these data. `Profile.sufficient` proves the matching upper criterion
by induction on the subgroup generated by residual transformations.

`FourSharpIndividual` proves `Profile.individual` for the target
family and `Profile.all_powers` when every listed test has an element
outside H and the family detects H. The result is a least positive
even cutoff. It equals two for the full centralizer invariants and
otherwise the maximum of four and the costs of the tests moving
some target. These are the implications of Theorem and Corollary
`individual` assuming the stated representation reductions.

`FourSharpBounds` proves the upper estimates for each profile
under the dimension and signature alternatives. A test moving
the family has even cost ≤g or arises from p≥q≥2, p+q≤g and
cost 2p. At full size the uniform branch requires balance.
For m copies the second branch instead supplies a moved injective
exterior monomial with the two weight constraints and at most
m(g−p−q) available basis vectors of each trivial-slot sign.
The bounds by 2j and, in the upper half, 2(mg−j) are inputs from
the class itself and hard Lefschetz.

`FourSharpMain` assembles `sharp` and `finite` as greatest-element
statements for the least cutoffs of a family of such profiles. The
lower input `Example` requires an object for every feasible (p,2)
signature on which any proposed generation yields a realization
`Persists`. This includes the projected expression itself, a skew
tensor with a nonzero marked coefficient, the neutral polarization
power, and cup-product injectivity on skew tensors. `Persists.lower`
derives the obstruction 2p. The proofs choose attaining parameters
for g≥4 and for g≥4, m≥1, 2≤j≤mg−2 respectively. The actual
geometric profiles, normalizations and examples must still be
constructed outside this formalization.

## Further reductions of the representation inputs

* `FourSharpMultiplicity` takes the degree-one constituents with
  their dimensions, paired multiplicities, supports and product
  lower bound on a shared constituent. It proves that an ideal
  of size greater than g/2 occurs with multiplicity one in each
  paired part, is unique among such ideals and is fixed by every
  permutation preserving the dimensions. `FourSharpScalar` proves
  `full_group` in the full-size linear case. If the determinant
  kernel is contained and the diagonal circle has p>q, then the
  determinant is surjective by taking roots over the algebraically
  closed field, and the subgroup is the entire ambient group.
  `Constituents.linear` derives the signature alternative used
  in `Profile.sharp_upper` for a listed linear test.
* `FourSharpOuter` proves the outer-action calculation in Theorem
  individual in an orthonormal basis. Commuting with every coordinate
  rotation forces a matrix to be scalar in dimension at least
  three. `Reflection.outer` shows that in even dimension a
  determinant −1 orthogonal matrix cannot act on these generators
  by conjugation by a special orthogonal matrix.
* `FourSharpSlots` derives the determinant charge and the rank bound
  from whole labelled blocks and their transport by stabilizer
  permutations. `Lattice.Data.test` applies this raw input criterion
  to a tensor expression, requiring neither the total determinant
  weight nor the multiplicity bound as a separate hypothesis.
  `FourSharpLayout` constructs slots of the required sizes and orbits.
  `FourSharpReach` proves `Lattice.Data.spectrum`. In the enlarged
  calculus allowing all raw inputs on the embedding labels and one
  trivial letter, a nonzero component of weight dm is attainable
  exactly when m belongs to the integral lattice Y. The construction
  permits arbitrary neutral pairings and even ranks d>r. It concerns
  attainable weights in the enlarged calculus, without claiming
  that the realizing input tensors are themselves geometric.

## Multiplicity centralizers and field descent

* `FourSharpCentralizer` proves that every linear automorphism
  commuting with the elementary matrix operations on the
  multiplicity spaces acts uniformly on all copies of each
  irreducible. `Centralizer.Comm.uniform` gives unique block actions
  for arbitrary nonempty multiplicities. `FourSharpPolarization`
  proves `Centralizer.Pairing.centralizer`, identifying the
  polarization-preserving centralizer by the pairings on the
  irreducible blocks. This assumes the factorization of the
  polarization into pairings on the types and on multiplicities.
* `FourSharpInflation` proves `Centralizer.Pairing.lift` for the
  determinant-one case in Theorem splitonly. The old copies embed
  into the larger family. A nonzero entry of the new multiplicity
  pairing either joins two new types or pairs types with the same
  underlying old pairing. Every automorphism of the old
  representation commuting with multiplicity matrices, preserving
  the form and having determinant one on each common block lifts
  with all three properties. The lift uses the identity on new
  types and commutes with the restriction to old copies.
* `FourSharpDescent` proves `Standard.descend` for the sufficient
  direction of Theorem field at a fixed pair (E,d). Every embedding
  extends to the larger field in the common normal ambient
  extension. Given the scalar-extension spanning family of
  determinant lines and generated coordinate projections along a
  nonzero extending eigenvector, multilinearity recovers the
  original lines. `Standard.descend_submodule` descends containment
  to the ground field by a linear functional taking 1 to 1.
