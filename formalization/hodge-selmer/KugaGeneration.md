# Tensor generation from two slots and the trace projector

**Main declarations** are `Nilsson.Kuga.one` and `Nilsson.Kuga.one_conjugate`. Build with `lake build Nilsson.KugaConjugate`. The source is `thm:one` in [four-factors/applications.tex](https://github.com/WillyNilsson/ResearchReplay/blob/32e9b0d55338393f21e27ab25af60902a5606a34/gln-research/hodge/four-factors/applications.tex#L85-L157). This is a conditional all-length tensor generation result, including the passage from a stabilizer to expressions. See also [the earlier stabilizer review](KugaReview.md), [the circle calculation](KugaCircles.md), and [tensor recognition](Recognition.md).

## Conclusion and inputs

Let k be a characteristic-zero ground field, K an algebraically closed extension, and E an ordered extension of k. Use a finite-dimensional quadratic space T over K with injective polar map and its full Clifford algebra W. Choose a K-basis b of W identifying the rational model with k-coordinate vectors. A tensor of length n over k is a coordinate array with entries indexed by words of length n in the basis indices. Its extension to K is obtained entrywise. The geometric actions are computed in this same basis.

In every length n, the equivalence says that a tensor over k is fixed by all the specified left spin circles exactly when it is a finite expression over k in the following collection.

1. All length-two k-tensors fixed by these circles.
2. One length-four k-tensor π giving the polarized Clifford trace projector in these coordinates.

The two constructors of `Source` are the entire list. Operations in `Recognition.Expression` are scalar unit, zero, addition, scalar multiplication, slot permutation, appending one member of the collection and contracting the last slots against one member using the rational pairing G. These operations give a concrete meaning to generation in the conclusion.

The hypotheses are as follows.

* `OrthogonalInput` on T requires a nonempty family of normalized planes, a perfect pairing D on W invariant under each complex structure, adjoint orthogonal idempotent pairs, and the block description of the polynomial closure of the group of ordinary rotations. [The circle calculation](KugaCircles.md) spells out the conditions.
* `ProjectorCoordinates` requires exactly that π has scalar extension equal to the coordinate vector of `fourth Q hn D`. This is a rational-model condition on the one projector.
* `Coform` requires a two-slot tensor from the collection whose coefficient matrix is inverse to G. `Metric` asks for a matrix J over E fixing the collection and a factorization GJ = CᵀC with C left-invertible.
* `one` uses `PairsDefined`, saying that the invariant pairs over K are spanned by scalar extensions of invariant pairs over k. In `one_conjugate` this is proved using two field hypotheses. The elements of K fixed by all k-automorphisms come from k, and the family of spin matrices in b is closed under entrywise k-automorphisms. No finiteness of the field extension or of the family is required.

## Proof chain

* `Recognition.pair_iff` and `Recognition.four_iff` transport tensor congruences to matrices on words in the tensor-product basis. `poly_power` proves that these word representations have polynomial matrix coefficients in every length.
* `Recognition.scalar_descent` chooses a vector of minimal nonzero support within a prescribed support, normalizes one coordinate to 1 and subtracts each conjugate. A nonzero difference would have smaller support. Induction now expresses the entire invariant subspace as a span of rational vectors. `fixed_descent` applies this argument to all the matrix tensor powers, and `pairs_defined` uses degree two.
* `rational_stabilizer` and `geometric_fix` send any geometric solution of the equations for the given collection to an element passing both tests in `test_recognition`. They deduce the required fixation of every invariant word. `Recognition.tensor_recognition` then produces finite expressions over the ground field. `collection_fixed` gives the reverse direction, including fixation of the four-slot tensor under every spin circle.

## Remaining handwritten work

To instantiate the theorem for a polarizable rational Hodge structure of K3 type one needs a rational model of W with its perfect polarization, the rational projector identification in that model, the Hodge metric and its Gram factorization, and the conjugate-circle or pair-descent data. The orthogonal group identification is the Zarhin and Hodge-group part of the application. In particular a full conjugate family, or an equivalent justified descent argument, matters when choosing the circles. One must identify the invariant tensors with Hodge tensors and explain the Tate twists and exterior realizations on powers of the abelian variety. The statements about algebraic cycles also require the geometric facts about divisors and the operations preserving algebraicity. Lean does not assert algebraicity of π, the Hodge conjecture or the existence of the surface correspondence.

