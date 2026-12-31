# Alternating invariants in the finite cycle comparison

For `ranks.tex` in the 2026-12-31 manuscript snapshot, lines 320–376,
this is an alternative proof of the linear algebra in Theorem
`finite`. It strengthens the inputs described in `FiniteCycle.md`
by deriving both exterior sector dimensions directly. The namespace
is `Nilsson.FiniteCycle.Exterior`. Build with
`lake build Nilsson.FiniteCycleInvariant`.

## Main implication

`finite` starts with rational spaces R(t), S(t), finite-dimensional
in each order, a splitting field K of characteristic zero, the two
graded splittings `Graded` with common coefficient sequence p,
p(0)=1, vanishing dimensions v < w, common defect s and B(X) ↔ s=0.
It proves `Difference` for their actual rational dimensions. The
first differing positive t is (v+s)/a+1, the increment there is 1,
and the increment at v/a+1 is the indicator of B(X). Here a=1 in
even degree and a=2 in odd degree. `Graded.series` proves (series)
coefficient by coefficient.

* `FiniteCycleExterior` uses alternating multilinear maps on E
  valued in an arbitrary K-space. `one` and `two` are submodules
  of invariants under all B-preserving linear endomorphisms acting
  simultaneously on every argument. In the two nondegenerate basis
  models these are the full isometry groups.
* `FiniteCycleGram` constructs the Gram determinant as an alternating
  form in each of two tuples, with any supplied coefficient. Its
  value on equal injective basis frames is the coefficient itself.
  `FiniteCycleOrthonormal` proves `Orthonormal.orthogonal`. A single
  sign reversal forces equal support on the two tuples. Permutations
  give equality on the diagonal, and alternating multilinearity
  recovers all values from one diagonal value. Thus the dimension
  is that of the coefficient module when m=n≤dim E and zero otherwise.
* `FiniteCyclePairForm` alternates the product of pairings.
  `FiniteCyclePairSign` factors pair-preserving permutations into
  a permutation of blocks and independent within-block permutations.
  `FiniteCycleDarboux` proves that every surviving term in the
  alternatization on a complete frame is +1. The identity survives,
  giving nonvanishing and a normalized invariant realizing any value.
  `FiniteCycleFrames` uses simultaneous reversal of two axes to
  force complete pairs. `FiniteCycleAlternating` proves
  `Darboux.symplectic` by evaluating one such frame. The dimension is
  that of the coefficient module for even m≤dim E and zero otherwise.
* `FiniteCycleCoefficients` removes the complementary action via
  `jointOneEquiv` and `jointTwoEquiv`. These give linear equivalences
  of simultaneous invariants with isometry invariants valued in
  the complementary fixed subspace. `FiniteCycleSectors` proves
  `even_rank` and `odd_rank` by summing dimensions after base change.
  `FiniteCycleInvariant` combines these results.

The external inputs include the numerical tensor group, monodromy
and isometry identification, the Künneth decomposition with its
Koszul signs and the rational-to-joint-invariant splittings for the
two projector conventions. The coefficient monoid acts on Q(t,i,j)
representing B(t−i) ⊗ B(t−j) or on Q(t,i) representing B(2t−i)
in the odd case. Its fixed dimensions on diagonal or even indices
are given by the same p across the two degrees, using the external
complement comparison. The orthonormal or symplectic basis,
the evenness of v in odd degree, and the geometric interpretation
of the defect are inputs. No dimensions of the moving exterior
invariants, sign-action formulas or invariant vectors are assumed.
