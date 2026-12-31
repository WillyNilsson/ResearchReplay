# Compact realization on a set of tensor words

This extends `Real.md` through Proposition `realize` and Corollary
`open` of `gln-research/hodge/real-isocrystals/real.tex`, lines 460–529
at `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`. All declaration names
below have prefix `Nilsson.Compact`. Build with `lake build Nilsson.RealFixed`.

The main theorem `realize` chooses values for a possibly infinite set
of model tensors and proves uniqueness up to one simultaneous action
of a product of compact factors. Its hypotheses describe the finite
polynomial models, explicit external geometric data and classical inputs.
They do not require a finite or infinite tuple solving the equations.
The unital real character χ on the test algebra is fixed throughout.
One source is `Nilsson.RealBounds.character`.

## What Lean proves

* `RealModel` implements the two rows of the model table as signed
  permutations. `Slot.orthogonal` uses identity, `Slot.symplectic` swaps
  two coordinate halves with the minus sign on the first half.
  `Slot.tensor` combines these on product coordinates. `Slot.square`
  computes the square of the antilinear operator and `Slot.real_form`
  decomposes arbitrary complex vectors into two fixed vectors for even
  words. `Slot.tensor_g` computes the tensor product pairing on pure
  tensors. `Slot.hermitian`, `Slot.norm` and `Slot.positive` give the
  Hermitian identity and strict positivity on nonzero fixed vectors.
* `RealPresentation` proves `Presentation.descend`. The inputs are a
  rational contraction algebra A, its map to the real invariant ring P,
  real spanning, injective rational coordinates and an ℝ-linear
  coefficient map on P agreeing on A. The intended coordinates are
  coefficients after complexification, taking their real parts.
  The proof extends a functional to finitely supported rational
  coordinates, then to real coordinates. Spanning twice proves
  multiplicativity, and spanning proves uniqueness.
* `RealAverage` proves (averaged) in `Reynolds.averaged`. For each
  polynomial f, `Decomposes` supplies the finite Gram expansions of
  the components of the averaged square. Each `Component` has entries
  in A and, for every rational combination, the original scalar
  must be the value of an `AugmentedNorm` witness from `Real.md`.
  The proof applies inverse clearing and positivity there, then
  `quad_nonneg` uses density of rational coordinates to allow all
  real combinations. The invariant character is constructed by descent.
* `RealFinite` uses the real Nullstellensatz in the form `Certificates`
  for arbitrary polynomial constraints. `Reynolds.solve` excludes
  the negative-unit certificate by applying the average and character.
  `Reynolds.finite` gives a simultaneous finite solution. `Reynolds.orbit`
  uses polynomial separation on distinct orbits and the order bounds
  on averages to derive orbit equality from contraction equality.
* `RealCompact` proves `Constraints.simultaneous` for finitely supported
  continuous equations. A norm equation for every tensor detects
  membership in its compact sphere. Using finite solutions, the proof
  constructs defaults, modifies them on the support of a finite
  subsystem, and applies compactness of the product. A zero radius is
  allowed. `isometry` separately proves the compactness step for all
  matching equations in a product of compact factors.
* `RealRealize` combines these implications in `exists_model`,
  `uniqueness` and `realize`. A `Chart` encodes any finite subsystem
  in a polynomial model. A `Restriction` records finite tuple
  projections, equivariance and polynomial separation. All rational
  contractions used by the finite model must occur among the global
  equations. `RealFixed` proves `open_fixed` using the calculated
  positivity, given a model difference in the fixed space and a
  contraction computing the self-pairing before and after transfer.

## Remaining inputs

The invariant theory and geometry still require a construction of
these models for each finite list. External steps include the
orthogonal and symplectic first fundamental theorems, density of
the compact groups, polynomial identities in the standard bases,
the interpretation of multiplication and loop cancellation for
contractions, and the geometric data for the rational Gram witnesses.
Haar averaging and decomposition via the equivariant positive
square root, real Nullstellensatz certificates and polynomial
approximation on two compact orbits are inputs. The infinite step
uses compactness, continuity and compatibility of the model charts
with the actual tensor coordinates. There is no construction yet
of the full cohomology theory in Theorem `main`.

Each module audits its main declarations, including `realize` and
`open_fixed`. The expected axiom list is `propext`, `Classical.choice`,
`Quot.sound`.
