# Effective realizations for mixed abelian products

The source is Willy Nilsson, *Hodge coniveau and Chow motives of
mixed abelian products*, `mixed.tex`, lines 196–345 of the 2026-12-31
research snapshot. This is separate from the pinned `real.tex`.
All names below have prefix `Nilsson.Effective`.

```sh
lake build Nilsson.EffectiveConiveau Nilsson.EffectiveSums Nilsson.EffectiveMinimal
```

## From extreme Hodge lines to actual split linear maps

* `EffectiveWedge` constructs the two actual nonzero exterior wedges
  of an adapted standard basis and its opposite component using
  the dual action with the two eigenvalues interchanged. The tensor
  construction preserves both lines and adds their degrees.
  `EffectiveMinimal` implements degree j for the symplectic choice
  and min(j,n−j) for the special linear choice, with arbitrary finite
  lists of repeated fundamental factors. `Lines.minimal` proves
  minimality and the existence of vectors of both extreme bidegrees
  at equality. Its external representation inputs are a Cartan
  summand containing the two tensors of extreme vectors, faithful
  transport there up to a common central shift, and effectivity and
  purity in the ambient tensor degree. The highest-weight and
  longest-Weyl-element identifications remain external.
* `translated` is the interval argument at the end of Lemma `minimal`.
  Once the two extreme exponents are known up to a common translation,
  bounding them by the tensor degree forces minimality and forces the
  translation to vanish at equality.
* Proposition `ef` is formalized in `EffectiveHom`, `EffectiveSummand`,
  `EffectiveCentral`, `EffectiveEmbedding` and `EffectiveSums`.
  The main theorem `ef` uses separate rational and scalar-extended
  representations. `Normal.stable` and `Normal.trivial` make the space
  of derived intertwiners stable under conjugation by the ambient
  group and prove the derived action is trivial. On scalar extension
  `effective_hom` uses a family of simple derived submodules spanning
  the tensor source. For each nonzero restriction one needs its two
  extreme vectors of bidegrees (d,0) and (0,d). Irreducibility gives
  injectivity on that summand. Applying a homogeneous map of bidegree
  (a,b) to both vectors proves a,b ≥ 0 using only target effectivity.
* The remaining inputs of `ef` are a matching nonzero intertwiner
  over the larger field, scalar extension on intertwiners preserving
  zero and surjective, rational target simplicity, semisimplicity of
  the tensor with the Hom space, and two geometric source maps.
  The first is a split realization of the minimal tensor source.
  The second is the external CM realization theorem applied after
  proving effectivity and trivial derived action. `realize` proves
  surjectivity of actual tensor evaluation, `split` constructs an
  equivariant section via a stable complement, and `Summand.tensor`
  and composition give a split inclusion in the product source.
  `direct_sum` combines these given an equivariant decomposition.
  The scalar-extension identifications, minimal derived occurrence,
  CM input, Künneth interpretations and geometric cohomology objects
  remain to be supplied.

## Character lengths and the exact criterion

* `EffectiveCost` defines `length` by the infimum of word lengths
  in an additive character group. A generated character has a shortest
  word. `Diagram` records a family of factors with input and output
  counts, a neutral character or a letter in Ω of odd total valence,
  and a factorization of the restricted map through the intermediate
  tensor power after applying each individual factor. `Diagram.monotone`
  proves outputs ≥ inputs from minimality and nonvanishing.
  `Diagram.word` writes the total character as a word of length at
  most a−d. `of_span` extracts a nonzero homogeneous diagram from
  a nonzero linear projection of a map in their span.
* `EffectiveCriterion` proves `cost`. `EffectiveMinimum` gives
  `Constituent.common` for the whole scalar-conjugation orbit and
  `Constituent.criterion` for every integral twist r. Realizability
  is equivalent to w−2r ≥ d+ℓ. Inputs are the minimality of d,
  the orbit with permutations preserving Ω, a detected ambient map
  and extraction of such a map from any realization in some tensor
  degree a ≤ w−2r. The converse uses a tensor-closed supply containing
  the unit, Ω in degree one and the Tate class in degree two, and
  geometric descent and evaluation from a matching supply of all
  orbit characters. The proof derives parity from the action at −1
  and constructs the nonnegative Tate correction. `minimum` takes
  the minimum over a finite nonempty family of simple constituents,
  assuming lifting and splitting give the componentwise criterion.
  The invariant theory producing the diagrams, the Galois orbit,
  decomposition of cohomology into tensor sources and the descent
  and lifting inputs are external.

## Elliptic generators and sharpness

* `EffectiveLength` proves `elliptic_length` for all integer vectors
  with the signed unit letters, including the empty index type.
  `EffectiveSigns` uses distinct sign characters on a finite group
  written additively. `Signs.mean_square` and `Signs.independent`
  prove orthogonality and linear independence even with dependent
  square classes. `Signs.determinant` in `EffectiveDetection` deduces
  that an integral character of unit absolute exponent on all
  conjugates is a single signed letter.
* `EffectiveLevel` proves `Signs.fourier_bound` for nonempty labels.
  The exact level is d plus the maximum absolute signed sum, at least
  d+ℓ/√N. The geometric inputs on the target circle projectors are
  generation by homogeneous evaluation images with shift bounded by d
  and an injective shifted occurrence of both extremes for each
  conjugate. `EffectiveSharp` proves the exact transform
  `Bent.transform` on B × B∨ for any finite binary vector space, using
  the sign of evaluation. `Bent.powers` gives N = 4^a, length 4^a and
  level 2^a. This proof includes the independent common sign and uses
  finite dual orthogonality from `Nilsson.BinarySpectrum`.
* `EffectivePatterns` proves `Signs.patterns` by summing a product
  expansion. If no nonempty product of the sign characters is trivial,
  all sign patterns occur. With a common conjugation reversing every
  sign, a nonempty relation has even size at least four.
  `EffectiveRelation` proves `Signs.discrepancy` for any dependent
  list and every multiplicity m. Any nonempty relation suffices.
  Choosing one minus sign on its support attains the largest exponent
  at the identity. The Hodge inequality allows exactly m factors and
  the restricted length inequality allows none. `Signs.detects_iff`
  gives the exact equivalence with independence at the level of these
  numerical tests. In `EffectiveConiveau`, `Signs.fields` and
  `Signs.dependent` apply both tests to simple constituents with the
  stated representation data.
* The correspondence between relations and square classes, construction
  of the elliptic curves and their Chow and Hodge summands, and the
  existence of constituents with the prescribed characters still
  require the geometric arguments. The gap and sharpness calculations
  are unconditional on the specified character models.

The modules include 42 declaration audits, repeated through the three
aggregate imports. Only `propext`, `Classical.choice` and `Quot.sound`
occur in the reported dependencies.
