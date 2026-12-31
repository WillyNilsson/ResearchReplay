# Finite cycle ranks and growth

This series addresses the first part of `ranks.tex`, lines 57–395
of the 2026-12-31 research snapshot. Names have prefix
`Nilsson.FiniteCycle`. Build from the project directory with
`lake build Nilsson.FiniteCycleMain`.

## Theorem finite and Corollary geom

`finite` compares two admissible degrees with v < w, the same defect s
and the same divisor a. It proves all three assertions in `Difference`.
The first differing positive index is (v+s)/a+1, the larger rank is
exactly one greater there, and at v/a+1 the increment is the indicator
of B(X). `Difference.test` also gives the strict inequality equivalence
and the natural-number subtraction formula. The geometric inputs for
this implication include the two-slot equivalence B(X) ↔ s = 0 and
`Section` for each of the two rank sequences, with common complementary
dimensions p and p(0) = 1.

* `FiniteCycleCoordinates` proves that permutations act transitively
  on subsets of a given cardinality. Evaluation on one coordinate of
  a single surviving orbit gives a linear equivalence with the
  coefficient space when its values are attainable.
* `FiniteCycleOrthogonal` proves `Orthogonal.orientation` and
  `Orthogonal.dim` for a sector of exterior degrees m,n. Its inputs
  are faithful coordinates indexed by pairs of subsets, degree
  support, invariance under double reflections, signed permutation
  invariance on the diagonal, and availability of the invariant
  induced by the form with arbitrary coefficient. Double reflections
  force equal or complementary subsets. A single-axis reflection
  excludes the latter, as does m+n different from the dimension.
  Only the equal-degree diagonal within the dimension bound survives.
* `FiniteCycleSymplectic` proves `Symplectic.complete` and
  `Symplectic.dim`. Simultaneous reversal on a symplectic pair
  forces complete pairs. The other inputs are faithful coordinates
  with degree support, permutation invariance on complete pairs
  and availability of the invariant from the bivector powers.
  The sector has coefficient-space dimension exactly in even degree
  at most twice the number of pairs and is zero otherwise.
* `FiniteCycleCutoff` computes the rank of the rational projected
  numerical space by the given decomposition after extending scalars
  to a characteristic-zero field. `FiniteCycleRanks` proves
  `EvenData.rank` and `OddData.rank`, summing over the two independent
  alternating groups or the single geometrically symmetric group,
  respectively. A surviving diagonal has coefficient dimension
  p(t−i) in the first case and p(t−i/2) in the second.
* `FiniteCycleComparison` proves (series) coefficient by coefficient
  in `Section.series`. For even r, I indexes the orthogonal basis
  of size v+s and the reflection acts. For odd r it indexes
  (v+s)/2 symplectic pairs, with v even. The proof compares the
  first omitted term of the respective truncated sums. `geometric`
  proves the increment in Corollary `geom` from s ≤ u, v > 3u,
  w > 2(v+1) and the complement support bound t−i,t−j ≤ u
  wherever its coefficient space is nonzero.
* `FiniteCycleUniversal` proves `Family.universal` by simultaneous
  induction on dimension in any class closed under the sections.
  `Family.Strict` quantifies over large degrees with the indicated
  strict Betti inequality and requires no knowledge of B on either
  section. The hypotheses are B in dimensions zero and one, dimension
  drop, unbounded vanishing ranks and the geometric data for the
  comparison when the sections are admissible.

The required geometric passage to these coordinates remains external.
It includes the numerical tensor section over the parameter field,
degree projectors, monodromy and the reflection, the classical
isometry group on E, the graded Künneth decomposition with Koszul
signs, identification of the form and bivector invariants in
cohomology, and independence of the complementary dimensions under
the parameter-field comparisons. Neither the finite calculation nor
the universal equivalence establishes the strict inequality in general.

## Growth and the logarithmic exponent

* `FiniteCycleGroup` proves the leading term for a finite group from
  its trace formula, the Betti trace bound and the identity value.
  `FiniteCycleLaplace` treats positive-dimensional compact models
  after local rescaling. `gaussian_limit` derives convergence of
  the 2a-th powers from the Taylor limit a(u−1) → −q.
  `gaussian_bound` gives a majorant from a one-sided quadratic bound.
  `Charts.leading` applies dominated convergence, proves positivity
  of the limiting integral and bounds the tail by exponential decay.
* `FiniteCycleGrowth` derives the actual limit (D) in `logarithm`.
  `FiniteCycleAnswer` proves the comparison of the complementary
  dimensions via uniqueness of that limit, including zero complement.
  `Moments.recover` gives equation (diff), `Moments.limit` the
  limit in (test), and `Moments.universal` proves Corollary `univ`
  assuming divergence of the vanishing ranks and the model inputs.
* `FiniteCycleTheory` assembles these in `Geometry.growth` and
  `Geometry.liminf_test`. The latter works along any nontrivial
  filter where admissibility eventually holds and v tends to infinity.

The lower-level `Geometry` model requires the dimension formula (last),
the identification of zero defect, tensor ranks and common Betti
number of the self-dual complement, and either finite character
identities or rescaled compact charts for both objects. The local
Taylor estimate, Jacobian convergence and bound, Gaussian integrability,
the integral formula and strict gap off the maxima are classical
inputs. The asymptotic and its limiting constant are derived.

## The Lie generators and equation (last)

* `FiniteCycleBracket` and `FiniteCycleLie` prove the Lie algebra
  calculation in Lemma `lie` using translates of the small summand.
  In `ClassicalData`, H ≤ G acts irreducibly on V, H acts
  trivially modulo V, and G acts irreducibly on E preserving an
  ε-symmetric pairing B. The restriction B on V is nonzero.
  L is a subspace of operators on E corresponding to lifts having
  zero action on Q. It is stable under conjugation by G and closed
  under brackets, and contains
  D(x,y) = B(y,−)x − ε B(x,−)y for x,y in V.
  If dim E < 2 dim V, every translate gV meets V nontrivially.
  For v in V the space of x in V such that D(x,gv) lies in L
  contains this overlap and is H-stable. Irreducibility gives all
  of V, then G-irreducibility propagates the second argument to E.
  A bracket identity in `Pairing.full` completes the proof that
  every D(x,y) on E belongs to L, in `ClassicalData.lie`.
* `FiniteCycleSkew` proves `ClassicalData.all_skew`. For nondegenerate
  B, dual frames give ∑ D(Tuᵢ,vᵢ) = 2T for every B-skew T in
  characteristic zero. `FiniteCycleDimension` and `FiniteCycleLast`
  then compute dim L from the strict or weak triangle of the
  associated bilinear form, assuming every member of L is B-skew.
  `ClassicalData.last` uses rank-nullity for the complementary
  Lie projection π, given a linear equivalence ker π ≃ L from
  faithfulness. This proves the dimension formula (last).
* `FiniteCycleReflection` proves `orthogonal_product` from the
  determinant kernel, a reflection acting trivially on Q, and
  surjectivity on the second factor. `FiniteCycleNormal` proves
  `normal_iff` for the connected monodromy image on E using fixed
  spaces. This assumes H moves a vector, fixes the s-dimensional
  hidden space and is the determinant kernel when s vanishes.
* `FiniteCycleMain` assembles the growth theorem in `growth`.
  It deduces (last) from the representation inputs in `LieModel`,
  using the size inequalities of admissibility and s ≤ u. The
  remaining inputs are the compact models described above and
  B(X) ↔ s = 0.

The passage to algebraic groups, the geometric construction of
the representations with the indicated isometry and trivial-action
properties, integration of the connected Lie subgroup, and the
identification of group dimensions with the Lie dimensions are
external. These calculations do not assert the standard conjectures.
