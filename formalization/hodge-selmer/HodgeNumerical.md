# Hodge signs on numerical quotients and coefficient spans

This series continues the [cyclic construction](Forbidden.md) and [alternating tensor argument](Hodge.md) through the numerical consequences of [`signs.tex` at 2da74a88](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/gln-research/hodge/hodge-signs/signs.tex). All names below are relative to `Nilsson.Hodge`. The first twelve modules are built by the command below. The final section gives the combined build for the six additional modules on Proposition `mix`.

```bash
lake build Nilsson.HodgeMiddle
```

The main results are **`ProjectiveData.numerical_sign_from_bundles`**, **`Layer.Main.cor`**, **`PrimitiveMap.exact_obstruction`** **`ProjectiveData.SpanData.positive`** and **`Mixed.positive_of_projection`**. They are conditional implications for specified cohomology and product data. Lean checks the linear algebra, ring computations and sign deductions. Constructing those geometric data for varieties remains external.

## Cycle spaces, dimensions and real extension

For n = k + 2i, `Layer tr L k` describes four rational subspaces of the commutative even cohomology ring R.

| Field | Intended codimension | Required multiplication |
|---|---:|---|
| A | i | Lᵏ maps A to C |
| C | n − i | L maps C to D |
| Z | i − 1 | L maps Z to A |
| D | n − i + 1 | Paired with Z |

The trace is an additive map into a characteristic-zero field K. The ring R is a rational algebra. `RationalTests tr A C` means that every intersection of a class in A with a class in C has rational trace. The subspace `numericallyZero tr A C` tests against **every** element of C. The quotient `Numerical tr A C` is A divided by this subspace.

* [HodgePairing.lean](Nilsson/HodgePairing.lean) defines the rational pairing on both quotients. The auxiliary rational linear retraction from K is forced on all rational traces by `intersection_cast`. Assuming R is a finite-dimensional K-algebra and the trace respects K-scalars, `finite_numerical` chooses finitely many complementary rational classes spanning the K-span of C, then proves that their rational tests separate the entire quotient. No finite-dimensionality of A over ℚ is assumed. The two complementary quotients have equal dimensions by `numerical_finrank_eq`, using the injections into each other's rational duals.
* [HodgeGram.lean](Nilsson/HodgeGram.lean) proves `positive_baseChange` by diagonalizing the symmetric form over ℚ and transporting the basis to ℝ ⊗[ℚ] M. The structure `Positive B` records finite rational dimension, symmetry and strict positivity on every nonzero vector over both fields. `Positive.gram` gives a positive definite real matrix in every finite rational basis, including dimension zero.

## Theorem `main`, equation `sign` and Corollary `cor`

See [lines 95–139](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/gln-research/hodge/hodge-signs/signs.tex#L95-L139) and [lines 348–385](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/gln-research/hodge/hodge-signs/signs.tex#L348-L385).

* [HodgeLayer.lean](Nilsson/HodgeLayer.lean) defines `d.M.rise` by multiplication by L^(k+1), the numerical map on its two quotients, the homological and numerical kernels `d.M.Ph` and `d.M.Pn`, and the map `d.M.project` between them. The signed form `d.B i` is defined on the entire numerical quotient. `Layer.B_cast` identifies its value on representatives in K with (−1)^i tr(x Lᵏ y). The restriction pulled back to homological primitives is `d.Q i`.
* [HodgeMain.lean](Nilsson/HodgeMain.lean) packages the conclusions as `d.Main i`. Its fields include the trace formula, semidefiniteness, the exact isotropic set, equality of the linear kernels of Q and project, and the two `Positive` results on the image and the quotient by that kernel. `Layer.Main.quotient_apply` identifies the quotient form on representatives.
* [HodgeNumerical.lean](Nilsson/HodgeNumerical.lean) proves `ProjectiveData.numerical_sign_from_bundles` for i > 0 directly from `ProjectiveData.sign_and_radical_from_bundles`. It takes the same `ProjectiveData` and two realized `SignProductData` inputs, at indices (i,k) and (2i,2(k+l)), with negative rational square roots in K. The layer has A and C equal to the specified cycle sets. Finite K-dimension and K-linearity of the trace yield finiteness of the quotient. For i = 0, `Layer.codimension_zero` only needs rational intersections, A spanned by the unit, L^(k+1) = 0 and tr(Lᵏ) equal to a strictly positive rational. It proves `Main` and strict positivity on both primitive spaces.
* `Layer.Main.cor` applies either hypothesis of `cor`. Equation `weakA` is surjectivity of L^(k+2) from Z to D. Given an algebraic representative x of a numerical primitive, `Layer.previous_numerically_zero` and `Layer.correction` show that a solution y of L^(k+2)y = L^(k+1)x is numerically zero, and Ly is a correction in the lower numerical kernel. Alternatively `Layer.faithfulImage` asks that every numerically zero element of L^(k+1)A vanish in cohomology. `Layer.Main.of_upper_D` specializes this to D in codimension n−i+1. Both yield strict positivity on the whole numerical primitive space over ℚ and ℝ.

### The obstruction and `applications`

[HodgeLift.lean](Nilsson/HodgeLift.lean) works for any linear map preserving a pair of numerical kernels. Write J for the lower kernel and J′ for the upper kernel. `PrimitiveMap.obstruction_apply` proves the formula on **any** representative x. Its value is the coset of L^(k+1)x in J′ / L^(k+1)J. `PrimitiveMap.exact_obstruction` proves that its kernel equals the range of project. `PrimitiveMap.surjective_iff` gives the equivalent correction criterion. `Layer.Main.obstruction_kernel` deduces the strict sign on this kernel without a lifting hypothesis.

The implication of `applications` (i) uses only the preceding surjection. For (ii), `Layer.Main.homological` gives the strict homological sign when the lower numerical kernel is zero in the current degree. In [HodgeModel.lean](Nilsson/HodgeModel.lean), `lefschetz_of_D` also proves the classical degreewise D ⇒ A argument for any injective map between complementary rational spaces with vanishing numerical kernels, rational intersections and finite numerical dimensions. The implications from algebraic inverses, and the geometry of abelian varieties and products in (iii), remain external.

## Theorem `equivalence`

The [proof in lines 405–428](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/gln-research/hodge/hodge-signs/signs.tex#L405-L428) uses universal quantification over varieties. The Lean results isolate the specific other spaces and assumptions each implication uses.

* [HodgeMiddle.lean](Nilsson/HodgeMiddle.lean) supplies the reduction (a) ⇒ (b). For k > 0 use X × ℙ^(k−1), the bundle of k copies of the ample line. `MiddleProduct.bijective` takes the numerical multiplication, grading and projective pushforward identities, equal finite dimensions, and injectivity in the single middle degree for a+z on the product. It proves that the projective sum D_a of an element in the power kernel is primitive and pushes forward to that element. `Layer.numPower_zero` handles k = 0 when A = C.
* [HodgeLefschetz.lean](Nilsson/HodgeLefschetz.lean) proves (c) ⇒ (b) as `Layer.lefschetz_of_numerical_sign` with rational intersections and finite numerical dimensions. For the other direction, `Layer.numerical_decomposition`, `Layer.numerical_nondegenerate` and `Layer.numerical_sign_of_semidefinite` use injectivity of the current numerical power and surjectivity of the preceding numerical power. They pass from semidefiniteness on all numerical primitives to strict positivity, without any primitive lifting in cohomology.
* [HodgeModel.lean](Nilsson/HodgeModel.lean) provides that semidefiniteness from a numerical ring model. `Layer.NumericalModel` has the two graded maps from the numerical quotients and the power and degree identities on representatives. `Layer.NumericalModel.lefschetz_iff_sign_from_bundles` proves the degreewise equivalence for i > 0 with rational tests, finite dimensions, the preceding numerical surjection, roots in K and a realized auxiliary product for the numerical ring. `Layer.NumericalModel.sign_of_middle_tests` combines the reduction for both powers with the auxiliary construction.

In particular, the numerical auxiliary product must provide the relevant hard Lefschetz and nonvanishing data in `Realized`. Realizing these inputs from universal assertions on actual varieties, and the extension to arbitrary real ample classes via Amini–Huh–Larson, remain open here. The real scalar extension above concerns the fixed pairing for a given polarization.

## Proposition `span`

See [lines 475–499](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/gln-research/hodge/hodge-signs/signs.tex#L475-L499). The conclusion in `ProjectiveData.SpanData.positive` is strict positivity on all numerical primitives, including real scalar extension. The proof does not require the inverse on rational algebraic classes to exist.

1. [HodgeSpan.lean](Nilsson/HodgeSpan.lean) proves `SpanPower.reflect` for any multiplication operator between equal-dimensional coefficient spans. Hard Lefschetz injectivity on the span makes the operator surjective there. Moving it to the other factor of the trace shows that it reflects numerical triviality on rational classes. This gives injectivity for the current numerical map and surjectivity for the preceding one.
2. [HodgeSpanTrace.lean](Nilsson/HodgeSpanTrace.lean) proves `trace_identity_modulo` by expanding the power and D_L separately against a test y. Every extra term vanishes using only the annihilation of L^(k+1)x against the specified tests. This computes the needed pairing directly in cohomology.
3. [HodgeSpanSign.lean](Nilsson/HodgeSpanSign.lean) proves `ProjectiveData.SpanData.representative`. On X × ℙˡ the dimensions of the two product spans agree by the two projective dimension formulas and equal dimensions on X for 0 ≤ j ≤ i. The low representative y of D_L Lᵏ x is then available in the coefficient span. The projection formula supplies the tests in the preceding coefficient span. The resulting identity is tr(x Lᵏ x) = binom(k+l,k) tr(y (L+z)^(k+l)y). The high class of y is rational algebraic, so the realized product at (i,k+l) gives the sign. Numerical nondegeneracy supplies strictness.

For i > 0, the explicit geometric hypotheses are `ProjectiveData`, the four cycle spaces with current sets identified, rational intersections in the preceding pair, finite-dimensional K-algebras on X and the projective product, K-linearity of the trace on X, negative rational square roots in K and one `SignProductData.Realized` on the product. `SpanData` supplies the rational pieces in the lower and complementary degrees, hard Lefschetz injectivity on their lower spans, and the two product subspaces with the degree, multiplication, injectivity, dimension and projection identities described above. `SpanData.Equal` is precisely equality of complementary K-span dimensions for j ≤ i. The specialization of all these interfaces to actual cycle algebras and projection maps remains external.

## Proposition `mix`

The six further modules below cover the algebra of [lines 501–527](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/gln-research/hodge/hodge-signs/signs.tex#L501-L527). Their names are relative to `Nilsson.Hodge.Mixed`. The top module imports the entire series, including `Nilsson.HodgeMiddle`.

```bash
lake build Nilsson.HodgeMixQuotient
```

Let n = 2i+s, Ω = c_s(E), Θ = L c_(s−1)(E), and F = f⁎E ⊕ O(tf⁎L) on a finite cover f. All integral values here are rational. The cover test uses t = 1/q for positive q coprime to p. Take p to be the positive characteristic, or 1 in characteristic zero.

* [HodgeMix.lean](Nilsson/HodgeMix.lean) proves **`nonnegative`** for LΩx = 0. For each q the input `Bundle` gives the pullback, signed Chern classes of F, their top two formulas, the projective relation, the middle grading, the degree of the cover and the integration of powers of the tautological class u through exponent s. `Bundle.primitive` proves that u kills the manuscript's sum z. `Bundle.square` reduces its square to the constant term of one factor. `Bundle.signed_square` gives the signed middle degree exactly as deg(f) times (−1)^i times the sum of tr(x Ω x) and t tr(x Θ x). `perturbation_limit` uses continuity and the denominators pn+1 to obtain the sign at zero.
* [HodgeMixSign.lean](Nilsson/HodgeMixSign.lean) derives the required `Bundle.MiddleSign` test from `Layer.Main` or from positivity on the numerical primitive space. In a numerical ring `Slice` has the four relevant degree spaces A, C, Z and D, with Ω mapping A into C and L mapping Z to A and C to D. Tests by A separate C. `Slice.nondegenerate` and `Slice.positive` prove strict positivity on the actual kernel of LΩ in A when Ω is injective there and L²Ω maps Z onto D.
* [HodgeMixSpan.lean](Nilsson/HodgeMixSpan.lean) supplies the two maps from equal complementary K-span dimensions, rational intersections, finite-dimensional K-cohomology with a K-linear trace and identifications of the numerical graded pieces respecting multiplication. `Reduction.power` uses `Nilsson.Cyclic.top_chern` on the appropriate bundles, of ranks s and s+2, to get injectivity on the coefficient spans. `Reduction.injective` and `Reduction.surjective` descend the maps. In degree zero the vanishing upper piece suffices.
* [HodgeMixBridge.lean](Nilsson/HodgeMixBridge.lean) gives **`Bundle.middle_from_bundles`** for the homological test and **`Bundle.middle_from_span`** for the numerical test. The latter uses `projectiveRank_symmetric` to transfer the base dimension symmetry to the subalgebra on the projective bundle from the two free-module rank formulas. It then uses `ProjectiveData.SpanData.positive`. The test subgroup, rational degree and polarization must agree with the specified projective model. The numerical model has an injective upper graded map.
* [HodgeProjective.lean](Nilsson/HodgeProjective.lean) proves `ProjectivePairing.radical_iff`. A sum of powers of u is numerically trivial exactly when every coefficient is numerically trivial on the base. Descending in the exponent, pairing with the complementary power detects one coefficient at a time. This uses the degree formulas through exponent s and projection against arbitrary classes.
* [HodgeMixQuotient.lean](Nilsson/HodgeMixQuotient.lean) makes the radical an ideal. `Bundle.descend` constructs the projective data on the two actual quotient rings using projection, and `Bundle.projectiveEquiv_mk` identifies the quotient of the projective algebra linearly with s+1 copies of the quotient of the base when the projective expansion spans. `nonnegative_of_projection` allows LΩx to be numerically zero. **`positive_of_projection`** combines the reductions and descended covers to give a positive definite form over ℚ and ℝ on the numerical kernel. It only requests cover data for lifts in a specified low-degree subspace representing A.

The application still needs the actual root covers, ampleness, bundle relations, free-module rank formulas, projection and degree compatibilities, and the geometric realizations entering the two middle tests. The main mixed theorems keep `MiddleSign` on each auxiliary projective cover as an explicit parameter. The bridge lemmas exhibit sufficient conditions for that parameter. No mixed sign on the base is assumed.
