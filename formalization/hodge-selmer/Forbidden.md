# Cyclic obstruction on an arbitrary number of factors

Source is [signs.tex, lines 151–274](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/gln-research/hodge/hodge-signs/signs.tex#L151-L274), equations `top`, `input`, `coeff`, `vector`, `permanent`, `columns` and Lemma `forbidden`. The construction also supplies the obstruction in [real.tex, lines 114–238](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/gln-research/hodge/real-isocrystals/real.tex#L114-L238).

The module `Nilsson/Geometric.lean` applies this result to both manuscripts. Build the entire chain with `lake build Nilsson.Geometric`.

* `Nilsson.Hodge.ProjectiveData.sign_and_radical_from_bundles` concludes the nonnegative signed value, its exact zero set and radical membership under the hypotheses in [Hodge.md](Hodge.md), with the two eigenvalue exclusions replaced by projective-bundle data.
* `Nilsson.Exchange.real_character_from_bundles` concludes existence of a single unital real character under the joint and graph/transpose hypotheses in [Character.md](Character.md), with the analogous replacement on the joint auxiliary products.

The two formulations use `SignProductData.Realized` and `Proper.RealizedJoint` respectively. Their fields contain no sign, properness, character, cancellation or forbidden-eigenvalue hypothesis.

## What Lean proves

Names in this section are relative to `Nilsson.Cyclic`. The two summand ranks are s=n+1+d. Thus `len n d` is l=2s−d−1. The source cycle length is m+1 in the product structures, indexed by Fin (m+1).

| File | Declarations | Scope |
|---|---|---|
| `Nilsson/Cyclic.lean` | `Jet.power`, `edge_jet`, `deriv_action`, `edge_action` | Expand the actual paired top Chern polynomials. Compute the coefficient s(A+A′)U^(2s−1)−dα(A−A′)CU^(2s−d−1). Apply it to the primitive vector, retaining every remainder divisible by the two incident line classes. |
| `Nilsson/Cyclic.lean` | `permanent`, `permanent_mixed`, `sparse_action` | For a transitive permutation on any finite nonempty index type, every nonconstant selection has a collision and its monomial vanishes. Mixed remainders also vanish. The operator product on the vector is the stated sum of the two products of F-values times the full monomial. |
| `Nilsson/Forms.lean` | `coord_unique`, `Form.top`, `replace_cycle`, `perturbed_top` | Replace each C by yH^d on the vector. Track the homogeneous expression in all H,z,w after adding the common perturbation. Since the total degree equals the sum of exponent caps, any exponent vector other than the caps themselves kills the vector. The surviving coefficient has two rational coordinates continuous at zero. Uniqueness follows by multiplication by the conjugate and positivity of the rational norm. |
| `Nilsson/Turn.lean` | `crossing`, `opposite`, `doubled_value`, `nearby`, `solve` | Supply the exact rational turn and the perturbed linear solve. Use the first power of 1+t y with nonpositive real coordinate and double its exponent. The resulting power has coordinates (−h,b) with h positive and D|b|<Eh. No analytic argument function is used. The required perturbation is 1/(pk+1). |
| `Nilsson/Response.lean` | `edge_affine`, `Frame.affine`, `Frame.trial_zero`, `cancel`, `cancellation` | Joint affinity of the two free variables follows from their common square-zero line. Evaluate at (0,0), (1,0) and (0,1). The sparse computation identifies all six initial coordinates. The determinant is 2DE(h²+cb²), and both solution numerators are positive by the cone inequalities. Solve the actual perturbed product for strictly positive rational parameters. |
| `Nilsson/Forbidden.lean` | `top_chern`, `degree_match`, `impossible_length`, `forbidden`, `Realization.excludes`, `Realization.excludes_i` | Use the projective relation to kill a lift by the tautological class, apply hard Lefschetz and recover the original vector by pushforward. Compute the exact required degree and prove denominator coprimality. Transport both input equations to the product. The cancellation contradicts top Chern injectivity. |

The arithmetic parts were proved here in the same project. No previous formalization branch is imported. The product identity includes all edge and homogeneous calculations in arbitrary commutative rings, beyond counting admissible selections.

## Exact geometric interface and open inputs

`Nilsson.Cyclic.forbidden` has N<2d and d<N. In a commutative rational algebra R with elements L,C,u,y assume L^(d+1)u=0, L^d u≠0, C²=0, and Cu=y L^d u. Given `Construction R N d L C u y`, every positive rational c satisfies y²≠−c. The field versions `Realization.excludes` and `Realization.excludes_i` accept a scalar map from a characteristic-zero field and derive the exclusions for all admissible cycles and vectors. The `Realization` input requests constructions for the cycles, nonzero low vectors and scalars before imposing the primitive or eigenvalue equations.

The following geometric facts still have to be provided. They are encoded by explicit structures so the algebra can be checked without a library of Weil cohomology.

1. `Realization` requires square-zero cycles in the indicated degree and hard Lefschetz nonvanishing on every nonzero low input. `Construction` gives the common rank s>N+1, the positive twist a, coefficient α and modulus p, and availability of `ProductData` for every cycle length at least three. In positive characteristic p is the characteristic. In characteristic zero one may take p=1.
2. `ProductData` supplies copies of the operators, additive maps inserting a single vector into the exterior product, compatibility with L,C,y, equality of scalar copies, the hyperplane nilpotence relations and Künneth nonvanishing of the top monomial. The commutative model uses only even operators acting on a vector. For odd-degree inputs one can model that action via a square-zero module extension, using the even projection for the copies and the insertion maps for the vectors.
3. For each strictly positive rational twist tuple and positive integer denominator coprime to p, `ProductData.realize` supplies a `Bundle` on a cover in the required dimension and rank. This is where the two-bundle construction from the Chern character, the twist formula, pullback and denominator clearing, smooth root covers and ampleness enter. The signed top Chern class is required to equal a multiple of the pullback of the exact polynomial used in the proof. Only this direction of the equality is needed to transport a zero.
4. `Bundle` requires injective cover pullback, the projective bundle relation, correct grading, the leading-coefficient pushforward and hard Lefschetz for the tautological class in degree D+r−2. Injectivity of the top Chern action is proved from these data.

Consequently this is the algebraic proof of the obstruction under geometric realization inputs. Constructing the actual varieties, Chow classes, ample bundles and Weil cohomology, and proving these input properties for them, remain outside Lean here.
