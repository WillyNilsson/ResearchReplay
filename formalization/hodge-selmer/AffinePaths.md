# The affine path criterion

The target is `th:lift` of `gln-research/hodge/affine-waves/curves.tex` at revision `957cca67fb07f643250f0ca341704e6d008496ef`. This continues the integral exterior presentation in `AffineLattice.md`. Build the complete dependency chain with `lake build Nilsson.AffineRationalCurve`. The namespace is `Nilsson.Affine.Edge`.

## Main statements

Let I be a finite index set for the tangent basis, L a finite index set for deck generators and s any natural number. Each generator Aₗ is specified by an integer tangent matrix and a rational I-by-s translation matrix. Its translation in real coordinates uses τ, a list of s real numbers linearly independent over ℚ. All theorems below allow arbitrary such matrices. The algebraic statements use neither invertibility nor a freeness or properness assumption.

A path chain p is a finite integral sum of arcs x → y with tangent labels in ℤᴵ. Positions x and y can be anywhere in ℝᴵ. The path quotient identifies triangles with zero and identifies each arc with its translate carrying the transported label. The endpoint map descends to vertex coinvariants. The condition `DownCycle A τ p` means that the endpoint sum is zero in these coinvariants. The path class is represented by p in the subgroup of closed classes of the path quotient.

The rational class is the image of p in ℚ ⊗ℤ (path quotient). The predicate `ExteriorImage A τ y` on this rational vector space asks for a tuple xₗ of exterior coefficients with

* ∑ₗ (Aₗ acting on xₗ − xₗ) = 0 in the rational exterior power, and
* the based class of the projected tangent coefficients π xₗ equal to y in the tensor product.

The exterior power, action, top projection, based paths and rationalization map are explicit in Lean. In particular this condition makes no assertion about the existence of straight paths. No face maps, vanishing obstructions or integral lift hypotheses are required here.

For a chain p with `DownCycle A τ p` and the independence of τ as above, the following are proved.

* `integral_path_lift` shows that p is homologous in the path quotient to a closed sum of weighted straight arcs if and only if its rational class belongs to the exterior image.
* `integral_short_lift` gives the same equivalence for a closed representative consisting of a finite sum of signed short segments. Their directions are eᵢ or eᵢ+eⱼ with i ≠ j, their endpoints are in the rational span of τ coordinatewise, and every retained weight and displacement parameter is nonzero.
* `curve_saturated` proves that p admits a straight representative exactly when z p does for any nonzero integer z. In `curve_torsion`, z p zero in the path quotient implies that p admits a short representative.
* `rational_curve_lift` identifies the exterior image on the entire tensor product with the rational span of closed integral straight classes. By `image_short_multiple` every element of that image is a single rational multiple of a closed integral short chain. This is the signed rational version after clearing denominators.

## Proof structure

1. `retract_exists`, `shrink_move`, `shrink_boundary` and `shrink_demand` construct a rational-linear retraction ℝ → ℚˢ, check commutation with the affine action, and show that the pulled back endpoints of every straight arc have equal graph wedges. This handles arbitrary real offsets and arbitrary integral tangent labels.
2. `cone_fill` and `closed_upstairs` give an explicit triangle filling of any path closed upstairs. In `relations_iff`, a path chain is zero in the path quotient exactly when its endpoint sum is a sum of deck differences on integral vertex chains of mass zero for each generator.
3. `ends_based` computes the boundary of the paths from the images of the origin back to the origin, with transported labels. For a tuple d of integral tangent labels satisfying ∑ₗ (Aₗ dₗ − dₗ) = 0, `represents_iff` proves that the vertex witnesses with masses dₗ are equivalent to equality of path classes with that based chain. Every closed path chain admits such a based description by `based_reduction`.
4. `straight_lift` applies the retraction argument to these vertex witnesses. In the other direction `short_of_lift` uses the full integral presentation and develops the resulting segments. Thus the class comparison holds for the constructed representatives. The optional `curve_class_criterion` relates this test to the degree-two comparison in `AffineLattice.md` when `Faces` data are provided.
5. `rationalClass_eq` proves agreement in the tensor product exactly when a nonzero integer multiple of the difference lies in the span of the path relations. `clear_denominators` and `image_multiple` reduce rational exterior coefficients to an integral projected tuple. `short_of_image` applies saturation both to the common denominator and to any additional multiplier from equality after rationalization.

## Geometric scope

These results close the arbitrary-offset and class-comparison steps in the affine path model. The upstairs paths are formal arcs between actual real positions. The relation subgroup is the integral span of the triangle and deck relations. To transfer the result to ordinary homology with local coefficients on a given affine manifold, one must still identify this path model with that homology for the specified deck action, including the exterior coefficient interpretation of based cycles. The Lean results use a finite generator list. Passing to an arbitrary group and justifying any needed finite reductions remain external. Subdivision of the projected segments into a polyhedral graph, including overlaps and self-intersections under a proper action, also remains external. The ordinary manifold statement of `th:lift` therefore remains open in this formalization.
