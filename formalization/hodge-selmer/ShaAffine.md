# The affine-root cocycle and the change of Cassels–Tate pairing

Source is [selmer.tex, lines 1478–1600](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L1478-L1600) at the pinned revision. These modules formalize the algebra behind `eq:ctbits` and `eq:ctlocal` in the proof of `thm:shabase`. They connect the local formulas to [the elementary group deduction](ShaBase.md). The namespace is `Nilsson.ShaBase`. Cochains are inhomogeneous. Group cohomology in these modules is algebraic, with continuous Galois realizations left external.

## Affine-root module

A `Plane` is a binary vector space with four elements, equipped with a perfect alternating pairing e. The root action attached to the cocycle x is t ↦ ρ(g)t + x(g), where `Action` provides the isometric linear action ρ. Set

$$
 s(f)=\sum_t f(t)t.
$$

`Plane.recover` and `Plane.slope_affine` prove that the even-sum functions are exactly f(t) = b + e(t,z), with b = f(0) and z = s(f). Under the induced action on functions, `Action.slope_act` proves

$$
 s(gf)=\rho(g)s(f) + \Big(\sum_t f(t)\Big)x(g).
$$

For cocycles x,y and a scalar cochain γ with dγ = x ∪ y, `Action.affine_cocycle` proves the cocycle rule for α(g)(t) = γ(g) + e(t,y(g)). `Action.point_connecting` computes the connecting class of the sum-one root indicator. `Action.scalar_iff` proves that α differs from a coboundary by constant functions if and only if

$$
 y(g) = z + \rho(g)z + b\,x(g)
$$

for fixed z,b. `Action.scalar_character` proves that the constants in such a description form a character. `Action.dependent_iff` identifies this condition with membership of [y] in the span of [x] in the explicit cocycles-modulo-coboundaries group `Action.H1`. Thus `Action.root_quotient_nonzero` proves nonvanishing in the root-cochain quotient for independent classes. Converting that nonvanishing to a nonscalar squareclass of the quartic field requires the arithmetic Shapiro and Kummer identifications.

## Four-torsion differential and the local formula

`Four` supplies the underlying additive group L, inclusion of the plane E, projection back to E with inclusion composed with projection equal to doubling, and the compatible action on both layers. `Four.twist_formula` and `Four.change` compute the effect of twisting a lift's differential by the sign character χ. `Four.compatible` uses exactness at L and actual untwisted and twisted cocycles projecting to x to construct the difference z and prove dz = χ ∪ x. `correct_twist` proves that adding χ ∪ γ to a global correcting two-cochain gives the corresponding correction for the new differential, with an arbitrary coefficient group carrying a compatible action.

`Local.ctlocal` subtracts the two local expressions. The reference cochain and common correction cancel and the result is the invariant of

$$
 z\cup y-\chi\cup\gamma.
$$

`Action.closed` proves the cocycle condition. `Action.cup_origin` and `Action.cup_adjust` handle changes x ↦ x + da and y ↦ y + db respectively, including both changes to γ. The second difference is a coboundary. `Action.at_root` identifies the normalized class at a place with trivial x,y classes as χ cupped with the root evaluation α(g)(a), up to that explicit boundary. `Action.root_character` proves the character law. `Action.unique_root` proves uniqueness of the affine fixed point when the linear action has no nonzero fixed vector.

## Local arithmetic interface

The terminal theorems use `Places`, which allows a separate finite set of extra local charts for each independent pair. Each chart carries a group, an action and local cocycles, together with the local difference z satisfying the differential above. The invariant is an additive map on cochains killing embedded binary boundaries. Such a map can be interpreted as an additive extension of a local invariant using divisible coefficients. The existence and compatibility of actual arithmetic realizations of these inputs are external.

* At an ordinary place use identical lifts with trivial χ and z, or supply normalized binary cochains factoring through a finite cyclic quotient with degree map lifted to twice its order. `cyclic_boundary` proves exactness by constructing a primitive recursively and proving its double periodicity. `Local.cyclic_zero` derives vanishing directly.
* At a selected place `Local.Tested` supplies the inertia and Frobenius data, fixed roots for the two local torsors, the value and unramifiedness of the root character, the expansion of χ in the basis characters, unramifiedness of all other basis characters, and the diagonal Hilbert formula for every unramified quadratic character. The degree map modulo four represents every unramified quadratic character by powers of the chosen Frobenius. `Local.cross_zero` proves cancellation of the mixed unramified symbols by the same doubled-period argument. `Local.tested_selected` and `Local.selected_bit` then give the precise contribution uₚ bitₚ.
* `Places.change` and `ctbits_of_places` give the bit law from the two input pairing formulas and these local hypotheses. `shabase_of_places` and `many_of_places` additionally require the arithmetic detection condition and the Kummer and duality data of [ShaBase.md](ShaBase.md). They prove existence and a quantitative proportion of bit choices giving the elementary-group conclusions. A second interface `Charts` accepts a supplied local symbol test and vanishing of the invariant on closed cochains inflated from a suitable finite quotient.

## Remaining handwritten steps

The code does not construct an elliptic curve, identify the bit with the squareclass in the degree-one factor, prove Brauer–Hasse–Noether or the global existence of γ, produce compatible local Kummer lifts, justify the local invariant formulas and ramification hypotheses, or prove the arithmetic orbit and height counts giving detection. The algebraic four-torsion calculations and descent modulo scalars are separate results. The `Places` interface accepts their relevant cochain inputs directly.

## Reproduction

Lean 4.36.0, Mathlib v4.36.0.

```bash
lake build Nilsson.ShaAffineConclusion
```

All fifteen modules built (3,693 Lake jobs including cached dependencies). The axiom audit on all 66 theorems returned only `propext`, `Classical.choice`, and `Quot.sound`.
