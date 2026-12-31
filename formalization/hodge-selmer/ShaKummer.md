# From the affine cocycle to the quartic field and the square bit

The source is `research-notes/historical-problems/selmer-patterns/selmer.tex` in WillyNilsson/ResearchReplay at `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`. This covers the [Shapiro and Kummer step and equations `eq:ctbits`, `eq:ctlocal`](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L1478-L1600) in the proof of `thm:shabase`, together with the [trace construction and characteristic polynomial](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L1678-L1790) in `sec:quaternary`. All names below lie in `Nilsson.ShaBase`. The inputs build on [the explicit affine cochains](ShaAffine.md). This extends their scope to finite Galois descent and the field-valued square test.

## Global field theorem

Take any finite Galois extension L/k with −1 ≠ 1 in L, Γ = Gal(L/k), a four-element binary vector space E with perfect alternating pairing e, and a linear isometric action ρ of Γ. Assume the only common fixed vector is zero. Let x,y be 1-cocycles with linearly independent classes in the explicit cocycles-modulo-coboundaries group. Take a cochain γ with

$$
\gamma(gh)=\gamma(g)+\gamma(h)+e(x(g),\rho(g)y(h)).
$$

Write g·t = ρ(g)t + x(g). The main theorem `Action.quartic_kummer` constructs a simultaneous family of nonzero elements u(t) of L satisfying

$$
 u(g\cdot t)=(-1)^{\gamma(g)+e(g\cdot t,y(g))}\,g(u(t)).
$$

For every root a the intermediate field B fixed by the stabilizer of a in L has degree four. There is an α in B with image u(a)² in L, α ≠ 0, square field norm to k, and α ≠ c z² for every c in k and z in B. Its g-conjugate is u(g·a)². Norm and intermediate field here are Mathlib's `Algebra.norm` and `IntermediateField.fixedField`.

* `Action.invariant_constant` and `Action.transitive` use the slope of an invariant function and an orbit indicator to prove that all four roots form a single orbit. `Action.quartic`, `Action.conjugates` and `Action.quartic_norm` compute the degree, enumerate every k-embedding into any field admitting a k-embedding of L, and identify the norm with the four-conjugate product.
* `Action.shapiro` proves by a transversal that if the affine character at a root extended to a character on Γ, the cocycle would be scalar modulo a coboundary. `Action.not_extended` excludes this using independence of the input classes.
* `Kummer.eigen` uses Dedekind independence of multiplicative characters to construct a nonzero sign eigenvector for a finite group of distinct field automorphisms. `Kummer.extension` proves that a scalar times a square gives an extending character, by taking a square root and dividing by the square factor.
* `Action.lift_exists` transports the stabilizer eigenvector to all four roots. `Action.Lift.product` proves the product of those roots of the conjugate values is fixed, because the affine functions have sum zero. `Action.Lift.norm_sq` descends the product to k and `Action.Lift.no_scalar` applies the extension obstruction.

## Local factors and the pairing

`quartic_ctbits` uses the global assumptions above for a fixed independent pair and a finite set P of selected places. At each p the input `Local.Site` supplies fields Kₚ and Ωₚ over k, embeddings i of L and j of Kₚ into Ωₚ, and a homomorphism r from the local group to Γ. The decomposition-field hypothesis is required for every w in L,

$$
 i(w)\in j(K_p)\quad\Longleftrightarrow\quad r(d)w=w\ \text{ for every local } d.
$$

A linear isometry identifies the local plane and the restrictions of ρ,x,y,γ with the global data. Inertia I and a Frobenius σ generate the local group. On I the linear action is trivial and x,y,γ vanish. The linear part of σ fixes no nonzero vector. The remaining inputs are the `Local.Frobenius` degree data modulo four, expansion of the twist in the basis characters, unramifiedness at p of the other basis characters, and the diagonal Hilbert formula for every unramified quadratic character. The generation condition is algebraic, suitable for finite local quotients.

`Local.fixed_all` gives unique local fixed roots. `Local.square_test` proves that the Frobenius value of an unramified eigencharacter is zero exactly when its descended square is a square in Kₚ. `Local.Site.factor_unique` and `Local.Site.factor_test` prove there is exactly one k-algebra homomorphism fₚ from B to Kₚ, identify the bit using that homomorphism, and evaluate the change of the local contribution. This is the degree-one factor in embedding form.

The theorem also takes an injective additive realization ι of the binary values, local charts with the lift differential and invariant-on-boundaries conditions, an arbitrary finite collection of extra charts satisfying `Local.Ordinary`, and the two local-sum formulas for the original and twisted values. In these formulas the actual terms are specified by the cochain data as in [ShaAffine.md](ShaAffine.md). For a single α and family of unique fₚ as above it proves for all v in P → 𝔽₂ that

$$
 \mathrm{values}(v)=\mathrm{values}(0)+\sum_p v_p\,\mathrm{squareBit}(f_p(\alpha)).
$$

Here `squareBit` tests `IsSquare` in Kₚ. Neither a choice of bit nor the equality of a bit to the root character is supplied as a hypothesis.

## Quaternary trace pencil

For any power basis generated by θ in a separable quartic B/k, let g be its minimal polynomial. `Pencil.entries` gives the matrices of the two trace forms

$$
 A(s,t)=\operatorname{Tr}_{B/k}(\alpha st/g'(\theta)),\qquad
 D(s,t)=-A(\theta s,t).
$$

`Pencil.determinant` proves det A = N(α) via the power-basis discriminant and the multiplication matrix. `Pencil.quaternary` proves symmetry, invertibility of A and the square determinant condition for α nonzero of square norm. It also recovers g as the characteristic polynomial of −A⁻¹D. `Pencil.invariant` and `Pencil.orbit` prove invariance under arbitrary simultaneous invertible congruences. `Action.kummer_pencil` applies this to the α constructed from the Galois data, proves the existence of power bases, and gives recovery for every such basis and every basis change.

## External inputs and limits

The results assume the initial finite Galois realization and cocycles, including γ. They do not prove Brauer–Hasse–Noether, construct the elliptic-curve data or justify simultaneous passage to finite quotients. The local restriction and normalization hypotheses, decomposition-field property, local Kummer lifts, Hilbert symbols and arithmetic identification of the pairing formulas are external. No global inertia correction or even-valuation assertion is deduced here. The relation between the fixed field and the chosen monicized binary quartic remains an input when applying the pencil to that model. These modules stop before the integral lattice construction, reduction in `eq:evaleigen`, finite density `eq:bitdensity`, height and orbit counts, and detection of each independent pair. In particular they establish conditional pieces of `thm:shabase`.

## Reproduction

Lean 4.36.0 with Mathlib v4.36.0, from the project root.

```bash
lake build Nilsson.ShaKummerOrbit
```

All thirteen modules built, with 4,359 Lake jobs including cached dependencies. The axiom audit of all 52 theorems found only `propext`, `Classical.choice` and `Quot.sound`.
