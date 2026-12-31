# Fewer hypotheses for simultaneous Selmer prescription

Source at revision `2da74a88ff8fc46bc67cbf6aa111aa5d31206035` is `research-notes/historical-problems/selmer-patterns/selmer.tex`, §§6–8, especially `eq:obshess`, `lem:ramsey`, `lem:digits` and the sufficiency part of `thm:allsha`. Build with `lake build Nilsson.RelativeSites`. This extends [SelmerHessian.md](SelmerHessian.md) using the second-bit calculation in [SelmerWitt.md](SelmerWitt.md).

## Main implication

`Nilsson.Hessian.joint_sites` proves `SiteSuccess P` for plans at depth q = L+2, assuming `Digits.TensorInverse` only if L is positive. In particular `Nilsson.Hessian.four_sites` handles every plan with target groups killed by four with no analytic hypothesis.

Here is the quantifier order in `SiteSuccess`.

1. Fix a nonempty finite twist set, finite ordered coordinate sets and paired, sorted depth plans P as in [Selmer.md](Selmer.md). Lean chooses a threshold n. For any common excess h ≥ n, take finite binary spaces Wₜ of dimensions |Iₜ|+h and the old normalized cochain data `Source` satisfying the full first variation identity `First`.
2. Supply an injection of the joint space into an ambient binary vector space, and a collection of unused places whose linear evaluations realize every nonzero functional there. Lean selects independent tuples ωₜ and an injection of h indices into those places, with the simultaneous localization kernels prescribed by the tuples.
3. For any local equations `Sites` at these places whose old class rows match the given evaluations, Lean proves surjectivity of the class rows and produces bases of the new kernels agreeing with the selected tuples outside the modified local coordinates.
4. For these choices, take any finite bit space, a `Fiber` for each assignment and twist, a linear map f from full alternating controls into the bit space and signed `EntryData` for the strict upper entries. The bit characters of each entry composed with f must equal the corresponding old row characters. Lean produces a single A such that every fiber at f(A) satisfies `Plan.success`. This gives the entire group and quotient equivalences, together with injectivity of the quotient map.

`joint_relative` proves the same prescription directly with `Switch` data, without the explicit place pool. The previous hypotheses asserting an additive comparison from the untested fiber residual to each entry residual, a uniform source exponent and injectivity of the old kernel representatives have all been removed. No assumption is imposed on the initial pairing. The fixed entry test still has to compute twice the corresponding scalar matrix entry.

## How the reductions work

* `EntryData.residual_zero` derives reduction of the base residual to zero by the eliminated block equation and its splitting. For a tested lift uₛ, set r₀ = D₀u₀. In `EntryData.relative` the domain is enlarged by ℤ. The new operator acts by (v,b) ↦ Dₛv − b r₀, and the lift is (uₛ,1). Its integral residual is rₛ − r₀. The original signed equations and complementary inverse still work. These are comparison columns, with no assertion that the auxiliary coordinate is an arithmetic cocycle.
* On the allowed directions the differences of residuals are divisible by four. Thus the relative columns are eligible for the full mixed-difference calculation. `EntryData.relative_selected` shows that taking the second bit of the relative scalar changes the corresponding bit function by a constant, even if the original low bit is odd. This uses constancy of parity along these directions. The added constant disappears in the mixed difference.
* `EntryData.translated_tests` and `EntryData.affine_good` iterate the original left inverse to obtain the weighted expansion after any affine change of bit variables. The error after k steps is divisible by 2ᵏ, so the scalar target suffices for termination. `EntryData.mixed_shift` proves basepoint independence of the second-bit mixed difference using `next_quadratic`. These results avoid translating the inverse block. The ordinary first-variation identity gives the chosen first pairing and proves the evenness needed for division on that translated family.
* `First.injective` follows by evaluating the first-variation identity on a rank-two alternating form in a basis. Raising the threshold to at least two supplies the needed second basis index.
* In `Nilsson.Digits.quadratic_bias`, a binary function u with mixed difference A at zero has squared sign bias at most 2 raised to minus the rank of A. The correlation at a shift outside the kernel vanishes by a nontrivial linear character. Counting the kernel and applying finite inversion gives `quadratic_surjective`. For d outputs the explicit sufficient rank is at least 2d for every nonzero binary combination. `quadratic_controls` applies this directly on the allowed subspace, without any higher-digit or polynomial hypotheses. `controls_at_depth` branches to this proof for L = 0.

## Scope

All conclusions are conditional on arithmetic models including the first-pairing control space, the place supply, the local reciprocity and comparison rules, the fixed test maps and the Selmer group identifications detailed in [SelmerHessian.md](SelmerHessian.md) and [Selmer.md](Selmer.md). The tensor inverse theorem remains external for L > 0. The number-theoretic construction and counting of twists, including positive lower proportions and the parity restrictions, remain external to these implications. The results here concern q ≥ 2.
