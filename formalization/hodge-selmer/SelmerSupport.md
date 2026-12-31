# Conditional support at every power of two

Build with `lake build Nilsson.LengthsInitial`. The source is `cor:allpowerssupport` and its proof, lines 3192–3229 of `research-notes/historical-problems/selmer-patterns/selmer.tex` at revision `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`. The main declarations are in `Nilsson.Hessian`.

## Main implications

A `Scheme` has finite sets of objects at real heights x, a positive eventual total bounding their cardinalities, and for each object one `Nilsson.Lengths.Record` per twist in a nonempty finite set. Such a record consists of a two-primary abelian group H surjecting onto a finite group G with a perfect alternating pairing into ℚ/ℤ. Its kernel K is internally divisible by two. Write X[j] for the subgroup killed by 2^j. The corank c is specified by |K[1]| = 2^c. We interpret H as the two-primary Selmer group and G as the two-primary Tate–Shafarevich quotient by its divisible part. The finite-level interpretation H[L] as the 2^L-Selmer group requires the Kummer identification, in particular the trivial rational two-torsion hypothesis in the manuscript.

`ParityTest.compatible` expresses `eq:switchcompat` for the supplied twist vectors and set of allowable local norm-index sums δ. The vector space models the span of the given classes, the trivial twist maps to zero, and δ ranges over the simultaneous profiles allowed by the local restrictions. A tuple b passes when, for some such δ and some linear functional ℓ,

    bₜ − b₁ − δₜ = ℓ(twistₜ)   in 𝔽₂, for all t.

Under the two external inputs below, Lean proves both directions of the following **positive lower proportion** statements. The proportion is a real liminf as x tends to infinity, with the supplied total as denominator.

* `quotient_from_switches` takes any finite abelian two-groups Gₜ and cₜ ∈ {0,1}. Simultaneous coranks cₜ and finite paired quotients isomorphic to Gₜ × Gₜ have positive lower proportion if and only if c passes the parity test.
* `level_from_switches` takes any L ≥ 1 and, independently for each twist, a finite list of positive lengths dᵢ. Simultaneous isomorphisms H[L] ≃ ∏ᵢ ℤ/2^dᵢ have positive lower proportion if and only if each dᵢ ≤ L, each length 1 through L−1 has even multiplicity, and the total numbers of factors on each twist pass the parity test. The lists may be empty. Smaller levels follow by restriction via `Nilsson.Lengths.lower`.

## External inputs

1. `Switches` is the ordinary two-Selmer support statement of `thm:switches` for the model. Joint counts |Hₜ[1]| = 2^bₜ have positive lower proportion precisely when b is compatible. This is the only distributional input about group invariants. It concerns a single binary dimension per twist.
2. `Enrollment` asks for the arithmetic construction on sufficiently many ordinary starting objects. For every choice of finite ordered index sets Iₜ, depth parameter L and lower bound n, it supplies a common even h ≥ n. Among the objects with dimensions |Iₜ| + h, a subset numbering at least a fixed 1/r fraction eventually admits the following twisting operation. A fixed finite menu M and a finite bit set B send each retained object to objects at height Kx, injectively in the starting object for each fixed menu and bit choice. Growth satisfies total(Kx) ≤ D total(x) eventually for fixed K,D > 0. For each retained object the family is described by a `RecordedPool`.

   The pool requires pre-switch cochain spaces, spanning first variations, an injection into the common relaxed space and places realizing all its nonzero linear functionals. After choice of a control section, independent tuples and compatible switch places, it must realize the resulting site classes. For the resulting bases it supplies a menu index, a Selmer fiber for every bit assignment, aligned bounded signed `EntryData` for every strict upper entry and additive equivalences with the observed full and quotient groups, commuting with the quotient map. See [SelmerPreCut.md](SelmerPreCut.md), [SelmerRelative.md](SelmerRelative.md) and [SelmerProportion.md](SelmerProportion.md) for the corresponding cochain and height assumptions. Neither a desired higher group nor success of an upper prescription appears in this input.

These arithmetic hypotheses, the interpretation of the records, and the construction of the permitted local profiles remain outside the formalization. Consequently these are conditional reductions of the manuscript's corollary.

## Deductions in Lean

* `enroll` derives arbitrary excess dimension at compatible parities. Even common h and even paired dimensions preserve the parity condition. The retained fraction gives a positive lower proportion of starting objects.
* `quotient_counts` takes an arbitrary target family and constructs sorted plans on 2 log₂ |Gₜ[1]| ordinary coordinates plus cₜ final coordinates. The common switch places, control section and tuples are chosen internally. [SelmerUpper.md](SelmerUpper.md) gives simultaneous upper congruences, and [SelmerLevels.md](SelmerLevels.md) explains the recovery of the corank and full quotient from them. Every coset of the controls has a successful assignment. For sufficiently large h the resulting finite count is

      #starts ≤ |M| · 2^(∑ₜ binom(|Iₜ| + h, 2)) · #successful objects.

* `quotient_proportion` transfers this to the real height liminf. `quotient_iff` and `level_iff` allow direct use of the weaker one-way `Parities` and `Realizations` hypotheses. For necessity the ordinary dimension is derived from each requested target. For sufficiency at finite levels Lean constructs a paired quotient with minimal corank, checks its exact coordinate count, and recovers the level group by lifting through the divisible kernel.
