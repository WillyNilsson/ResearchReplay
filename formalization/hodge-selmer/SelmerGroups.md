# Arbitrary finite two-group targets and point-group rank

These modules specialize the lower-proportion implication of [SelmerProportion.md](SelmerProportion.md) to the conclusion of `thm:allsha` in Section 8 of `research-notes/historical-problems/selmer-patterns/selmer.tex` at revision `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`. Build with `lake build Nilsson.TargetOutcome`. One additional Mathlib import is `Mathlib.GroupTheory.FiniteAbelian.Basic`.

## Main implication

`Nilsson.Hessian.all_groups` accepts a finite nonempty list J of arbitrary finite abelian groups Gₜ for which each element is killed by some power of two. It assumes `Digits.TensorInverse` and finds a uniform depth L for the implication `GroupTransfer G L`. The bound-specific version `group_transfer` accepts any L with 2^(L+2) killing all the groups and only requires this estimate if L > 0. For targets killed by four, `four_groups` proves the implication at L = 0 without any estimate.

The desired observation on each output y and twist t consists of a finitely generated abelian point group E and a modeled primary quotient H. The theorem gives a positive lower proportion of y with **all** the following properties simultaneously across t.

* E is finite and has integer rank zero.
* E has no nonzero points killed by two.
* H is additively isomorphic to Gₜ × Gₜ.

The coordinates appearing in the hypotheses are now canonically indexed by `Fin (2 * Nat.log 2 (Nat.card (Killed Gₜ)))`, with `Killed` denoting two-torsion. No ordered plans, pairing of indices, decomposition of the targets or implication from plan success to an arbitrary output predicate has to be supplied.

## Inputs and proof

1. `Nilsson.Selmer.common_power` bounds all exponents. `cyclic_powers` applies Mathlib's finite abelian group structure theorem, evaluates the exponent on the generators and proves the cyclic orders are positive powers of two. `ordered_model` doubles the cyclic factors and orders them lexicographically by exponent, index and copy. `killed_zmod` and `killed_product` count two-torsion, `Model.card` proves the exact width, and `plan_exists` transports the plan to this canonical finite index type. Trivial groups give empty plans.
2. `Hessian.ObservedPool` uses the pre-switch data, availability of places, compatible local and post-switch signed families of `Pool` as before. After selection, one menu choice has to work uniformly in the bits. The final field gives `Selmer.Identification` for every assignment and twist. This identifies the modeled quotient of the fiber with H and supplies a homomorphism κ from E to the fiber's primary group, mapping into the kernel of its projection π, such that κ(x) = 0 implies x is twice a point. This last condition is the relevant part of Kummer exactness. For a map to the infinite-level group it needs justification about rational two-primary torsion in the arithmetic application.
3. `Selmer.observe` uses the proven injectivity of π at success to deduce that E is two-divisible. `finite_of_doubling` rules out a nonzero free summand using the finitely generated structure theorem, and `point_conclusion` deduces rank zero and injectivity of doubling. The quotient identification and target isomorphisms give the exact double. `ObservedPool.pool` therefore supplies the previously external target implication.
4. The remaining height and multiplicity hypotheses are as in [SelmerProportion.md](SelmerProportion.md). One needs a starting positive lower proportion, eventual bounded total growth under a fixed height rescaling, and twist maps injective at each fixed menu and bit assignment. The real-height limit is a Lean conclusion.

The arithmetic production of actual curve families with these data, the passage from local parity compatibility to such families, and necessity in the manuscript remain external to these implications.
