# Perfect alternating pairings on finite abelian two-groups

This closes the group-theoretic classification in the last sentence of `thm:allsha`, Section 8 of `research-notes/historical-problems/selmer-patterns/selmer.tex` at revision `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`. Build with `lake build Nilsson.PlaneOutcome`. The namespace is `Nilsson.Symplectic`.

## Classification

`rational_classification` proves that a finite abelian group H in which every element has two-power order admits a perfect alternating pairing into ℚ/ℤ **if and only if** H is isomorphic to G × G for some finite abelian group G. Lean represents ℚ/ℤ by `QZ`, the quotient of ℚ by the integer multiples of 1. A pairing is biadditive, vanishes on the diagonal, and induces a bijection from H to the additive characters valued in this quotient. The cyclic target version `classify` works with ℤ/2^q for every 2^q annihilating H. The forward direction `Perfect.isDouble` allows an arbitrary abelian target of the perfect pairing. These are unconditional finite-group theorems.

* `dual_exists` constructs symmetric self-duality of an arbitrary finite abelian group killed by 2^q into ℤ/2^q. It uses the cyclic decomposition from [SelmerGroups.md](SelmerGroups.md), embeds each cyclic factor into the larger target, and proves injectivity and surjectivity by evaluation on its generators.
* For a perfect pairing into C, `Perfect.factor` proves every character factors through any injection ℤ/2^q → C by comparing self-dualities on the finite domain. This avoids assumptions about other torsion in C.
* `split_plane` and `extract` choose a pair x,y whose pairing value has maximal order 2^q, use that value to embed the cyclic group, and factor the two associated characters. The resulting two-coordinate projection has an explicit section with orthogonal kernel. `Split.equiv` and `Split.perfect` give a product decomposition and a perfect pairing on the kernel. `decompose` proceeds by strong induction on cardinality.
* Conversely, `SelfDual.symplectic` constructs the alternating pairing by subtracting the two cross terms. `double_perfect` transports it to any double. `rational_torsion` identifies the subgroup of ℚ/ℤ killed by n with ℤ/n via a ↦ a/n for all n > 0. `Perfect.change` transports the pairing and its perfection to this target.

## Height application

`exact_width` identifies the required number of coordinates with the dimension of H[2]. `exact_all` accepts the desired finite abelian two-groups Hₜ themselves with perfect alternating pairings, then derives the conditional positive lower proportion of observations with those exact quotient groups, finite point groups, zero rank and no rational two-torsion. The assumptions on the arithmetic families and height limit are those in [SelmerGroups.md](SelmerGroups.md), with width computed from Hₜ itself. `exact_transfer` takes any valid exponent bound 2^(L+2), assuming `Digits.TensorInverse` if L > 0. `exact_four` at L = 0 requires no such estimate. This implication still needs arithmetic realization and does not prove the number-theoretic theorem.
