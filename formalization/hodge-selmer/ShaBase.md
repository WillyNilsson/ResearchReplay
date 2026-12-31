# Alternating-pairing selection and the whole two-primary quotient

Source is [selmer.tex, Theorem `thm:shabase`](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L1371-L1388), especially [`eq:ctbits`](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L1553-L1561) and the [concluding proof](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L2029-L2060). The namespace is `Nilsson.ShaBase`.

## Pairing selection

Let V be any finite binary vector space, r its dimension and P any finite indexing set. Let Bᵤ be alternating pairings on V indexed by u in P → 𝔽₂. `BitLaw` requires only on linearly independent pairs x,y that

$$
 B_u(x,y)=B_0(x,y)+\sum_{p\in P}u_p\,\mathrm{bit}(p,x,y).
$$

`Separates` says some bit is nonzero for every such pair. The individual bit functions need no separate linearity assumptions. `balanced_iff` proves that separation is equivalent to exact cancellation of the signed evaluation sum on each independent pair. Distinct pairs may have dependent evaluations.

* `zero_count` and `radical_sum` apply to any finite balanced family Ω. At x ≠ 0, the number of pairings with x in the radical, times |V|, is exactly 2|Ω|. The total radical cardinality times |V| is exactly (3|V| − 2)|Ω|. The mean is strictly below 3 for a nonempty family.
* `restrict_radical` and `radical_parity` split off hyperbolic planes and prove radical dimension ≡ r mod 2. `Minimal` means radical dimension r mod 2.
* `even_proportion` and `odd_proportion` strengthen existence to a strict lower proportion of 1/3 for even r and 5/6 for odd r. `bit_minimal` gives the bit choice in the manuscript. These results also cover r = 0,1.

## Group deduction

For a minimal B, `Realization` takes a pointwise two-primary additive group G, a map V → G with image G[2], and a biadditive alternating pairing on G into an arbitrary additive group C. The pairing is left nondegenerate. On the image of V it must agree with B on exactly which pairs vanish. In the intended use G is the quotient of the two-primary Tate–Shafarevich group H by its divisible part. Neither G nor H is assumed finite.

`Realization.exponent` derives a uniform exponent for G by choosing detecting partners for the finitely many two-torsion representatives. `two_doubles` uses maximal order and alternation to produce two distinct nonzero doubles of order two whenever the exponent exceeds two. `Realization.lift_double` puts representatives of both in the radical, contradicting minimality. Thus `Realization.elementary` proves G = G[2] without assuming even dimension of G[2]. `Realization.radical_iff` identifies the kernel of V → G with the radical and `Realization.identify` gives an additive equivalence with a product of r − (r mod 2) copies of 𝔽₂.

`Lift` uses the full pointwise two-primary group H and a commuting diagram V → H → G in which V hits all of H[2]. `Lift.entire` proves H has the same elementary structure in the even case. Injectivity on two-torsion suffices and no finiteness of H is needed. When H is finite, `Lift.finite_entire` uses internal divisibility by two of the kernel of H → G to give the same conclusion for either parity.

`Data` adds this divisibility and the numerical Kummer inputs |V| = 2ᶜ |G[2]| and |ker(V → H)| = 2ᴿ, where c is the two-primary Selmer corank and R the Mordell–Weil rank. `Data.conclusion` proves c = r mod 2, the group assertions, R = 0 for even r, and R = r mod 2 when H is finite.

## Quantifiers and remaining inputs

`shabase` and `shabase_many` combine the bit hypotheses and the group deduction, allowing the groups and pairings to vary with u. `twist_count` and `twist_count_odd` count successful outputs from a finite family X of starting curves. They allow different binary spaces for different curves and require group data only for choices with minimal radical. For each fixed u the map into the finite output set Y must be injective. Different u may have colliding outputs. If the proved group conclusions imply the target predicate on each corresponding output, its count is at least |X|/3, and at least 5|X|/6 for an all-odd family.

The initial arithmetic family and its positive lower density, the cochain interpretation of the bit law, detection of every independent pair by the selected primes, Cassels–Tate duality, the two Kummer inputs, preservation of local conditions, the maps on curves and their height bounds all require arithmetic arguments. This is a conditional deduction inside `thm:shabase`.

## Reproduction

Lean 4.36.0, Mathlib v4.36.0.

```bash
lake build Nilsson.ShaBaseTransfer
```

All nine modules built (3,657 Lake jobs including cached dependencies). The axiom audit on all 41 theorems returned only `propext`, `Classical.choice`, and `Quot.sound`.
