# From joint Selmer controls to positive lower proportion

These implications formalize the counting step of Sections 7–8, especially the end of the sufficiency argument of `thm:allsha` in `research-notes/historical-problems/selmer-patterns/selmer.tex` at revision `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`. Build with `lake build Nilsson.CosetResult`. The namespace is `Nilsson.Hessian`.

## Fixed starting curve

Let J be the finite nonempty twist list and P the ordered plans for exponents bounded by 2^q, where q = L + 2. Choose a sufficiently large h, and write nₜ = |Iₜ| + h for the old dimensions. Define

    cost I h = 2^(∑ t, nₜ.choose 2).

`encode_bijective` identifies an alternating form over the binary field with its strict upper triangle. `controls_card` deduces that the control space has exactly this size.

`joint_bit_density` proves `DenseSuccess P` in the setting of [SelmerPreCut.md](SelmerPreCut.md), adding the exponent hypothesis `EntryData.Bounded` on each post-switch cochain domain (annihilation by 2^(q+1)). This enables translation of the elimination data by **every** bit assignment c. For one common control section f, tuple and list of first-switch places, each coset c + range(f) contains a bit assignment simultaneously realizing every prescribed plan. Lean chooses a witness for each c and injects the bit set into the product of the controls with successful assignments. Thus the number of successful assignments is at least 2^|B| / cost I h, independently of the size of the bit index set B.

## Finite transfer and the height limit

`Pool` specifies the arithmetic input for one starting curve x. It supplies the pre-switch data, spanning, injective common localization and a supply of places for every nonzero functional. After any right inverse f, independent tuple and first-switch places satisfying `Across`, it supplies compatible sites. For any compatible basis it must realize a post-switch family of groups and signed cochain entries with matching characters and the exponent bound above. A single menu choice m may depend on x and these choices, and must work uniformly in the bits. The final field requires that success in these groups implies the target property for that twist. It does not assert existence of successful bits.

For finite input and output sets X and Y, `joint_counts` takes these pools and a map tw(x,m,c) into Y. The finite nonempty menu M and the bit index set B are common. The only required injectivity is in x at fixed m and c. Using `ShaBase.aggregate`, the result is

    |X| ≤ |M| · cost I h · |{y in Y satisfying the target}|.

`joint_height` proves `HeightConclusion P` with real heights tending to infinity. Assume positive lower proportion of X(x) relative to an eventually positive total N(x), eventual |Y(x)| ≤ N(x), and eventual N(xK) ≤ D N(x) for fixed K,D > 0. For every sufficiently large x, the finite transfer data must send X(x) into Y(xK) with B, M and h fixed. Then the liminf of the target count divided by N(x) is positive. `height_transfer` applies the bound at x/K to control every sufficiently large height.

All three joint results require `Digits.TensorInverse` if L > 0. `four_bit_density`, `four_counts` and `four_height` are the corresponding results at q = 2 with no tensor estimate assumed.

The target here is an abstract predicate. Applying the result to curves still needs the starting positive proportion, realization of the arithmetic pools, bounded height distortion and growth, and identification of the modeled groups and kernel with the claimed arithmetic invariants. The result does not derive these from local parity compatibility or prove necessity in `thm:allsha`.
