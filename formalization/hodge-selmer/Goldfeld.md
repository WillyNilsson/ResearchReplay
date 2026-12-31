# Goldfeld — the four-corner integral test and the vertical pairing

The source is `research-notes/historical-problems/goldfeld/twists.tex` at `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`. The main target is the proof of Theorem 16 (`thm:square`), §§10.1–10.4, lines 3840–4187. This includes the finite weighted argument from Lemma 11 (`lem:towerstep`, lines 2035–2199), used again in §10.4. The resulting label criterion is (P2) of Theorem 5 (`thm:pairedtest`, lines 714–732). The results below prove algebraic and finite implications. The density-one conclusion of Theorem 16 remains open in this development.

All names below have prefix `Nilsson.Goldfeld.`. Each source is in `Nilsson/`.

## Lattice and pairing

| Module | Main names | Scope |
|---|---|---|
| `GoldSquare` | `S1.coordinates`, `corners_mem`, `S1.piMul`, `S1.horiz`, `S1.vert` | Explicit integral parametrization of (S1) in both directions. The lattice is a submodule, stable under multiplication by π and both sign switches. |
| `GoldDual` | `S2`, `duality`, `regular_image_eq_dual` | The displayed pairing formula and the equality Cℒ = ℒ♯ for the sum Weil form over every finite regular fiber. |
| `GoldPolar` | `effective_trace`, `regular_S3`, `Label.polar_eq`, `P2` | The trace calculation over the field, its reduction (S3), then the binary determinant under constant second-coordinate sum. |
| `GoldMatch` | `Row.stack_mem_iff`, `four_corner_test` | Given horizontally matched rows (S4), vertical equality of the actual functions f and W from (S6) is equivalent to membership in ℒ. Four matches with distinct nonzero label differences give integral columns and polar one. |
| `GoldDyadic` | `Dyadic.residue`, `Dyadic.ramified`, `Dyadic.square_test` | Specialization to the actual ℤ₂ inside ℚ₂ for every 2-adic unit u and arbitrary finite fiber G. |

In the general statements the ambient coefficient field K has characteristic zero. The subring O corresponds to ℤ₂. An element a + πb is encoded by the ordered pair (a,b), with π² = 2u built into the formulas. The form is normalized by [1,π]. `Ramified O u` means that u and (u−1)/2 are integral, and both u and 1−2u are nonzero with integral inverses. For matching, the reduction homomorphism ρ to the binary field has kernel 2O. The dyadic specialization discharges these hypotheses.

The reverse inclusion in duality is proved directly. For a rational y, test u²[x,Cy] against the eight O-parameters of `corners`. The last four tests and the two units recover integral entries first at corners 11, 10 and 01, then at 00. The remaining half-differences and the divided carry follow from all eight tests. Testing on one old regular component at a time proves the reverse inclusion for the whole sum. No determinant, covolume or prior integrality of y is assumed.

## Cochains and the common reference bound

In `GoldCochain`, `Horizontal.S7` derives dV = η ∪ f by cancelling 2 **before** reduction. For each pair of elements γ and δ and index i the integral real-coordinate equations have linear part s(γ)a + 2t(γ)b on the permuted index of δ. The second sample has the extra factor 1−2η(γ), and ρ(s(γ)) = 1. Its binary switch in (S7) is ρ ∘ η. The hypotheses allow arbitrary permutations at each γ. The proof needs only the indicated equations, so the abstract domain need only carry multiplication. Given also dH = κ ∪ χ as in (S4), `Horizontal.diff_cocycle` shows that differences of W for fixed f are actual regular cocycles. `sum_character` gives the character H + H′, and `SplitEquations.V_row` and `W_row` derive the split rows.

In `GoldBudget`, `Reference.Candidate` admits either the split equations and (S5) or simultaneous local zeros of f,W at each split position. The choice can differ between candidates. At every inert position it assumes zero inertia for f,V and the second inertia H = χ(F) as in (R5). A common additive subgroup imposes other support requirements on both cochains. `Reference.space` imposes the homogeneous split equations, zero inert inertia and the cocycle law in that subgroup. For fixed f, subtracting any one W in its fiber embeds all possible W into that same space. `Reference.budget` therefore bounds **all distinct matching pairs** by the square of the cardinality of this space, assuming only its finiteness. The space is fixed before sampling any exceptional set.

## From sampling to the four positions

* `GoldCollision` proves `weight_average` for exactly the binomial weight of `eq:toweromega`, including zero weight when the zero set is too small. `Window.budget`, `Window.cauchy` and `Reference.vertical_collision` give the weighted bound of `eq:towerbudget` and the collision estimate for arbitrary finite outside laws and candidate sets.
* `GoldDraw` proves `Draw.loss` and `Window.vertical_pair`. Let B > 0 bound the outside mean of the squared homogeneous reference cardinalities. Let the weighted success mass be in [c,M] with c ≥ 0, and let L > 0 bound weights on accepted pairs. Each success has at least n positions of each color on J. For every subset s of J and every first draw, the second unconditioned draw agrees there on the edge bits with mass at most 2^(−|s|) + e, for e ≥ 0. For two independent conditional draws, the **unweighted** mass of successes with the same tag and both colors toggled is at least (c²/B − 2(2^(−n) + e)M)/L. No independence of success from the edges is assumed.
* `GoldSpan` proves `Sites.LocalPair.spans` and `separated_square`. The common χ must retain both values. (S5) gives the common homogeneous and inhomogeneous terms, with a change of one in the second row coefficient at toggles and vanishing χ there. (R5) controls inert positions. The two independent arithmetic character inputs in `Sites.EdgeControl` are stated for **all** characters of the specified support. A small character trivial at the large split positions and unramified on the inert list must have zero inertia and constant Frobenius value at toggles. In addition one either has the normalizing twisting character with the specified rows or excludes homogeneous characters with constant split inertia one and zero inert inertia. Both first-draw colors then contradict every affine relation H + H′ = aχ + b on the large split list.
* `GoldVertical` connects these conclusions. `Window.hit_of_pos` extracts two actual successful draws whenever the preceding raw mass is positive. `Draw.Hit.test` takes their actual cochain tags (`Tagged`) and `Transfer` data. The latter consist of the character and local row inputs, support, retention of the old χ values, identification of changed edges with toggles of the indicated color, and transfer of each retained label into each of four given windows. The conclusion constructs a position in every window, proves membership in the lattice and its Weil dual, and obtains polar one for the two differences, with identity conjugations in (P2).

## Remaining handwritten work

The arithmetic realization of the Tate lattice, its isogeny, the dual polarization, the rational local conditions and the rank estimate (P3) are external. The proofs start from the specified integral cochain equations and horizontal matches. They do not construct the twists, prove the prime comparison or small-character estimates, establish Smith's moment input, or prove the one-draw success and frequency estimates. In particular, transfer into the four prescribed windows on the correct ray label is an explicit hypothesis. Converting the finite bounds to densities, checking the split-test masks, and Theorem 5's analytic contradiction are still required.

## Reproduction

Run in the shared project with Lean 4.36.0 and Mathlib v4.36.0. The two terminal imports cover all eleven modules.

```bash
cd formalization/hodge-selmer
lake exe cache get Mathlib.NumberTheory.Padics.RingHoms
lake build Nilsson.GoldVertical Nilsson.GoldDyadic
```

The two-target build succeeded with 4,169 Lake jobs including cached dependencies. All 22 selected declarations in this series reported only `propext`, `Classical.choice` and `Quot.sound`.

