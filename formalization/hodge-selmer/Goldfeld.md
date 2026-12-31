# Goldfeld — the four-corner integral test and the vertical pairing

The source is `research-notes/historical-problems/goldfeld/twists.tex` at `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`. The main target is the proof of Theorem 16 (`thm:square`), §§10.1–10.4, lines 3840–4187. This includes the finite weighted argument from Lemma 11 (`lem:towerstep`, lines 2035–2199), used again in §10.4. The resulting label criterion is (P2) of Theorem 5 (`thm:pairedtest`, lines 714–732). The results below prove algebraic and finite implications. The density-one conclusion of Theorem 16 remains open in this development.

All names below have prefix `Nilsson.Goldfeld.`. Each source is in `Nilsson/`.

## Main conditional result

`GoldMain` proves `Dyadic.vertical_test_mass` for every 2-adic unit u, every nonempty finite old fiber G, and arbitrary finite outside and conditional draw spaces. The theorem gives a lower bound on the **unweighted mass of pairs passing an actual integral test**. For each such pair it requires a choice in each of four given windows, the stacked four-corner labels in ℒ, their C-images in the full Weil-dual lattice, and reduction of the switched polar to one. The theorem constructs this test from matched integral data on the retained pairs.

Choose an integer r ≥ 1 and positive τ,B. Suppose the initial pool of successful horizontally matched witnesses has total mass between τ and M. Each of the two zero-inertia colors must occupy at least a 1/r fraction of each witness's initial window. Set c = τ/(4r), e₀ = c²/(8B(M+c)). For sufficiently large n, take k = 4rn. Under the comparison hypotheses below, the mass passing the test is at least

$
\frac{c^2}{2 B (2r)^k} - \varepsilon .
$

Here ε is an upper bound on the unweighted matched-pair mass excluded from the arithmetic transfer assumptions. The result gives a positive bound as soon as ε is smaller than the first term. No statistical independence of the chosen witness and its edge data is required.

* Each initial window s and zero set z must satisfy |s| ≥ 2r and |z| > 2k. On the paired law, the successful one-draw tags have at least n occurrences of each color in J. The chosen cochain tag must identify f and W exactly. Tags at given outside data belong to a fixed finite set admitted by the reference equations before sampling J.
* The homogeneous reference spaces are finite and their mean squared size is at most B. The difference between the paired one-draw weighted mass and the initial weighted mass is at most c. The second draw before selecting its tag satisfies the upper edge estimate below with error at most e₀. On paired successes the comparison window and zero set obey k ≤ |z| and |s| ≤ 2r(|z|+1−k), supplying the bound (2r)^k on the weight.
* The cochains satisfy the integral CM action and boundary inputs below. For retained hits, the specified support, old frequencies, character comparisons and transfer to the four windows hold. In particular the implication from affine span to occurrence on the right ray labels is an arithmetic input.

## Lattice and pairing

| Module | Main names | Scope |
|---|---|---|
| `GoldSquare` | `S1.coordinates`, `corners_mem`, `S1.piMul`, `S1.horiz`, `S1.vert` | Explicit integral parametrization of (S1) in both directions. The lattice is a submodule, stable under multiplication by π and both sign switches. |
| `GoldBasis` | `displayed_basis`, `four_mem`, `two_fails` | Existence and uniqueness of coefficients in the displayed four-column basis over pairs representing O[π]. Four times the standard lattice lies in ℒ. Twice the standard lattice fails the inclusion whenever there is a binary residue map. |
| `GoldDual` | `S2`, `duality`, `regular_image_eq_dual` | The displayed pairing formula and the equality Cℒ = ℒ♯ for the sum Weil form over every finite regular fiber. |
| `GoldPolar` | `effective_trace`, `regular_S3`, `Label.polar_eq`, `P2` | The trace calculation over the field, its reduction (S3), then the binary determinant under constant second-coordinate sum. |
| `GoldMatch` | `Row.stack_mem_iff`, `four_corner_test` | Given horizontally matched rows (S4), vertical equality of the actual functions f and W from (S6) is equivalent to membership in ℒ. Four matches with distinct nonzero label differences give integral columns and polar one. |
| `GoldDyadic` | `Dyadic.residue`, `Dyadic.ramified`, `Dyadic.square_test` | Specialization to the actual ℤ₂ inside ℚ₂ for every 2-adic unit u and arbitrary finite fiber G. |

In the general statements the ambient coefficient field K has characteristic zero. The subring O corresponds to ℤ₂. An element a + πb is encoded by the ordered pair (a,b), with π² = 2u built into the formulas. The form is normalized by [1,π]. `Ramified O u` means that u and (u−1)/2 are integral, and both u and 1−2u are nonzero with integral inverses. For matching, the reduction homomorphism ρ to the binary field has kernel 2O. The dyadic specialization discharges these hypotheses.

The reverse inclusion in duality is proved directly. For a rational y, test u²[x,Cy] against the eight O-parameters of `corners`. The last four tests and the two units recover integral entries first at corners 11, 10 and 01, then at 00. The remaining half-differences and the divided carry follow from all eight tests. Testing on one old regular component at a time proves the reverse inclusion for the whole sum. No determinant, covolume or prior integrality of y is assumed.

## Cochains and the common reference bound

In `GoldCochain`, `Horizontal.S7` derives dV = η ∪ f by cancelling 2 **before** reduction. For each pair of elements γ and δ and index i the integral real-coordinate equations have linear part s(γ)a + 2t(γ)b on the permuted index of δ. The second sample has the extra factor 1−2η(γ), and ρ(s(γ)) = 1. Its binary switch in (S7) is ρ ∘ η. The hypotheses allow arbitrary permutations at each γ. The proof needs only the indicated equations, so the abstract domain need only carry multiplication. Given also dH = κ ∪ χ as in (S4), `Horizontal.diff_cocycle` shows that differences of W for fixed f are actual regular cocycles. `sum_character` gives the character H + H′, and `SplitEquations.V_row` and `W_row` derive the split rows.

In `GoldBudget`, `Reference.Candidate` admits either the split equations and (S5) or simultaneous local zeros of f,W at each split position. The choice can differ between candidates. At every inert position it assumes zero inertia for f,V and the second inertia H = χ(F) as in (R5). A common additive subgroup imposes other support requirements on both cochains. `Reference.space` imposes the homogeneous split equations, zero inert inertia and the cocycle law in that subgroup. For fixed f, subtracting any one W in its fiber embeds all possible W into that same space. `Reference.budget` therefore bounds **all distinct matching pairs** by the square of the cardinality of this space, assuming only its finiteness. The space is fixed before sampling any exceptional set.

The strengthened version in `GoldLocal` and `GoldGeometry` starts with the integral action c + πv and the boundary equation `eq:towerloc` multiplied by two. `CMAction.differential` derives the second differential from the imaginary-coordinate equation when v reduces to zero or G is a singleton. At split places write v = 2w. `Boundary.split_rows` uses that w reduces to zero or G is a singleton. This is the explicit condition for passing from an individual coordinate to the augmentation in the second row. At inert places G is a singleton and both u and v reduce to one. `Boundary.inert_rows` derives zero inertia for f, the relation H = χ(F), and **V = 0 on inertia**. The last identity uses the matched imaginary residues at both inertia and Frobenius, subtracts the two imaginary equations, cancels two and reduces. `IntegralCandidate.candidate` and `Geometry.rows` supply the reference and retained rows, respectively. `Comparison.integral_test` combines these results with a positive numerical saving.

## From sampling to the four positions

* `GoldSample` proves `Sample.centered_second_moment` by counting subsets containing one or two prescribed elements. For a finite alphabet C, when each color occupies at least a 2n/k fraction of the window, k ≥ 2, n > 0 and n² ≥ 2|C|k, `Sample.balanced_half` shows that at least half the k-sets contain n or more of every color. `Sample.weighted_half` applies this to the zero set.
* `GoldInitial` accounts for the uniform choice of the designated prime before sampling J. `Sample.Frequent.initial_bounds` bounds the combined success mass between 1/(2r) and 1, and `Sample.Frequent.weight_bound` bounds the binomial weight by (2r)^k. `Sample.Pool.bounds` averages over witnesses chosen before either designation.

* `GoldCollision` proves `weight_average` for exactly the binomial weight of `eq:toweromega`, including zero weight when the zero set is too small. `Window.budget`, `Window.cauchy` and `Reference.vertical_collision` give the weighted bound of `eq:towerbudget` and the collision estimate for arbitrary finite outside laws and candidate sets.
* `GoldDraw` proves `Draw.loss` and `Window.vertical_pair`. Let B > 0 bound the outside mean of the squared homogeneous reference cardinalities. Let the weighted success mass be in [c,M] with c ≥ 0, and let L > 0 bound weights on accepted pairs. Each success has at least n positions of each color on J. For every subset s of J and every first draw, the second unconditioned draw agrees there on the edge bits with mass at most 2^(−|s|) + e, for e ≥ 0. For two independent conditional draws, the **unweighted** mass of successes with the same tag and both colors toggled is at least (c²/B − 2(2^(−n) + e)M)/L. No independence of success from the edges is assumed.
* `GoldSpan` proves `Sites.LocalPair.spans` and `separated_square`. The common χ must retain both values. (S5) gives the common homogeneous and inhomogeneous terms, with a change of one in the second row coefficient at toggles and vanishing χ there. (R5) controls inert positions. The two independent arithmetic character inputs in `Sites.EdgeControl` are stated for **all** characters of the specified support. A small character trivial at the large split positions and unramified on the inert list must have zero inertia and constant Frobenius value at toggles. In addition one either has the normalizing twisting character with the specified rows or excludes homogeneous characters with constant split inertia one and zero inert inertia. Both first-draw colors then contradict every affine relation H + H′ = aχ + b on the large split list.
* `GoldVertical` connects these conclusions. `Window.hit_of_pos` extracts two actual successful draws whenever the preceding raw mass is positive. `Draw.Hit.test` takes their actual cochain tags (`Tagged`) and `Transfer` data. The latter consist of the character and local row inputs, support, retention of the old χ values, identification of changed edges with toggles of the indicated color, and transfer of each retained label into each of four given windows. The conclusion constructs a position in every window, proves membership in the lattice and its Weil dual, and obtains polar one for the two differences, with identity conjugations in (P2).
* `GoldStage` proves `Comparison.mass_lower` and `Comparison.square_test` for separate witness and paired laws with explicit projection error. `GoldCutoff` proves `exists_cutoff`, `Cutoff.frequent` and `Cutoff.positive_mass`. It suffices to take n ≥ 16r with 2^(−n) ≤ e₀. The choice is uniform before taking any height limit. `GoldMain` then accounts for exceptional pairs via `Window.discard`.

## Remaining handwritten work

The arithmetic realization of the Tate lattice, its isogeny, the dual polarization, the rational local conditions and the rank estimate (P3) are external. The proofs start from the specified integral cochain equations and horizontal matches. They do not construct the twists, prove the prime comparison or small-character estimates, establish Smith's moment input, or prove the initial witness frequencies and the comparison of the two sampling laws. The geometry of the actual CM action, including the stated scalar or singleton conditions, still has to be checked for the arithmetic samples. In particular, transfer into the four prescribed windows on the correct ray label is an explicit hypothesis. Converting the finite bounds to densities, checking the split-test masks, and Theorem 5's analytic contradiction are still required.

## Reproduction

Run in the shared project with Lean 4.36.0 and Mathlib v4.36.0. The two terminal imports cover all nineteen modules.

```bash
cd formalization/hodge-selmer
lake exe cache get Mathlib.NumberTheory.Padics.RingHoms
lake build Nilsson.GoldMain Nilsson.GoldBasis
```

The two-target build succeeded with 4,185 Lake jobs including cached dependencies. All 41 selected declarations in this series reported only `propext`, `Classical.choice` and `Quot.sound`.
