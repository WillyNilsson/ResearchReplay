# Selmer groups over quadratic extensions

The source is `research-notes/historical-problems/selmer-number-fields/fields.tex`, Section `sec:basechange` at commit `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`.

## Lemma `fairbits`

Lines 1680–1686 state the sign law for independent pairs. The finite translation argument in the paragraph “The sign test” and the final implication in “Counting the bits” are formalized in `Nilsson/FairBits.lean`.

* `Nilsson.local_sign_surjective` takes finite sets of places `P` and characters `I`, arbitrary vector spaces `H v` over a field, bilinear forms `B v` with injective left-to-dual maps and a linearly independent family `χ : I → ∀ v, H v`. It proves surjectivity of `t ↦ (∑ v, B v (χ i v) (t v))ᵢ`. Testing on vectors supported at one place proves injectivity of the combined dual map. The independent character restrictions then give independent functions. Mathlib's `span_flip_eq_top_iff_linearIndependent` converts this into spanning, hence surjectivity.
* `Nilsson.weighted_fair_bits` specializes to `ZMod 2`. Take finite local lift types `Y v`, permutations `move v t` of each type, local bits `bit v y i` changing under `move v t` by `B v (χ i v) t`, and any real weight on the product of lifts invariant under simultaneous moves. For every prescribed pattern `η`, the total weight of tuples with `(∑ v, bit v (y v) i)ᵢ = η` equals the entire weight divided by `2 ^ Fintype.card I`. The finite indices for the products have decidable equality. No freeness or transitivity is assumed. The proof explicitly permutes the lift product to carry one pattern to another.
* `Nilsson.partition_limit` treats finitely many disjoint pieces with arbitrary target bounds. For a family of real masses over an arbitrary filter, if the total tends to the sum of those bounds and each piece eventually exceeds every strictly smaller real number, each mass tends to its own bound.
* `Nilsson.fair_bits_limit` takes real masses indexed by patterns `I → ZMod 2`, a total tending to `T`, and for each `a < T` and pattern an eventual lower bound `a / 2 ^ Fintype.card I`. Each pattern tends to `T / 2 ^ Fintype.card I`.

The local cup-pairing nondegeneracy and existence of suitable joint restrictions are inputs. Arithmetic work remains in constructing and counting oriented lifts, proving the cochain identity `eq:basesign`, checking that lift classes have the prescribed translation law and weights, and transporting local masses into global lower bounds. The latter requires the compact orbit sieve, Tamagawa and stabilizer factors, tail control, and the unseparated count from `pairlaw`. The two proved implications do not by themselves establish these arithmetic inputs.

## Equation `eq:basechars` and Theorem `basechange`

The relevant paragraphs are at lines 1625–1673 and 1877–1890. The files are `Nilsson/BaseChars.lean` and `Nilsson/BaseChange.lean`. All vector spaces here are finite over `ZMod 2`. Write `C` for the bilinear pairing on `W` and `rad C = ker C` for its left radical. `Nilsson.pairingSign` sends zero to 1 and one to −1. `Nilsson.independentPairCount C t` counts ordered pairs `x,y` satisfying `LinearIndependent (ZMod 2) ![x,y]` and `C x y = t`, as a real sum of indicators.

* `Nilsson.sum_pairing_sign C` gives the double sum of signs as `|rad C| |W|`. The proof translates the second summation variable by a vector with pairing one whenever the corresponding functional is nonzero.
* `Nilsson.signed_pairs_split C alt` assumes `C x x = 0` for all `x` and expresses the same sum as `1 + 3 (|W| − 1) + independentPairCount C 0 − independentPairCount C 1`. The proof derives the complete criterion for dependence over the field of two elements and counts the dependent contribution.
* `Nilsson.basechange_characters` assumes a natural `b`, a linear endomorphism `σ` of `V`, an injective linear `res : W → V` and linear `cor : V → W` satisfying `res (cor v) = v + σ v`, `|Fix σ| = 2^b |W|`, and `range cor = rad C`. The proof identifies the kernel of corestriction with the fixed group and proves both equalities in `eq:basechars`. In particular `|V| = 2^b |W| |rad C| = 2^b ∑ x, ∑ y, pairingSign (C x y)`.

`Nilsson.QuadraticData` makes the stronger arithmetic setting explicit for the conditional average theorem. Each datum has spaces `S,W,V`, an index sum `b`, a linear `σ` on `V`, an alternating bilinear `C` on `W`, injections `inc : W → S` and `res : S → V`, and `cor : V → W`. The imposed equalities are `range res = Fix σ`, `res (inc (cor v)) = v + σ v`, `dim S = b + dim W` and `range cor = rad C`. The space `S` represents the sum-condition group. `Nilsson.QuadraticData.fixed_order` derives the fixed cardinality from this information. `Nilsson.QuadraticData.total_order` gives the signed decomposition of the whole cardinality. `Nilsson.QuadraticData.outside_order` counts the complement of the fixed group by subtraction.

`Nilsson.basechange_limits` allows any family of such data indexed by a type `A`, any filter of cutoffs and any real linear averaging functionals on `A → ℝ`. Write `w = 2^b` and `pᵢ = w * independentPairCount C i`. Its four analytic assumptions are

1. The average of `w` tends to `G`.
2. The average of `w (|W| − 1)` tends to 2.
3. The sum of the two averages of `pᵢ` tends to a real `T`.
4. Each of the two averages eventually exceeds every real number below `T/2`.

The proof uses `partition_limit` to obtain convergence of both pieces, cancels their difference, and gives the three limits `G + 6`, `G + 2` and `4` for `|V|`, `|Fix σ|` and the number outside the fixed subspace. This conclusion requires no numerical value for the total pair moment `T`.

Application to the manuscript still needs the Galois-cohomological interpretation and the restriction and duality statements, Kramer's image theorem, proof of the norm-index expectation `G = G_L`, the single-class and total-pair moment laws with the indicated weights, and the separated lower bounds described above. The theorem applies directly to the nonexceptional family. Negligibility of curves with ground-field rational two-torsion and the passage back to all curves remain external. The Lean results establish a conditional implication and finite identities.
