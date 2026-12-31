# Weighted elimination and joint prescription

The relevant text is Section 8.2 of `research-notes/historical-problems/selmer-patterns/selmer.tex` in the pinned snapshot, lines 3052–3077 and 3133–3168. The two modules `Nilsson/Weighted.lean` and `Nilsson/WeightedBridge.lean` use the namespace `Nilsson.Weighted`.

## Products and block inversion

For bit index type `B`, put `Bits B = B → ZMod 2` and `R n = ZMod (2^n)`. The predicate `Good f` for `f : Bits B → R n` asserts existence of integer multivariate polynomials `P j` with total degree at most `j` for each `j < n`, such that `f x` equals the residue of `∑ j < n, 2^j P j(x̂)`. Each bit in `x̂` is the integer 0 or 1. `Family A` imposes `Good` entrywise on a matrix family.

* `Good.single`, `Good.const`, `Good.add`, `Good.sub`, `Good.sum` and `Good.mul` prove closure under the indicated operations. A term with index at least the precision vanishes. The total degree of a product is bounded by the sum of the individual degrees.
* `Family.const`, `Family.sub`, `Family.mul` and `Family.pow` give the corresponding matrix operations including rectangular products over finite shared indices.
* `Good.reduce_eq` proves constancy modulo two. For a finite square block `A` at positive precision, `Family.unit` assumes `Family A` and invertibility at the zero bit vector after reduction modulo two. It derives invertibility at every bit vector to full precision by taking determinants and lifting the coprimality test from 2 to its power.
* For finite `B`, `Family.inv` proves that `x ↦ (A x)⁻¹` has the same weighted degree bound. A single exponent works for all bit assignments since the matrix family is a unit of a finite ring. This argument uses finite order in place of the manuscript's geometric series.
* `Family.schur` assumes the same invertible-block conditions and weighted families `C,D,E` of compatible sizes. It proves the bound for `D − C A⁻¹ E`, allowing arbitrary rectangular off-diagonal and residual blocks. Multiplying by any fixed test matrix preserves it by `Family.const` and `Family.mul`.

## Selected entries and the scale factors

Let the paper's `q = L+2`. The tested residual is **2M** modulo `2^(L+3)`. The representative of each entry of **M** is a natural number modulo `2^(L+2)`. For the selected entries only, this representative is even. The polynomial input to the all-digit lemma represents **M/2** modulo `2^(L+1)`.

* `affine_bits` determines any degree-at-most-one integer polynomial on the lifted bits from its values at the origin and the coordinate vectors. `affine_div_four` uses that interpolation to divide such a polynomial function by four when all its bit values are divisible by four.
* `Good.divide_four` assumes `Good f` at precision `n+3` on finitely many bits and pointwise divisibility of `f` by four in that ring. The theorem constructs integer polynomials `Q j` with `totalDegree ≤ j+2` for `j ≤ n`, giving `f x = 4 ∑ j ≤ n, 2^j Q j(x̂)` in the same ring. The two leading terms together have degree at most one. After dividing them, all other terms can simply be reindexed.
* `selected_entry` assumes the weighted bound on `2*M` at precision `n+3` and even `M`. It derives a degree-bounded expansion with `M ≡ 2 * (Selmer.value n Q x).val` modulo `2^(n+2)`, and equality of `M/2` and `Q 0(x̂)` modulo two.
* `joint_weighted` composes that result with `Nilsson.Selmer.joint_prescription`. Its hypotheses are `TensorInverse`, finite ordered plans and fibers as in `Joint.lean`, the weighted bound on the tested entries `2*M`, evenness of the selected `M`, supplied bilinear forms equal to the second differences of the actual integer halves `M/2` modulo two, sufficiently high rank of every nonzero binary combination of those forms, and the prescribed elementary entries modulo two. For a fixed number of selected entries and fixed `L` the rank threshold is uniform. It concludes the existence of a single bit assignment attaining `Plan.success` simultaneously. No expansion for the divided entries is stipulated.

The paper's arithmetic input is still required to construct the normalized cochain matrices with the starting weighted expansion, identify the block elimination and fixed tests with the abstract residual in each Selmer fiber, establish the first pairing and the rank hypothesis for the selected halves, and pass to positive proportions. The external analytic-to-partition-rank implication is explicit in the final joint theorem. The algebra of inversion and division does not need it.


## Joining the random-subspace theorem to the group deduction

The strongest implication is **`Nilsson.Weighted.joint_controls`** in [Nilsson/Realization.lean](Nilsson/Realization.lean). It uses the setting of §7.2 and §8.2, especially the extension to earlier rows at lines 3140–3156. It takes the independent Janzer–Milićević hypothesis `Digits.TensorInverse` and a finite ordered plan for each twist at depth q = L+2. The exponents and their pairing are part of the plans.

Lean chooses a dimension threshold n. For all finite binary spaces Wₜ of dimensions at least n and every symmetric bilinear b on the joint alternating controls satisfying bₜ(A,A) = Aₜ, Lean chooses a single sample ω of ordered independent vectors in every space. This choice precedes the bit set, the groups and the elimination data.

For this ω take any finite bit set B, a family Y of [Selmer fibers](Selmer.md) indexed by the bits and the twists, and a linear map f from the controls annihilating the sampled vectors to the bit space. The four remaining requirements are as follows.

1. Each selected 2M admits the weighted expansion modulo 2^(L+3).
2. The selected M are even.
3. For each selected strict upper entry (k,i) in twist t and each allowed pair of controls A,B, the mixed difference at zero in directions f(A), f(B) of the integer half Mₖᵢ/2, reduced modulo two, equals bₜ(A,B)(ωₜₖ,ωₜᵢ). This includes elementary test rows. Only the input column must be radical.
4. Elementary columns already have the prescribed upper entries modulo two.

Under these conditions a single bit assignment realizes `Plan.success` for every twist. The theorem supplies the full group equivalences and injective quotient maps. `upper` embeds the selected entries in the set of all strict upper entries. [Transfer.lean](Nilsson/Transfer.lean) proves `Nilsson.Obstruction.transfer_rank` by taking the support of a nonzero binary coefficient vector, mapping it into that set and using that restriction by a linear map cannot increase rank. [Lemma 13](Ramsey.md) supplies the simultaneous rank lower bounds. The weighted division argument constructs the polar forms and verifies their restrictions. The proof concludes by `Selmer.joint_prescription`.

This formulation derives both the needed ranks and the divided expansions. It does not assert that every large vector space or every b comes from arithmetic. Constructing the spaces, the switches realizing the chosen tuples, the starting pairing, the families Y and f, and proving requirements 1–4 for them are genuine external tasks. Passing to positive lower proportions, the necessity argument, the case q=1 in arithmetic and the interpretation of the quotient as Tate–Shafarevich are also outside this implication.
