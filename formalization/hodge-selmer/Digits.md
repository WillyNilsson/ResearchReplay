# High polar rank controls every digit

The manuscript in `research-notes/historical-problems/selmer-patterns/selmer.tex`, §8.1, lines 2988–3050, states Lemma 15 (`lem:digits`). Its full implication is formalized **conditional on the Janzer–Milićević tensor theorem** used there. All names below lie in `Nilsson.Digits`.

## Main declaration and scope

`digits_polynomial` in `Nilsson/AllDigits.lean` takes the external tensor theorem as a proposition-valued argument. Given d outputs and L+1 digits, there exists a rank cutoff R depending only on those two numbers. For every finite bit index set I, output index set D of size d, and family of integer multivariate polynomials Pᵢⱼ of total degree ≤ j+2 for 0 ≤ j ≤ L, assume that every nonzero binary coefficient vector a gives rank strictly above R for the combination of the polar forms of the Pᵢ₀ modulo two. Then for **every** z in (ℤ/2^(L+1))ᴰ there exists x in (ℤ/2)ᴵ with

    ∑ⱼ 2^j Pᵢⱼ(x̂) = zᵢ   modulo 2^(L+1) for every i.

The lift x̂ is coordinatewise 0 or 1. The manuscript's positive integer L is represented by L+1 in Lean, and its character conductor 2^ℓ by 2^(k+1). The quantifiers choose R before I, D, P and z. `digits` gives the same conclusion for the inductively defined bit polynomials on arbitrary finite binary vector spaces.

## Exact external input

`TensorInverse` in `Nilsson/Fourier.lean` says that for each order k+2 and real δ > 0 there is a bound r, uniform over finite binary vector spaces E, such that a multilinear tensor T with sign average at least δ satisfies `PartitionLe T r`. The output is curried in the last slot. The sign average is the uniform average of +1 at tensor value zero and −1 at value one. A partition decomposition is a sum of at most r terms, each a scalar multilinear form on a nonempty subset of the first k+1 slots times a dual-valued multilinear form on the remaining slots. The last variable is included via the dual. Different terms may use different partitions. This is the equal-input-space case of the analytic-to-partition-rank theorem cited in §8.1. It is an explicit hypothesis, independent of polynomial or surjectivity assertions. Its proof remains external.

The intermediate theorem `surjective_of_partitions` needs bounds only at k ≤ L and on the specific space E. With ε = 2^(−(L+1)d), the required sign thresholds are δₖ = ε^(2^(k+2)). Given the corresponding bounds r(k), the rank cutoff is max over 0 ≤ k ≤ L of (k+1)r(k). No numerical estimate for r(k) is built in.

## Verified proof path

| Lean file under `Nilsson/` | Main results |
| --- | --- |
| `Cube.lean`, `Degree.lean`, `BitPolynomial.lean` | `cube` iterates integer differences. `BitPoly.of_coordinates` translates the literal total-degree bound. `BitPoly.cube_dvd` and `phase_degree` prove the required divisibility of derivatives, including digits above the character conductor. |
| `Tensor.lean`, `AllDigits.lean` | `exists_top` constructs the multilinear tensor and proves its basepoint-independent evaluation and normalized diagonal identities. `exists_polar` and `polar_apply` construct and identify the bilinear polar form of every quadratic bit polynomial. |
| `Fourier.lean` | `missing_bias` and `surjective_of_bias_bound` prove finite inversion with sufficient bound 1 divided by the target cardinality. `frequency` and `character_phase` reduce each nonzero character to a weighted numerator with at least one odd coefficient. `bias_square`, `bias_cauchy`, and `tensor_bias` prove the sign average lower bound via iterated Cauchy–Schwarz. |
| `Digits.lean` | `poly_degree` and `eval_poly` prove the coordinate polynomial description. `rank_of_diagonal_zeros` applies Mathlib's Chevalley–Warning theorem on a lifted basis of the image of the polar map. The simultaneous diagonal zero on that span is unique. This bounds rank by the sum of arities of the scalar factors. `rank_of_partition` gives the resulting rank ≤ ℓr over every finite field. `difference_diagonal` and `polar_rank` identify and bound the polar combination in the binary setting. |
| `AllDigits.lean` | `surjective_of_partitions`, `digits`, and `digits_polynomial` assemble these steps, leaving only the external tensor theorem in the final conditional statement. |

The Chevalley–Warning argument replaces the support-density estimate in the handwritten proof. The result does not establish that the specific Selmer obstruction entries have the required degree and rank bounds. Obtaining those entries and verifying the hypotheses for the arithmetic application are separate steps.
