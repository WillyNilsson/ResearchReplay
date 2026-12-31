# Finite rank estimate

This is the finite counting step for the infinitely-many-twists argument. It is independent of the Paterson lower bound. The source file is `Nilsson/Count.lean`. All results live in the `Nilsson` namespace.

Let `𝕜` be a finite field with `q = Nat.card 𝕜`. Let `V` and `W` be finite additive commutative groups equipped with modules over `𝕜`. Write `m = min (finrank 𝕜 V) (finrank 𝕜 W)` and `n = max (finrank 𝕜 V) (finrank 𝕜 W)`. Let `N` count all linear maps `f : V →ₗ[𝕜] W`. Let `B` count those satisfying `finrank 𝕜 (LinearMap.range f) < m`.

| Lean declaration | Quantifiers and result |
| --- | --- |
| `Nilsson.uniform_rank_bound_projective 𝕜 V W` | For all such spaces, `B * (q - 1) * q ^ n ≤ N * (q ^ m - 1)`. |
| `Nilsson.uniform_rank_bound 𝕜 V W` | For all such spaces, `B * q ^ Nat.dist (finrank 𝕜 V) (finrank 𝕜 W) ≤ N`. |
| `Nilsson.kernel_family_bound` | For finite `𝕜`, finite `V`, arbitrary `W`, a finite parameter space `L` over `𝕜`, and linear `e : L →ₗ[𝕜] V →ₗ[𝕜] W` with `a ↦ e a x` surjective for every nonzero `x`, let `bad : L → Prop` imply `finrank 𝕜 (LinearMap.range (e a)) < finrank 𝕜 V` at each `a` with `bad a`. Then `Nat.card {a // bad a} * (q - 1) * Nat.card W ≤ Nat.card L * (Nat.card V - 1)`. |

The proof of the family estimate chooses a nonzero kernel vector `x a` for each bad parameter and a section `s v` of evaluation at each nonzero vector `v`. The map from triples `(a, c, w)`, with `a` bad and `c ≠ 0`, to pairs `(a + s v w, v)` for `v = c • x a` is injective. Evaluation at the second component recovers `w`, subtraction recovers `a`, and the nonzero chosen vector determines `c`. This counts all nonzero multiples on each chosen line. Surjectivity of evaluation for all linear maps follows by a rank-one construction. When the domain is larger, the same count applies to the transposed maps. Mathlib gives equality of the ranks of a linear map and its transpose, the dimension of a dual, and the cardinality of a finite vector space.

The two uniform statements use exact natural-number arithmetic. Since the zero map exists, `N > 0`. Under uniform sampling, division by `N` therefore yields failure probability at most `(q^m - 1) / ((q - 1) * q^n)`, hence at most `q^(-(n-m))`. The latter specializes to the requested power of 2. Both statements allow dimension zero. No hypothesis about independence or equidistribution of actual arithmetic samples is established here.

## Exact count

The additional module `Nilsson/Exact.lean` proves the exact product formula independently of the union bound.

* `Nilsson.uniform_map_count 𝕜 V W` gives `N = q ^ (finrank 𝕜 V * finrank 𝕜 W)`. This theorem needs only the field and the finite underlying vector spaces. Its statement uses the natural-valued cardinality convention of Mathlib.
* `Nilsson.uniform_rank_exact 𝕜 V W` gives `Nat.card {f : V →ₗ[𝕜] W // finrank 𝕜 (LinearMap.range f) = m} = ∏ i : Fin m, (q ^ n - q ^ i.val)` under the same finite-field hypotheses as the uniform bound. The empty product is 1.

Choosing bases identifies linear maps with matrices. Full rank means linear independence of the columns when the source has smaller dimension and of the rows in the opposite case. The Lean proof uses Mathlib's verified `card_linearIndependent` for the count of independent ordered tuples and `Matrix.card_matrix` for the total. These are exact finite counting results.
