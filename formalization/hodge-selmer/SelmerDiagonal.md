# High polar rank controls every digit by finite averaging

The target is `lem:digits` in Section 8.1 of `research-notes/historical-problems/selmer-patterns/selmer.tex` at revision `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`. Build with `lake build Nilsson.DiagonalDigits`.

## Statement

`Nilsson.Digits.all_digits_polynomial` proves the full positive-depth statement. The Lean parameter L is one less than the paper's L. For fixed d and L, there exists a rank threshold R independent of the number of bits. For any finite bit set I and output set D of size d, take integer multivariate polynomials Pᵢⱼ of total degree at most j+2 for j from 0 to L. Suppose every nonzero binary linear combination of the polar forms of the lowest digits has rank greater than R. For every prescribed vector z modulo 2^(L+1), Lean finds one bit assignment realizing all entries of ∑ⱼ 2ʲ Pᵢⱼ modulo 2^(L+1).

`Nilsson.Digits.all_digits` gives the more general form for any finite binary vector space, using the degree certificates `BitPoly`. `uniform_decay` proves the underlying Fourier estimate for every positive ε. The threshold is explicit and independent of the number of outputs for this estimate. The proof uses the special symmetry of repeated differences to bypass the cited partition-rank estimate. It does not assert that estimate for arbitrary tensors.

## The finite bound

Write U for a symmetric bilinear map E × E → W over the binary field. Its diagonal A(x) = U(x,x) is linear. Suppose a set S with |E| ≤ t |S| satisfies rank U(x,−) ≤ r for all x in S. Then `diagonal_rank` proves

    rank A ≤ growBound(t,r) = t + (2r+1) · ((t+1) · (2r+1)).

Here is the finite argument.

1. For n previously chosen vectors vᵢ, suppose the slice ranks are at most 2r and their diagonal images are independent. If rank A > t + (2r+1)n, `low_collision` finds two elements x,y of S whose sum v is annihilated by all n slices and whose diagonal image lies outside the span of the earlier images. Lean uses pigeonhole on the list of slice values, a projection of Ax to the span and a projection of x to ker A. Equality of those projections would force x = y if A(x+y) lay in the span. The number of records is at most 2^(2rn+n+dim ker A), strictly below |S| by rank-nullity and t ≤ 2^t.
2. The new slice has rank at most 2r by subadditivity. `many_orthogonal` iterates the construction. Above the claimed bound it produces (t+1)(2r+1) mutually orthogonal vectors with independent diagonal images.
3. Group them into t+1 disjoint blocks of 2r+1 and let zᵢ be the block sums. For distinct blocks i,j, testing U(zᵢ+zⱼ,−) on the vectors in block i recovers their independent diagonal images. Its rank is therefore at least 2r+1 by `separated_sums`. The translates zᵢ+S are pairwise disjoint, since any collision would give rank at most 2r. This contradicts |E| ≤ t |S|.

## How the bound applies to each conductor

A `BinaryTensor E k` has k+1 vector slots and a last slot curried as an element of the dual. `IsCube` records that its sign entries come from a mixed difference of an integer phase, with some fixed normalization. The normalization is allowed to be independent of k. Freezing the first slot preserves the property by replacing the phase with its difference. For k+2 vector slots, contraction to U(x,y) = T(x,y,…,y) is symmetric because repeated differences satisfy Δᵧ^(k+1) = (−2)^k Δᵧ, and differences commute. Multilinearity in x therefore gives bilinearity. `rows_slice` identifies each slice with the diagonal of the tensor formed by freezing x. `rows_diagonal` identifies its diagonal with that of T.

`diagonal_limit` proves that a sign average at least δ > 0 bounds the diagonal rank by the following recurrence.

    rankLimit(0,δ)   = ceil(1/δ)
    rankLimit(k+1,δ) = growBound(ceil(2/δ), rankLimit(k,δ/2)).

At k = 0 the exact average is 2^(−rank A). For the induction, at least a δ/2 proportion of the first-slot values have conditional average at least δ/2. Their slices therefore have bounded rank by induction, so the finite bound applies. Repeated Cauchy–Schwarz gives the corresponding sign average at conductor 2^(k+1) if the absolute character bias is at least ε. Consequently the sufficient rank cutoff is

    rankCut(L,ε) = max over 0 ≤ k ≤ L of rankLimit(k, ε^(2^(k+2))).

The finite Fourier inversion step uses ε = 2^(−(L+1)d). These bounds are sufficient and can be very large.
