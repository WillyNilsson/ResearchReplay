# Finite levels and the last unpaired vector

This addresses the algebra behind `cor:allpowerssupport` in Section 8 of `research-notes/historical-problems/selmer-patterns/selmer.tex` at revision `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`. Build with `lake build Nilsson.LengthsFinal`. All names below lie in `Nilsson.Lengths` unless otherwise indicated.

## Exact support in an abstract family

`Family H G` is a surjection π of abelian groups H → G in which every element of the kernel has a half inside that kernel. Let K denote the kernel. For any abelian group X write X[j] for its subgroup killed by 2^j. Suppose |K[1]| = 2^c. Then

* `Family.kernel_card` and `Family.level_count` prove |K[j]| = 2^(cj) and |H[j]| = 2^(cj) |G[j]|. To lift x ∈ G[j], choose a preimage y, divide 2^j y inside K, and subtract this correction from y.
* For finite G, `Family.level_shape` gives H[L] ≃ (ℤ/2^L)^c × G[L] at every L. Lean compares all smaller torsion counts and uses `determine` from the tower argument. There is no splitting hypothesis on π.
* `lower` restricts any isomorphism at level L to one at level j ≤ L.

`Occurs M L c` asks for a two-primary H, a finite quotient G with a perfect alternating pairing into ℚ/ℤ, and such a family with |K[1]| = 2^c and M ≃ H[L]. By `occurs_iff`, this holds precisely when M ≃ (ℤ/2^L)^c × A × A for a finite abelian A killed by 2^L. For the converse Lean uses the two-primary subgroup of ℚ/ℤ to construct K and the perfect alternating pairing on A × A.

Let L ≥ 1 and take the cyclic presentation M = ∏ᵢ ℤ/2^dᵢ on a finite index type with all dᵢ positive. The following results give the complete multiplicity criterion for this abstract occurrence.

* `necessary` proves that every dᵢ ≤ L, each positive length below L has even multiplicity, and the multiplicity at L and total number of factors both have parity c.
* `support` proves that the upper bound and the even multiplicities below L are equivalent to occurrence for some c.
* `minimal` proves the same equivalence for c equal to the total number of factors modulo two, covering the empty product too.

## Obtaining the quotient from triangular data

`Nilsson.Selmer.TailPattern` permits sorted labels 0 ≤ dᵢ ≤ q. An involution preserves d and can fix i only at dᵢ = q. For each k < i the entry Mₖᵢ must be congruent to 2^dᵢ when k is the mate of i, and to zero otherwise, modulo 2^min(q,dᵢ+1). Only the strict upper triangle is prescribed.

For `Nilsson.Selmer.Data` on H this suffices for `Nilsson.Selmer.Data.tail_level`, an actual additive equivalence H[q+1] ≃ ∏ᵢ ℤ/2^(dᵢ+1). The data supply elimination, the identification of its kernel at each level through q, compatibility with multiplication by two, pairing orthogonality and the cochain evaluation of residual obstructions. The proof derives the lower entries on surviving columns by alternation, lifts individual columns and proves both generation and independence inside H[q+1]. The conclusion concerns a finite level even when H is infinite.

`prescribed` adds a family as above with two-primary H, finite G and a perfect alternating pairing on G into ℚ/ℤ. If c = #{i | dᵢ = q} ≤ 1 it proves

* |K[1]| = 2^c,
* 2^q G = 0,
* G ≃ ∏_{dᵢ ≠ q} ℤ/2^(dᵢ+1).

Lean obtains finiteness of K[1] from the base coordinates. For |K[1]| = 2^r, `even_jump` and `last_invariant` show c = r + 2t by comparing the jumps from q to q+1. The doubled finite quotient contributes 2t, forcing t = 0. Stabilization at q then bounds all of G.

These statements isolate the group theory and column argument. To deduce the arithmetic corollary one must supply the Selmer and Kummer identifications, duality and elimination data, and the joint selection and counting arguments for these prescribed matrices under `eq:switchcompat`. Abstract occurrence alone says nothing about the density of twists.
