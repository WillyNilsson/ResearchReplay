# Recovering the entire upper group after quadratic base change

The target is the final group-theoretic implication in `thm:towerfour`, Section 9 of `research-notes/historical-problems/selmer-patterns/selmer.tex` at revision `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`. Build with `lake build Nilsson.LengthsTower`. The namespace is `Nilsson.Lengths`.

## Main implication

`tower` takes a finite abelian two-group G and abelian groups A and H modeling the base and upper primary groups. Write `Doubles G` for the image of multiplication by two. The hypotheses are

* A is isomorphic to `Doubles G × Doubles G`.
* The restriction r from A to H and corestriction c from H to A are additive maps satisfying r(c(x)) = 2x.
* Once H is finite, r is injective and the maps are adjoint for perfect alternating pairings on A and H into ℚ/ℤ.
* The two-torsion subgroup H[2] is finite and |H[2]| = |G[2]|².

Lean proves that H is finite, c is surjective, and H is isomorphic to G × G. In particular no isomorphism of the doubled groups or cyclic multiplicity computation needs to be supplied.

## Argument

1. `finite_from_norm` uses r∘c = 2 to put the image of doubling inside the finite image of r. A map with finite image and finite kernel gives finiteness of H. This argument precedes the use of pairing perfection on H.
2. `adjoint_onto` extends a character across the injected subgroup by divisibility of ℚ/ℤ, proved in `rationalDiv`. Perfectness represents it as pairing with a point of H. Adjointness and nondegeneracy then prove surjectivity of c.
3. `Descend.fibers` decomposes the set H[2^(j+1)] into fibers over A[2^j] with common size |H[2]|. The only required properties of the map are surjectivity and kernel H[2]. `compare` applies this to c and to the doubling quotient of G × G.
4. `determine` proves that the counts of all subgroups killed by powers of two determine a finite abelian two-group up to additive equivalence. In a cyclic decomposition with lengths dᵢ, their binary logarithms are ∑ᵢ min(dᵢ,j). First differences count longer factors and second differences recover every positive multiplicity. `reindex` then constructs the additive equivalence.

The argument does not construct the required arithmetic families or prove the local index calculation, the restriction and norm identities, the injectivity input from inflation–restriction or the Cassels–Tate duality and adjointness assertions. The positive proportion claim and Mordell–Weil statement of `thm:towerfour` require those arithmetic steps.
