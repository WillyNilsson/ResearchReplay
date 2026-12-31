# Connecting the arithmetic lattice to the finite density

The source is [`research-notes/historical-problems/selmer-patterns/selmer.tex` at `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L1678-L1806). This connects `eq:ctbits`, `eq:evaleigen` and `eq:bitdensity` in the proof of `thm:shabase`.

## Removing the split hypothesis

`Nilsson.Split.classification` proves that every symmetric matrix in dimension four with nonzero square determinant over a finite field of odd characteristic admits the split coordinates of [BitDensity.md](BitDensity.md). Thus `Nilsson.Bit.quartic` gives the same density with just the symmetry, dimension and determinant hypotheses.

The proof uses Mathlib's existence of an orthogonal basis. `Split.determinant` transports the determinant through the change of basis. A strict half-size argument in `Split.half` proves `Split.binary`, that every nonsingular diagonal binary form represents every scalar over the finite field. For diagonal entries a,b,c,d, use a vector of norm 1 on the first pair and norm −1 on the second. `Split.rotate` gives the coordinates with weights 1,ab,−1,−cd. A square root of abcd rescales the last coordinate to give weight −ab. `Split.twist_pair` and `Split.rotated` give the full split isometry.

## Applying the matrix count

Work in `Nilsson.ShaBase.Pencil.Model`, under the field, unit determinant and lattice hypotheses described in [ShaEigen.md](ShaEigen.md). Assume the extension has degree four and the residue field κ is finite of odd characteristic. Put q = #κ. Write G,T for the integral first form and multiplication operator.

* `second_congr` constructs H = −GT and proves that it is the second trace matrix in the same lattice. `G_symmetric` and `H_symmetric` prove symmetry. `G_unit` and `operator` show that the reduction of G is invertible and the operator of the reduced pair is exactly the reduction of T.
* `G_square` deduces the square determinant of the reduction of G from the square norm of α, by the trace determinant identity, congruence and descent of a square unit from the fraction field. `density` applies the matrix count at this particular residual G. The numerator counts all symmetric second matrices passing the joint test, the denominator counts all symmetric second matrices, and their ratio is $(1-q^{-2})^3/6$.
* `factor` shows that a monic quartic with a unique simple rational root factors as that linear polynomial times a monic irreducible cubic. `test_iff` applies this to the residual polynomial under separability and uniqueness of the local embedding f. The actual reduction of H passes the counted test exactly when the square bit of f(α) vanishes.
* `local_result` returns the eigenline readout, this equivalence, and the density for the same model. `Nilsson.ShaBase.density_ctbits` starts with all the inputs of `eigen_ctbits` and finiteness of the residue fields. It gives the same global pairing law, nonscalar representative and square norm. At every selected place, for every power basis and every compatible model with separable reduction, it gives `LocalResult` for that same representative.

The theorem requires the Galois and local pairing input of [ShaKummer.md](ShaKummer.md). It does not construct the required integral lattices in a family, establish good reduction of all selected models, or prove the height and orbit estimates such as `eq:rankonecount`. In particular the finite additive density is distinct from an estimate for integral orbits ordered by height.

## Reproduction

Lean 4.36.0 and Mathlib v4.36.0, from the project root.

```bash
lake build Nilsson.BitCt
```

All nine modules built. The 22 theorem audits returned only `propext`, `Classical.choice` and `Quot.sound`.
