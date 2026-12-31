# Fourier coefficients of the symmetric rank-at-most-one locus

The source is `research-notes/historical-problems/selmer-patterns/selmer.tex` at `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`, in [the small-u region of `sec:rankonecount` after `eq:matrixweights`](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L1895-L1937). This is a finite Fourier contribution toward `eq:rankonecount` in the proof of `thm:shabase`. The namespace is `Nilsson.Cone`.

## Local estimate

Take a finite field k of odd characteristic with q elements and any finite index set of size n. Let S consist of symmetric n × n matrices of rank at most one. For a complex additive character χ on all matrices, nontrivial on some symmetric matrix, write

$$
 F(\chi)=\sum_{A\in S}\chi(A).
$$

`fourier_bound` proves $\sqrt q\,|F(\chi)|\le\#S$. The strengthened theorem `strong_bound` proves

$$
 q\,|F(\chi)|\le\#S=q^n.
$$

`quaternary_bound` directly takes any nontrivial additive character on the ten upper triangular entries and gives the factor q relative to the zero coefficient. The norm is the usual complex norm. The rank is Mathlib's matrix rank.

* `onto` and `fiber` prove the parametrization by $tzz^t$ and give a bijection of every fiber with the nonzero scalars, including the zero matrix. `point_count` and `sum_points` give the cardinality and reindex arbitrary sums.
* `radical` is the subspace of x for which $\chi(xy^t+yx^t)=1$ for all y. `proper` uses the row decomposition of a symmetric matrix to prove that this subspace is proper. `radical_dilate` proves it is unchanged by any nonzero scalar dilation of the character.
* `polar_sum`, `correlation` and `norm_identity` evaluate the autocorrelation of $x\mapsto\chi(xx^t)$ by translation. The squared absolute value of the quadratic sum is exactly $q^n$ times the size of the radical. This gives the manuscript bound immediately and the stronger bound whenever the radical has codimension at least two.
* In codimension one, `combine_bijective` splits off the radical. `detects_line` proves that the remaining scalar character is nontrivial, and `scalar_cancel` sums it over all nonzero dilations. `vanishing` gives exact cancellation of the Fourier coefficient in this case.
* `tenEquiv` and `coefficient_eq` transport the estimate to the actual ten-entry coefficient space. The proof does not require the user to express a given character as a particular trace or exponential.

## Simultaneous local conditions

Take a product of ten-entry spaces for a finite set of odd residue fields indexed by J, and a second product for a finite set of fields indexed by P. On J impose rank at most one. On P impose the paired type and square test of [BitDensity.md](BitDensity.md) with arbitrary fixed first matrices. Write Q for the product of the orders on J and D for the product over exactly those components of J where the character restricts nontrivially.

`normalized` takes any complex additive character on the full product of coefficient spaces. It sums over the simultaneous test locus and divides by the full ambient cardinality. `decompose` and `restrict_pair` prove the factorization into local characters. `conductor_bound` and `normalized_zero` give

$$
 DQ^6\,|\mathrm{normalized}(\chi)|\le\mathrm{matrixMass},
 \qquad Q^6\,|\mathrm{normalized}(1)|=\mathrm{matrixMass}.
$$

Here matrixMass is the exact additive product density on P defined in [ShortDensity.md](ShortDensity.md). For symmetric invertible first matrices of square determinant in odd characteristic, its factors are precisely the manuscript's τ. This gives a conductor gain $D^{-1}$.

`finite_sum` bounds finite weighted sums over any characters with a common lower bound on D. `packed_sum` specializes to the exponents in the manuscript. With $X=Y^{200}$, assume the number of frequencies is at most $CY^{30}$, each conductor is at least $cY^{197}$, and the respective complex weights have absolute value at most W. For $Y>0$ and nonnegative c and W, the weighted sum of normalized coefficients, multiplied in absolute value by $cY^{167}Q^6$, is at most $CW\,\mathrm{matrixMass}$.

The product coordinates here start after Chinese remaindering. The global lattice identification, the packing and conductor lower bounds, Poisson summation and decay estimates, cusp analysis and arithmetic orbit bound remain external. [OrbitTransfer.md](OrbitTransfer.md) records the later conditional deduction.

## Reproduction

Lean 4.36.0 and Mathlib v4.36.0, from the project root.

```bash
lake build Nilsson.ConePacking
```

All 13 modules built. All 56 theorem audits returned only `propext`, `Classical.choice` and `Quot.sound`.
