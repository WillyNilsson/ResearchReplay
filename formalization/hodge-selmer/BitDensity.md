# Exact density of the local square test

The target is [§ `sec:quaternary`, `eq:bitdensity`](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L1768-L1806) in the proof of `thm:shabase`. The pinned file is `research-notes/historical-problems/selmer-patterns/selmer.tex` at `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`. The Lean namespaces are `Nilsson.Bit` and `Nilsson.Split`.

## Result

Let k be any finite field of odd characteristic, q its cardinality. Fix a 4 × 4 first matrix A together with a linear equivalence S identifying its bilinear form with

$$
 \langle(a,b,c,d),(e,f,g,h)\rangle = ag+bh+ce+df.
$$

This is the split hypothesis. Invertibility follows. For an arbitrary second matrix D write $T=-A^{-1}D$ and $g=\chi_T$. The predicate `matrixTest A D` requires D symmetric and

* $g=(X-t)p$ for a field element t and a monic irreducible cubic p,
* $g'(t) z^t A z$ a square in k for some nonzero z with $Tz=tz$.

`Nilsson.Bit.matrix_count` gives the exact integer equation $6N=q^4(q^2-1)^3$ for the number N of such D. It allows arbitrary finite coordinate sets with the indicated isometry. `Nilsson.Bit.symmetric_count` counts all symmetric 4 × 4 matrices by an explicit equivalence with the ten upper triangular entries. Thus `Nilsson.Bit.bitdensity` proves over the rationals

$$
 \frac{N}{\#\{\text{symmetric }D\}}=\frac{(1-q^{-2})^3}{6}.
$$

## Proof route

1. `Split.transitive` and `Split.transitive_next` use elementary isometries to move the first isotropic vector and a second independent isotropic vector perpendicular to the first. `Split.null_count`, `Split.adjacent_count` and `Split.both_count` count the choices and the remaining shear parameter. `Split.orthogonal_card` derives the order $2q^2(q^2-1)^2$ of the split orthogonal group.
2. Choose a cubic finite extension E of k. Work with labels $(t,c)$ for $c\in E\setminus k$ and $t\in k$. `Bit.split_model` explicitly constructs a split form on $k\times E$ for which multiplication by $(t,c)$ is self-adjoint and passes the square test. It takes $\delta=h(t)$ for $h$ the minimal polynomial of $c$ and uses the form $\delta(ab-\ell(xy))$, where $\ell$ takes the coefficient of $c^2$ in the power basis. The derivative-weighted test on the first basis vector gives $\delta^2$.
3. `Bit.cyclic`, `Bit.commute` and `Bit.selfadjoint` identify the commutant and invariant pairings on the product algebra. The determinant comparison in `Bit.normalized_squares` gives a square multiplier on the cubic factor from the square test on the linear factor and reflection of squares by the odd-degree norm. `Bit.normalize` constructs an isometric frame for every passing operator with that label. `Bit.signed_exhaust` and `Bit.orbit_count` prove that the frames differ by exactly the four independent signs. This gives `Bit.per_label` without assuming any orbit-size or classification formula.
4. `Bit.operator_charpoly` and `Bit.multiplicity` use the cubic Galois action to count exactly three labels per passing operator. `Bit.count` double counts the incidence relation. Conversely `Bit.label_exists` realizes every monic irreducible cubic in E. `Bit.field_range`, `Bit.cubic_action` and `Bit.decompose` use Cayley–Hamilton to exhibit the cubic block on the image of $T-t$ and adjoin the specified eigenvector. `Bit.criterion` identifies this module calculation with the intrinsic characteristic-polynomial test.
5. `Bit.operator_count` instantiates the degree-three extension internally. `Bit.transfer` transports the test through the actual matrix bijection $D\mapsto S(-A^{-1}D)S^{-1}$.

## Scope and reproduction

This is an exact additive count at one place. [ShaEigen.md](ShaEigen.md) treats the arithmetic interpretation of the derivative-weighted test. Applying the count in a height-ordered family still requires compatible integral lattices, good reduction, and the global orbit and height estimates including `eq:rankonecount`. The count alone gives no such equidistribution.

Lean 4.36.0 and Mathlib v4.36.0. From the project root run

```bash
lake build Nilsson.BitProbability
```

All 21 modules compiled. The axiom audit on the 85 theorems returned only `propext`, `Classical.choice` and `Quot.sound`.
