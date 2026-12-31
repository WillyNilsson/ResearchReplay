# From the orbit bound to successful twists

Source is `research-notes/historical-problems/selmer-patterns/selmer.tex` at `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`. The target is the implication from [`eq:rankonecount`](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L1810-L1829) and the pairing law `eq:ctbits` through [excluding simultaneous vanishing and the conclusion of `thm:shabase`](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L2004-L2060). All theorems below are in `Nilsson.ShaBase`.

## Main implication

`trace_proportion` is a finite-scale inequality. Write H for the height scale (X in the manuscript), X for a finite set of starting curves, Y for a finite output set and Q for the desired predicate on Y. Let P index the selected places, with finite residue fields of characteristic different from 2 and 3. Let J index the choices of leading term and fixed model. Each j has a nonempty finite set of orbits Oⱼ, with a map recovering the starting curve from each orbit.

The arithmetic information on an orbit is a `TraceOrbit`. It includes a separable quartic field over the base field, a power basis, a representative α of square norm and a unique embedding into each selected local field. For each place give a compatible unimodular integral lattice with separable reduction as in [ShaEigen.md](ShaEigen.md). The same Henselian, integrally closed local domains are used for all orbits. The residual first matrices in coordinates indexed by Fin 4 must agree within each j. The second matrices come from the trace pencil. `TraceOrbit.gram_properties` and `TraceOrbit.read` derive the determinant conditions and the equivalence in `eq:evaleigen`.

Supply alternating pairings $B_{x,u}$ on a finite binary vector space $V_x$ for each starting curve x and bit tuple u. `Represents` requires that for every independent pair v,w in $V_x$ there is some orbit recovering x with

$$
 B_{x,u}(v,w)=B_{x,0}(v,w)+\sum_p u_p\,\mathrm{squareBit}(f_p(\alpha))
$$

for all u. Here $f_p$ is the embedding attached to that orbit. The local and global inputs for producing such representatives are discussed in [BitBridge.md](BitBridge.md). No separation hypothesis appears. Also supply the minimal-radical group data, maps of starting curves to outputs injective for fixed u, and transfer from the group conclusions to Q as described in [ShaBase.md](ShaBase.md).

Write ρ and τⱼ for the full additive product masses of [ShortDensity.md](ShortDensity.md), using the relevant fixed first matrices for τⱼ. The rational counting inputs are

* $\#X\ge cH^5\rho$ and $\#J\le LH$,
* for each j, at most $H^4(C\tau_j+\delta)$ members of Oⱼ pass the joint matrix test at every selected place.

This last input is the estimate required from `eq:rankonecount` after absorbing the comparison of the modulus norm with H into C and taking a common normalized error δ. For nonnegative H, C and δ, if $LC2^{-\#P}\le c/4$ and $L\delta\le c\rho/4$, the conclusion is

$$
 \#\{y\in Y:Q(y)\}\ge (c/6)H^5\rho.
$$

The result is useful with positive c,H,L. `many_places` allows the threshold on the number of places to depend only on L,C,c. `allowable_error` then supplies a positive tolerance that may depend on the entire list.

## Proof and limitations

`response_law` identifies the bits from single-coordinate changes in the pairing. `trace_cover` produces the corresponding matrix witnesses without a separate hypothesis on how bits are read. `orbit_coverage` gives a surjection from the disjoint sum of separated curves and simultaneously passing orbits onto the starting curves. This uses only existence of witnesses, allowing arbitrary multiplicities. `orbit_twists` applies the whole two-primary quotient and twist-count argument on the separated subfamily. `orbit_sum` sums the upper bounds using the exact finite product loss. `orbit_transfer` retains the error and the actual number of primes. `orbit_proportion` applies the two numerical thresholds.

The analytic orbit bound itself, the construction and count of the starting family with the leading term restriction, the global and local arithmetic representatives, Cassels–Tate duality, the uniformity of constants and the height comparison for output curves remain external. This conditional implication does not prove `thm:shabase`.

## Reproduction

Lean 4.36.0 and Mathlib v4.36.0, from the project root.

```bash
lake build Nilsson.OrbitConclusion Nilsson.OrbitThreshold
```

All seven modules built. All 17 theorem audits returned only `propext`, `Classical.choice` and `Quot.sound`.
