# Additive counts for the three local tests

Source is `research-notes/historical-problems/selmer-patterns/selmer.tex` at `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`, in the proof of `thm:shabase`. The specific targets are the [definition of ρ](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L1416-L1442), the [local count used after `eq:goodleading`](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L1616-L1644), and the [product bound after `eq:rankonecount`](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L2004-L2026) using `eq:bitdensity`. All results are in `Nilsson.Bit`.

## Short coefficients

For a finite field k of order q, `cubic_count` proves that three times the number of monic irreducible cubics is $q^3-q$. The fiber over a cubic in `forget_fiber` is the Galois group of a fixed cubic extension. If 3 is nonzero, `translate_injective` and `translate_surjective` give a bijection from k times the set of coefficient pairs $(a,b)$ with $X^3+aX+b$ irreducible to the monic irreducible cubics, by substituting $X+t$. `short_count` proves that the number of such pairs times three is $q^2-1$. Thus `short_density` computes the rational proportion $\rho=(1-q^{-2})/3$ among all coefficient pairs.

## Binary quartics

A homogeneous binary quartic has five coefficients, identified with an affine polynomial of degree less than five by dehomogenization. `root13` requires either an irreducible degree-three polynomial, or a separable degree-four polynomial with a unique rational root. The first case puts the remaining simple root at infinity. For arbitrary finite k, `encode_injective`, `encoded` and `decode` identify this set exactly with a choice of a nonzero scalar, one point on the projective line and a monic irreducible cubic. The converse normalizes by the leading coefficient and uses the quartic factorization from [BitBridge.md](BitBridge.md).

`type13_count` proves that three times the count is $(q-1)(q+1)(q^3-q)$. `quartics_count` identifies the ambient cardinality $q^5$ by the actual coefficient equivalence. Therefore `quartic_density` gives $(1-q^{-2})^2/3$, and `quartic_le` proves the manuscript bound by ρ when 3 is nonzero.

## Matrix comparison and finite products

For fields with 2 and 3 nonzero, and any symmetric first matrix in four dimensions with nonzero square determinant, `exact_ratio` gives $\tau/\rho=(1-q^{-2})^2/2$, using the symmetric second matrix test of [BitDensity.md](BitDensity.md). `shortMass` and `matrixMass` are ratios of cardinalities of full product spaces of local coefficients. `product_ratio` and `product_bound` prove, for any finite index set P of places with such fields and matrices,

$$
 \frac{\text{matrixMass}}{\text{shortMass}} =
 \prod_{p\in P}\frac{(1-q_p^{-2})^2}{2}\le (1/2)^{\#P}.
$$

No independence between coefficients of global integral representatives is assumed or inferred here. Going from finite product spaces to arithmetic counts still needs the lower bound on starting curves, control of leading coefficients, and the orbit estimate for the actual family.

## Reproduction

Lean 4.36.0 and Mathlib v4.36.0, from the project root.

```bash
lake build Nilsson.QuarticDensity
```

All eight modules built. All 32 theorem audits returned only `propext`, `Classical.choice` and `Quot.sound`.
