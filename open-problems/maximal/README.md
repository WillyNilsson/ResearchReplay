# Weak maximal inequalities on cubes, power sums and nearly Euclidean balls

**Research draft for independent review. We make no claim of priority.** Literature searches are incomplete.

[Read the paper](maximal.pdf) · [LaTeX source](maximal.tex) · [Literature and priority](literature.md) · [Lean audit](lean/axioms.txt)

Prepared for Willy Nilsson, December 2026. This is an AI-generated research package for expert review.

## Main claims

The centered Hardy–Littlewood ball maximal operator has weak $(1,1)$ constant at least $c_p\log(2+d)$ on $\ell_p^d$ for each fixed $2<p<\infty$. More generally, if $X$ fails $p$-negative type, the constant for the $\ell_p$ sum of $n$ copies is at least $c_{p,X}\log(2+n)$. At $p=2$ this covers every non-Euclidean space.

Among balls in dimension $d$ within Banach–Mazur distance $1+\epsilon$ of the Euclidean ball, the worst constant is bounded below by
$$
 c\min\left\{d^{1/4}/\log^{3/8}(2+d),\,
 \sqrt{d\epsilon}/\log^{3/4}(2+d\epsilon)\right\}.
$$
The examples can be smooth, unconditional and have the Hessian of the squared norm between the identity and three times the identity away from zero.

All lower bounds above are independent of any Euclidean result. Together with the Euclidean estimate announced by [Wang et al.](https://arxiv.org/abs/2612.15441v4), they would make $d\epsilon=O(1)$ the exact criterion for uniform boundedness over such neighborhoods, and give the Hilbert-space criterion for $\ell_2$ sums of a fixed space. We have not independently verified that preprint. The original Euclidean Stein–Strömberg question is outside our claims of novelty. The cube exponent in Theorem 1 is due to [Peng, Tang and Zheng](https://hexagonmath.org/abs/2612.03476v1). We give a different proof.

## What Lean proves

The Lean project proves the complete **qualitative** failure of a dimension-independent bound in Theorem 2, starting with the negative-type violation. It does so for all finite-dimensional spaces expressed in Euclidean coordinates, with arbitrary continuous, even, positive homogeneous gauges. It includes the Fourier argument, simultaneous tests at many scales, integration over all spatial coordinates, bounded-support cutoff, and comparison with centered ball averages.

- [Weak.lean](lean/Oscillation/Weak.lean) defines `Failure` by a bounded nonnegative integrable input, a positive level and a finite-measure measurable subset of the strict superlevel set violating the proposed inequality. It proves `tensor_failure` for kernels whose projected Fourier transform takes a negative value.
- [Balls.lean](lean/Oscillation/Balls.lean) defines `ballTest` by the strict inequality between the integral over a centered ball and level times its volume. The ball parameter is the $p$-th power of the radius. The inequality is meaningful without division. A zero-volume ball cannot witness the strict inequality.
- [Power.lean](lean/Oscillation/Power.lean) defines `power m k h` as a sum of $mkm$ copies of $h$. The coordinates are indexed by a triple in curried form. For $h=N^p$, its sublevel sets are the balls of the $\ell_p$ sum of $m^2k$ copies of the gauge $N$.
- [Gauge.lean](lean/Oscillation/Gauge.lean) proves `negative_type_obstruction`. Every proposed bound $C>0$ fails in some finite number of copies when the gauge fails $p$-negative type, for $p\ge1$.
- [Examples.lean](lean/Oscillation/Examples.lean) proves `scalar_lp`, `superquadratic` and `non_euclidean`, using explicit four-point tests. Non-Euclidean means the parallelogram law fails for a pair of vectors.

The logarithmic rate, the polynomial bound near Euclidean balls, the cube argument, the indicator and lattice transfers, and localization to short intervals are included in the manuscript proofs only.

## Reproducing the checks

Use Lean 4.28.0 and the mathlib revision pinned in [lakefile.toml](lean/lakefile.toml). From the `lean` directory, with those dependencies installed, run

```sh
lake build Oscillation
lake env python3 verify.py
```

The Python verifier compiles every local module afresh with warnings treated as errors, checks the named theorem dependencies and uses `leanchecker` to replay the full local project. All 20 modules passed the local rebuild and kernel replay. The named declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The repository ships source and logs, with no compiled project modules.

Run `python3 finite_checks.py` from this directory for exact finite phase-moment examples and numerical diagnostics of the Chebyshev and near-Euclidean constructions. [Recorded output](checks.txt) is supplied. The numerical tests are floating-point diagnostics. Rigorous arguments for the rates are in the paper.
