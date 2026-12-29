# Weighted odd spindles and exact tensor conversion rates

[Six-page draft](OddCycles.pdf) · [TeX source](OddCycles.tex) · [Exact checks](check_odd.py)

Willy Nilsson with substantial AI assistance from ChatGPT and Codex · 29 December 2026

Two hubs are each connected to all the vertices of an odd cycle. We ask how much communication along those spokes can create an independent wire between the hubs and one on each edge of the cycle, using asymptotic tensor restriction.

* **Equal rates for the two spokes at each tip.** Equation (1) gives a proposed exact test even when the demands and capacities differ around the cycle. Theorem 1 includes a sharp stability term. The proof uses an alternating sum on the path left after deleting one edge.
* **Equal prices for every spoke.** The optimum is twice the larger of $\sqrt{\alpha^2+B^2}$ and $\alpha+B-b_*$, where $\alpha$ is the hub demand, $B$ is total cycle demand and $b_*$ is the smallest cycle demand. One spectral point attains the curved branch. Two suffice on the linear branch.
* **Unequal prices.** For every odd $n\ge3$, one cycle of $n$ tips can require exactly $n+1$ spectral points at optimality.
* **Boundary of the result.** For two triangles joined by a light bridge, replacing the odd-cycle term by the maximum cut passes a false positive. A single explicit book placement gives $157/80<2$.

[Winters](https://hexagonmath.org/pdf/2612.04670v1#page=4) treats the underlying equal-weight inequality. The new draft extends the [triangle argument](../five-point/). It uses the geometry and network inputs cited in the paper. These are proposed written proofs. There is no priority claim or end-to-end formal verification.

Run from this directory, before recompiling the PDF if checking its published digest.

```sh
shasum -a 256 -c SHA256SUMS
python3 check_odd.py
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode OddCycles.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode OddCycles.tex
```

The Python check uses only the standard library. It checks 2,016 rational pair instances, 28,560 cut comparisons, an equality test on ternary grids through length nine, the explicit certificates on all 50 odd lengths from 3 to 101, and the counterexample. These are finite checks of parts of the argument.
