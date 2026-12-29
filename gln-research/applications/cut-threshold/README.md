# When do cuts determine tensor conversion rates?

[Eight-page paper](CutThreshold.pdf) · [TeX](CutThreshold.tex) · [Five-site test](cuts.py) · [Interval checks](check_limits.py) · [Lean estimates](CutThreshold.lean)

Willy Nilsson with substantial AI assistance from ChatGPT and Codex · 29 December 2026

**The question.** A supply network gives each connected pair its own independent resource. We want to turn these into new pairs of resources. Cutting the network into two groups gives a necessary test. Across every division, the supply must cover demand. When does this settle the problem at every possible choice of edge prices?

## Results proposed in the paper

1. **Every fixed graph target on five sites.** At most ten simple comparisons determine whether cuts suffice. When cuts fail, the whole region is nonpolyhedral. In particular no fixed finite collection of spectral tests works for every price. The test in Theorem 1 also handles pairs with both demand and supply.
2. **The two-hub example.** Suppose the supply is the six spokes of $K_{2,3}$. Demand $\lambda>0$ joins the hubs and $0<p\le q\le r$ are the triangle demands. Cuts determine the full region precisely when $\lambda(q-p)\ge 4pq$. The largest triangle demand drops out. With triangle demands 1, 2 and 7, a hub demand of 7 still admits a counterexample. At 8 the theorem gives sufficiency at every price.
3. **All graph targets on any given supply graph.** Cuts always suffice exactly when the supply excludes $K_{2,3}$ as a minor. Otherwise four binary wires already yield a nonpolyhedral example. The positive direction uses classical ideas from graph metrics and routing.

This addresses [Xu’s question on a finite family of tests for every price](https://github.com/SofiaXu/beyond-cut-bounds/blob/1efcbd13397abcb662b2092a05e1cd0e713a1a0c/paper/sections/07-open-problems.tex#L171-L180) for graph targets within the stated scope. It leaves arbitrary tensors and the fixed-target classification on larger networks open. The proof uses the [ordinary-distance cone and second variation](../book-cone/) and the spectral results specified there. An independent AI reader checked the threshold and deductions. No peer review, priority claim or full Lean verification is implied.

## Running the five-site test

```python
from cuts import marked
spokes = {(a, i) for a in (0, 1) for i in (2, 3, 4)}
triangle = {(2, 3): 2, (2, 4): 1, (3, 4): 7}
assert marked(spokes, {**triangle, (0, 1): 7}) == [((0, 1), 7, 1, 2, 7)]
assert marked(spokes, {**triangle, (0, 1): 8}) == []
```

Use sorted pairs on the five labels 0 through 4 and integer or fractional weights. A nonempty output lists the obstructions. An empty output means the cut inequalities suffice. A given allocation must still be checked against those inequalities. The function does not solve general tensor feasibility.

## Reproduction

```sh
shasum -a 256 -c SHA256SUMS
python3 cuts.py
python3 check_limits.py
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode CutThreshold.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode CutThreshold.tex
cd ../../crossing
lake exe cache get
lake env lean -DwarningAsError=true --root=../applications/cut-threshold -o CutThreshold.olean ../applications/cut-threshold/CutThreshold.lean
lake env sh -c 'export LEAN_PATH=".:$LEAN_PATH"; leanchecker --fresh -v CutThreshold'
```

The Python scripts use only the standard library. The first checks 1,000 bilinear identities, all 1,024 labeled simple five-vertex graphs, 1,866 distance tables on the 622 connected graphs without the minor, and a single explicit book placement at demands 7 and 8. The second uses outward integer bounds with 160 fractional bits and exact radical cancellation for ambiguous zeros. It checks 12,000 seeded boundary configurations, eight strict failures at 99.9% of the threshold followed by a sign change at the threshold, and an equal-weight failure with hub weight one million.

The Lean module isolates seven scalar deductions, including both directions of the limiting threshold. All seven compiled with warnings promoted to errors and reported only the standard axioms (propext, Classical.choice and Quot.sound). It uses the same Lean 4.36.0 and pinned Mathlib as [the crossing project](../../crossing/). The comparison geometry, limiting cases and graph-theoretic argument are written mathematics.
