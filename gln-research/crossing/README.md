# Three versions of the crossing problem

**[Read the 13-page draft](Comparison.pdf)** · [TeX source](Comparison.tex) · [Finite checks](check_examples.py) · [Arithmetic lemmas](ArithmeticBridge.lean) · [Geometric inequalities](Capacity.lean)

Willy Nilsson with substantial AI assistance from ChatGPT and Codex · 29 December 2026

## What the draft proposes

1. **One growth rate.** The signed dyadic, bounded integer and Boolean near-span formulations have the same term-count exponent after the high-precision and vanishing-slack limits on page 4. We do not identify their finite costs.
2. **A sharp budget test.** Pages 5–9 characterize subexponential term counts for arbitrary allowed splits, under the two side budgets and two diagonal budgets specified there. This includes exact rational span and the near-span problem at each fixed precision exponent above 3.
3. **Two distinct thresholds.** With equal additional width on all six edges, the proposed transition to zero exponential growth occurs at $(3\sqrt{2}-4)/2$, about 12.132% of the input width per edge. When the same number also fixes the allowed count exponent, as in the original GLn question, the draft only brackets the infimum between 9.3836% and 9.7057%.
4. **Open in this version.** The no-slack exponent lies in $[\sqrt{2}-1,6\sqrt{2}-8)$. Page 13 isolates an inequality that would close this gap. Page 12 gives a separate conditional consequence for integral lifts.

### An example with the same total capacity

Fix a flexible side budget of one and no fixed extra side width. Give the diagonals either one third of the input width each, or zero and two thirds respectively. Both allocations pass the cut test. The squared length in the second test on page 5 is $8/9$ in the balanced case and $10/9$ in the unbalanced case. The first allocation permits subexponential exact count. The second requires a count with exponential rate at least $\sqrt{10}/3-1$, even with the stated approximation. This illustrates why total bandwidth alone is insufficient.

## What comes from earlier work

* See the source definitions in [Alpöge–Anonymous–Claude, Sutherland edition](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/Framework/TensorValuations/DyadicCycleApproximation/DyadicFourCycleTable.lean#L11-L30), [OpenAI](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean#L34-L81) and [GLn](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/PlanarCrossing/Defs.lean#L11-L39). The latter already includes [a rounding lemma](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/PlanarCrossing/ApproximateSpans.lean#L91-L105).
* [Washburn](https://doi.org/10.67347/pith.preprint.2026.000119) compared the first two qualitative obstructions. [Houlberg, Corollary 6.3](https://aixiv.online/pdf/2612.06590#page=17) gives the equal-weight matching inequality. [Khoruzhii](https://lemmata.iol.berlin/tensor-rank) supplies the complete graph estimate.
* [Arithmetic tensor geometry](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2030-L2065) is an essential external input along with the spectral geometry results linked in the paper. A qualitative crossing obstruction can enter upstream in constructing the prices. Our quantitative estimates are downstream consequences. They should not be used as an independent foundation for those same constructions.

## Reproduction and limits

From this directory, with Python 3, a TeX installation including Latin Modern, microtype and TikZ, and elan for Lean, run

```sh
shasum -a 256 -c SHA256SUMS
python3 check_examples.py
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode Comparison.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode Comparison.tex
lake exe cache get
lake build ArithmeticBridge Capacity
lake env leanchecker --fresh -v ArithmeticBridge
lake env leanchecker --fresh -v Capacity
```

The Python checks cover 1,515,080 integer tuples, two independent tests of the budget criterion, rational bounds on the threshold, 400 rounding outcomes, 20,800 allocations and two explicit contraction checks. They do not determine an optimum by computation.

The two Lean modules compiled with Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` using existing compiled dependencies. Both passed fresh kernel replay. Their twelve named lemmas reported only `propext`, `Classical.choice` and `Quot.sound`. The finite encoding, probabilistic rounding estimate, external spectral inputs and limiting arguments remain written mathematics. We have no complete formalization, external referee report or priority claim.
