# Three versions of the crossing problem

**[Read the 13-page draft](Comparison.pdf)** · [TeX source](Comparison.tex) · [Finite checks](check_examples.py) · [Arithmetic lemmas](ArithmeticBridge.lean) · [Geometric inequalities](Capacity.lean)

Willy Nilsson with substantial AI assistance from ChatGPT and Codex · 29 December 2026

## Update from the four-site argument

**[A sharp four-site inequality for spectral spaces](SharpCrossing.pdf)** · [Source](SharpCrossing.tex) · [Formal scalar deductions](SharpScalar.lean)

The follow-up proposes an answer to the question on page 13 of the first draft. For diagonal lengths $p,q$, maximum opposite side sum $m$ and the cost $D$ of a bit shared by all four sites, it proves in writing

$p+q\le\sqrt{2(p^2+q^2)}\le m+(\sqrt2-1)D.$

A square attains equality. The critical steps are projection from separate Euclidean slabs, differentiation of a varying barycenter, and comparison of the variance with a polynomial on a square. The complete-graph rank bound enters the final estimate. These arguments and dependencies need independent checking.

Combined with the first draft, this gives a **proposed exact growth exponent** $[\sqrt2-1-(2+\sqrt2)\eta]_+$ for equal additional width $\eta$ and every fixed precision exponent $B>3$. Indeed the lower bound on page 5 matches the exact rational span upper bound on page 8. This yields a limit, with the same exponent for either count. The original moving-budget infimum is consequently $(\sqrt2-1)/(3+\sqrt2)$, about 9.384%. Whether the exact count bound holds at the infimum is separate. This does not resolve the four-bit question about arbitrary preflats.

For unequal widths, the sharp paper gives the same conclusion for $s+\min(a,b)\ge\sqrt{(1-c)^2+(1-d)^2}/\sqrt2$ in the first paper's notation, in particular whenever $s=1$. The rate is $[\sqrt{(1-c)^2+(1-d)^2}-s-a-b]_+$.

## Earlier comparison draft

1. **One growth rate.** The signed dyadic, bounded integer and Boolean near-span formulations have the same term-count exponent after the high-precision and vanishing-slack limits on page 4. We do not identify their finite costs.
2. **A sharp budget test.** Pages 5–9 characterize subexponential term counts for arbitrary allowed splits, under the two side budgets and two diagonal budgets specified there. This includes exact rational span and the near-span problem at each fixed precision exponent above 3.
3. **Two distinct thresholds.** With equal additional width on all six edges, the proposed transition to zero exponential growth occurs at $(3\sqrt{2}-4)/2$, about 12.132% of the input width per edge. When the same number also fixes the allowed count exponent, as in the original GLn question, the draft only brackets the infimum between 9.3836% and 9.7057%.
4. **Open in the first draft.** The no-slack exponent lies in $[\sqrt{2}-1,6\sqrt{2}-8)$. Page 13 isolates an inequality that would close this gap. Page 12 gives a separate conditional consequence for integral lifts.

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
lake build ArithmeticBridge Capacity SharpScalar
lake env leanchecker --fresh -v ArithmeticBridge
lake env leanchecker --fresh -v Capacity
lake env leanchecker --fresh -v SharpScalar
```

The Python checks cover 1,515,080 integer tuples, two independent tests of the budget criterion, rational bounds on the threshold, 400 rounding outcomes, 20,800 allocations and two explicit contraction checks. They do not determine an optimum by computation.

The two original Lean modules compiled with Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` using existing compiled dependencies. Both passed fresh kernel replay. Their twelve named lemmas reported only `propext`, `Classical.choice` and `Quot.sound`. The finite encoding, probabilistic rounding estimate, external spectral inputs and limiting arguments remain written mathematics. We have no complete formalization, external referee report or priority claim.

The follow-up module `SharpScalar.lean` compiled with warnings promoted to errors in the same environment and passed a fresh kernel replay. Its eleven named lemmas report the same three axioms. The theory of spectral spaces and the analytic argument leading to the pointwise barrier estimate remain outside this formalization. In the normalization $m=2$, `quadratic` takes the barrier comparison and metric inequalities as inputs. Then `sharp` takes its result and the complete-graph and elementary bounds as inputs. No custom axiom is added.
