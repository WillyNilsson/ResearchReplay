# Sharp five-point inequalities and the size of spectral certificates

**Research draft by Willy Nilsson, 29 December 2026.** Developed with substantial AI assistance. The claims are proposed written proofs. Independent review and priority checks remain open.

[Read the paper](FivePoint.pdf) · [TeX source](FivePoint.tex) · [Exact checks](check_five_point.py) · [Captured output](checks.log)

## Main results

How much capacity does a network need to reproduce a collection of shared labels by local linear maps? [Yaqi Xu, version 3](https://certxiv.org/abs/certxiv:2612.00137v3) found a five-site network where the usual cut tests underestimate that capacity. The open questions in [§7.3](https://github.com/SofiaXu/beyond-cut-bounds/blob/1efcbd13397abcb662b2092a05e1cd0e713a1a0c/paper/sections/07-open-problems.tex#L171-L180) include how the separation changes when one demand gets larger, and how many spectral points can be necessary to certify a cost.

* Theorem 1 proves a five-point inequality with three independent capacities. It yields the globally sharp stability constant $3(\sqrt{10}-3)$ in [Xu's normalization](https://github.com/SofiaXu/beyond-cut-bounds/blob/1efcbd13397abcb662b2092a05e1cd0e713a1a0c/paper/sections/04-five-point.tex#L268-L273).
* Theorem 4 gives the full unequal-demand unit-price curve for exact asymptotic restriction over every field. With demand $\alpha$ on the two-point side and $\beta$ on each edge of the three-point side, the cost is $\max\{2\sqrt{\alpha^2+9\beta^2},2\alpha+4\beta\}$. For $\beta>0$ the two branches meet at $\alpha/\beta=5/4$. The rate region for the fixed four binary demands is nonpolyhedral. The explicit region in Theorem 4 describes the slice where the two rates in each column agree.
* Theorem 5 constructs complete bipartite supplies $K_{2,3m}$ requiring exactly $3m+1$ spectral points in an optimal certificate. This is a linear lower bound in the number of supply edges. It complements [Xu's general upper bound](https://github.com/SofiaXu/beyond-cut-bounds/blob/1efcbd13397abcb662b2092a05e1cd0e713a1a0c/paper/sections/02-framework.tex#L375-L390) of one point per edge.

The argument varies the three imbalances together and exploits concavity until one pair can be controlled by routing through the segment. The metric theorem is self-contained. The tensor applications use the stated spectral comparison, completion, compactness and three-page book theorems linked in the paper. These results concern exact conversion. Xu's separate questions about approximation, simultaneous errors and nonnegative maps are outside this note.

## Prior work identified during review

[Josh Winters, Appendix A, (A1)](https://hexagonmath.org/pdf/2612.04670v1#page=4) already proves the line branch of the underlying metric inequality for every odd cycle. Set $z_i=1-c_i+\sqrt{c_i^2-1}$. On three tips the condition $\sum z_i\ge1$ is exactly $Q\le P$. Moreover, the proof of (A6) implies the other branch with one extra estimate. If the total of Winters' local deficits is $H<2$, then his displayed bound gives $\sum z_i\le B/(\epsilon+B)$, where $\epsilon=(2-H)/4$ and $B=\sum\sqrt{b_i c_i}\le H/4$ in his notation. Hence $\sum z_i\le H/2$ and the same proof gives both branches. The unstrengthened metric envelope should therefore be treated as prior or a direct corollary. Our draft gives an independent proof and uses its equality and sharp stability analysis to derive the support theorem.

## Reproduction

Run in this directory with Python 3.9 or later and a current TeX Live installation.

```sh
python3 check_five_point.py
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode FivePoint.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode FivePoint.tex
```

The paper does not need computation. The separate Python check uses a central estimate plus 2,162 interval leaves for the critical equal-capacity inequality, 4,800 rational evaluations of the unequal pair identities, and exact primal and dual arithmetic on the support examples for $m=1,\ldots,12$. Neither the checks nor the TeX build constitute a Lean proof or an independent replay of the cited libraries.
