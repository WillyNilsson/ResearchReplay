# Nonlinear Banach geometry

The [28 December embedding manuscripts](embeddings/) extend the mixed-norm results, including the case of two-level targets. They also cover compression at cotype two and strict snowflakes of Lebesgue spaces.

## Drafts of 27 December 2026

Six working papers prepared for Willy Nilsson with substantial AI assistance from ChatGPT and Codex. These are the drafts dated 27 December 2026. **We make no claim of priority.** The literature search is incomplete. The arguments are open for independent review. None of these six manuscripts has been formally verified in full or peer reviewed.

## Reading guide

| Manuscript | Main question or claim | Source |
|---|---|---|
| [A sharp embedding dichotomy for mixed norms and sequence targets](papers/mixed.pdf) | Theorem 1 proposes a classification for finite iterations of sequence and function spaces mapping into a sequence space. Sections 7–8 give a separate threshold for a family of function-space targets. | [TeX](source/mixed.tex) |
| [Uniform universality implies coarse universality in the same Banach space](papers/universality.pdf) | A uniform separation test on the sphere of c₀ gives simultaneous uniform and coarse embeddings of all separable metric spaces into the same target. | [TeX](source/universality.tex) |
| [Uniform homeomorphism inside a single class at net distance zero](papers/nets.pdf) | A family at net distance zero can still have complete analytic uniform homeomorphism. Uses the projection argument of the complexity paper below. | [TeX](source/nets.tex) |
| [One reflexive Banach space with complete analytic balls at every positive radius](papers/complexity.pdf) | A single reflexive center works for four distances at all positive finite radii. The conclusions for other distances have restricted radii. | [TeX](source/complexity.tex) |
| [Small images of almost Euclidean spheres and separation at exact distances](papers/spheres.pdf) | Concentration for weakly sequentially incomplete sources, including a sharp separation estimate for stable targets. Some applications use the universality paper above. | [TeX](source/spheres.tex) |
| [Sharp simultaneous metric universality and a rank criterion for isometries](papers/gauges.pdf) | Which transformations of distance can share a target with prescribed separable duals? See also the [earlier construction](../open-problems/universal/metrics.pdf). | [TeX](source/gauges.tex) |

## Scope and related work

**Mixed norms.** For the function target $L_q[0,1]$ and source $\ell_p(\ell_r)$ with $1\le r\le 2$ and $r<p$, the proposed threshold is $q\ge 2p/r$. At $p=2$, $r=1$ the negative range includes [Naor and Schechtman, Question 3.2](https://arxiv.org/abs/1501.05213v2). Their Proposition 3.1 gives the positive range for that example. The centered estimate in Section 7 is especially worth checking. Compare [Luo, Wang and Zhou](https://arxiv.org/abs/2610.03407v2) on the metric Kwapień–Schütt inequality and [Li](https://hexagonmath.org/abs/2612.04560v1) on power transforms. The separate [Hexagon manuscript 2612.09355](https://hexagonmath.org/abs/2612.09355v1) and our [earlier Problem 24 manuscript](../open-problems/lp/) already address the matching-exponent case of the Lebesgue-to-sequence obstruction. The older [Problem 23 paper](../open-problems/mixed/) concerns coarse Lipschitz embeddings into sums and has a different scope.

**Coarse and uniform embeddings.** Our [earlier counterexample](../open-problems/coarse/) treats the implication from coarse to uniform. The new universality paper concerns the other direction for special sources. The unrestricted implication for arbitrary Banach spaces is outside its conclusions. See [Rosendal, Theorem 3 and Problem 12](https://arxiv.org/abs/2304.03675v1). The [earlier weak sequential completeness](../open-problems/wsc/) and [classification](../open-problems/uniform/) papers contain other related results. Each Lean project in the earlier archive has a separate statement of its formal scope.

## Reproducing the documents

Run `python3 verify.py` from this directory. The script checks [SHA-256 digests](SHA256SUMS.txt), runs pdfLaTeX three times per paper with [shared.tex](source/shared.tex), and compares text page by page with the archived PDFs using Poppler. Running titles and page numbers are added separately to the archived copies. The comparison omits those margins. Different TeX or Poppler versions may change pagination or text extraction. The script checks document reproduction only. Mathematical correctness requires separate review.
