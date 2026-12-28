# Nonlinear Banach geometry

## [Newer manuscripts and reading guide](embeddings/)

The newer papers give a classification for arbitrary finite iterations of Lebesgue norms, bounds for sequence targets, and results on metric universality and Ramsey theory. They include PDF and LaTeX files with [separate reproduction instructions](embeddings/#reproducing-the-manuscripts). All are AI-assisted working drafts for independent review. There is no claim of priority.

| Question | Where to start |
|---|---|
| When can a map preserve small or large distances in a mixed norm? | [Ordered exponent test](embeddings/papers/patterns.pdf) and [full distance bounds](embeddings/papers/suffix.pdf) |
| What changes if every target norm uses counting measure? | [Collapse at arbitrary finite depth](embeddings/papers/levels.pdf) |
| Can cotype two coexist with coarse universality? | [Optimal compression and exact universality](embeddings/papers/endpoint.pdf) |
| Does the linear Kwapień–Schütt inequality imply its metric version? | [Six-page counterexample](embeddings/papers/ks.pdf) and [logarithmic strengthening](embeddings/papers/kslog.pdf) |
| What is the sharp graph rate on the Pisier–Xu spaces? | [The two indices and the two logarithmic cases](embeddings/papers/px.pdf) |
| When does small scalar spectral norm force small vector-valued spectral norm on regular graphs? | [The majorant criterion and all pairs of rates](embeddings/papers/graphgap.pdf) |
| Can every curved norm be replaced by a fully curved one? | [Renorming and the sphere criterion](embeddings/papers/curved.pdf) |
| Does uniform curvature imply a power bound? | [Pisier’s question and all possible rates of decay](embeddings/papers/moduli.pdf) |
| Does ordinary Markov type imply maximal Markov type? | [Weak, strong and maximal Markov type](embeddings/papers/maximal.pdf) |
| Does testing only edge steps suffice for Markov type two on graphs? | [A quantile criterion for maximal Markov type](embeddings/papers/quantile.pdf) |
| How well can $\ell_q^n$ be represented on a line on average? | [Average distortion into the real line](embeddings/papers/averages.pdf) |
| What does it cost to cap every distance in an $\ell_p$ ball at one? | [Capping distances in Lebesgue spaces](embeddings/papers/cap.pdf) |
| How close to Euclidean space must finite-dimensional subspaces be to force hereditary approximation? | [Hereditary approximation](embeddings/papers/hap.pdf) |
| What estimates do Mazur maps give on symmetric ideals and their quotients? | [Power estimates for Mazur maps](embeddings/papers/mazur.pdf) |
| How far can $n$ points of $L_p$, Schatten classes or the Kalton–Peck space be from Hilbert space? | [The nonlinear Lewis problem](embeddings/papers/lewis.pdf) |
| Can a nonlinear map preserve all distances in $L_p$ within $1+\epsilon$ in fewer than every fixed power of the number of points, for $1<p<\infty$? | [Subpolynomial metric dimension reduction](embeddings/papers/metric.pdf) |
| Which Banach spaces allow linear reduction to logarithmic dimension at bounded distortion? | [The linear Johnson–Lindenstrauss property](embeddings/papers/jl.pdf) |
| Can a linear map preserve any $n$ points of $L_1$ in a quarter as many coordinates? | [The linear dimension reduction profile](embeddings/papers/profile.pdf) |
| How many coordinates must be sampled to preserve all pairwise distances? | [Sharp sampling bounds for sums of metric powers](embeddings/papers/sampler.pdf) |
| Can a nearly Euclidean block basis be longer than the last coordinate of its first vector? | [Gowers’s question and sharp support bounds](embeddings/papers/gowers.pdf) |
| How many blocks suffice to witness arbitrary distortion in Hilbert space? | [The first Schreier family and all $\ell_p$ for $1<p<\infty$](embeddings/papers/schreier.pdf) |
| Is every uniformly convex Banach lattice arbitrarily distortable? | [Maurey’s question and subquotients](embeddings/papers/distortion.pdf) |
| Does the sphere of every uniformly curved space embed uniformly into Hilbert space? | [Uniform embeddings and operator estimates](embeddings/papers/curvature.pdf) |
| Can one fixed function reproduce every Lipschitz pattern on a compact set under a unit translation? | [Universal patterns and sharp constants](embeddings/papers/translations.pdf) |
| How much can one Lipschitz map attain on every copy of a simplex? | [Sharp surjections and stability](embeddings/papers/simplex.pdf) |
| Which finite distances are forced by color or density? | [Metric powers](embeddings/papers/shuffle.pdf), [spheres](embeddings/papers/canonical.pdf) and [mixed norms](embeddings/papers/lines.pdf) |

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
