# Open problems and related results

Public research archive maintained for Willy Nilsson. These working papers, proofs and checks were developed with substantial AI assistance. They are open to correction and independent review. **We make no claim of priority for any result.** Literature searches are incomplete, and another proof may exist or be under review.

[Version history](HISTORY.md) · [GitHub push records](pushes.csv) · [Verification guide](VERIFICATION.md) · [Check file hashes and replay lists](audit.py) · [Earlier Borel papers](../proofatlas/borel/)

## Related preprints to read alongside the drafts

On 27 December 2026 we identified direct overlaps with Jim Broadbent on Baudier–Lancien [Problem 24](https://hexagonmath.org/abs/2612.09355v1) and [Problem 27](https://hexagonmath.org/abs/2612.09354v1), and with Wentao Li on ProofAtlas [418](https://hexagonmath.org/abs/2612.09246v1) and [466](https://hexagonmath.org/abs/2612.09233v1). The project notes compare the [sphere bounds](lp/), [linear compression](universal/), [density assumptions](kalton/) and [Borel applications](../proofatlas/borel/). The PDFs are dated snapshots. Please use the guides as well for literature updates.

## Manuscripts

### Banach spaces and metric embeddings

| Source question or subject | Manuscript | Evidence and scope |
|---|---|---|
| Baudier and Lancien, [Problem 27](https://arxiv.org/abs/2512.00817v1), p. 256 | [A sharp coarse embedding of c₀ into a space with separable bidual](universal/paths.pdf) | Lean proves existence at every distance and sharp coarse distortion three. [Broadbent](https://hexagonmath.org/abs/2612.09354v1) also answers Problem 27 by a snowflake embedding. [Files](universal/) |
| Kalton, [Problems 6.1 and 6.2](https://doi.org/10.1093/qmath/ham018) and [Baudier, Schlumprecht and Zsák, Problem A](https://arxiv.org/abs/2309.11391v1) | [Stable metrics at arbitrary density and weak compactness](kalton/stable.pdf) | Lean covers the arbitrary-density reflexive theorem, sharpness and optimal controls. The extension to relatively weakly compact sets is in prose. [Li](https://hexagonmath.org/abs/2612.09246v1) also has the separable result and sharp constant. [Files](kalton/) |
| Kalton's question in [Rosendal, Question 1](https://arxiv.org/abs/1610.01070v1) and Baudier–Lancien, Problem 1 | [Coarse and uniform embeddability differ for Banach spaces](coarse/coarse.pdf) | Lean verifies a counterexample to the coarse-to-uniform implication and a single target for every separable metric source. [Files](coarse/) |
| [Braga et al., Problem 1.1](https://arxiv.org/abs/1909.12132v1) and [Baudier et al., Problem 5.15](https://arxiv.org/abs/2004.04806v1) | [Sharp metric universality with finitely many separable duals](universal/metrics.pdf) | Written proof for all separable metric spaces, with exact constants and an isometry criterion. [Broadbent](https://hexagonmath.org/abs/2612.09354v1) obtains all snowflakes with separable third dual. [Files](universal/) |
| Baudier–Lancien, Problem 27 and variants for c₀ | [Sharp embeddings of c₀ with finitely many separable duals](universal/duals.pdf) | Written proof using tail suprema. Prescribing an odd number of separable duals is cheaper for c₀ than for all separable metrics. [Files](universal/) |
| Lipschitz-free spaces and [Sarı, Remark 9](https://arxiv.org/abs/2608.04117v2) | [Sharp universal embeddings into a separable dual](universal/gauges.pdf) | Written proof including the linear version. The universal square-root case is isometric. [Files](universal/) |
| [Haller, §3, item 3](https://arxiv.org/abs/2609.16230v1) | [The size of finite Lipschitz-free models](cardinal/cardinal.pdf) | Sharp growth on a logarithmic scale. The Lean upper bound is unconditional. The main formal lower bound takes three estimates from Xie as hypotheses. The paper also gives an independent Gaussian bound. [Files](cardinal/) |
| [Baudier and Lancien, Problem 24](https://arxiv.org/abs/2512.00817v1), p. 222 | [No coarse embedding from Lₚ to ℓₚ for p > 2](lp/lebesgue.pdf) | Lean covers the negative answer on the real unit interval, the mixed obstruction and uniform collapse. The sharp sphere coefficient one is proved in prose. [Broadbent](https://hexagonmath.org/abs/2612.09355v1) also answers Problem 24, with coefficient two. [Files](lp/) |
| Radius growth versus expansion for function-space targets | [Sharp growth bounds for embeddings into Lq](growth/growth.pdf) | Written proof of a trade-off with matching examples. A finite-dimensional logarithmic gap remains at α = 2/q. [Files](growth/) |
| [Baudier and Lancien, Problem 10](https://arxiv.org/abs/2512.00817v1), p. 97 | [A countable test for bounded sequences in dual spaces](collapse/collapse.pdf) | Written construction of a bounded discrete space. Its free space has the Radon–Nikodým property and cannot embed linearly into a separable dual. [Files](collapse/) |
| [Baudier and Lancien, Problem 23](https://arxiv.org/abs/2512.00817v1), p. 219 | [Sharp distortion for finite sums of sequence spaces](mixed/mixed.pdf) | Written negative answer for coarse Lipschitz embeddings, with an exact formula for finitely many rows. [Files](mixed/) |
| Isomorphism and embeddability in a compact family of norm codes | [Linear structure inside a single Lipschitz class](hierarchy/hierarchy.pdf) | Written complexity result. The earlier rigidity questions are credited to [OpenAI](https://doi.org/10.83295/dcdz-8kgf). [Files](hierarchy/) |
| [Braga, Problem 8.4](https://arxiv.org/abs/1808.03254v1) | [Coarse embeddings and quasi-reflexivity](braga/braga.pdf) | Written proof for a quasi-reflexive target admitting an asymptotically uniformly smooth norm. Stronger conclusions require an extra source hypothesis. [Files](braga/) |
| [Fovelle, Problems 5 and 7](https://arxiv.org/abs/2106.04297v3) | [Hamming concentration from the bidual quotient](hc/hc.pdf) | Written proof with a positive answer to 5 and a negative one to 7. The separate exponent question in Problem 3 remains open here. [Files](hc/) |
| [Fovelle, Problem 6](https://arxiv.org/abs/2106.04297v3) and [Baudier et al., Problem 5.1](https://arxiv.org/abs/2004.04805v1) | [Johnson graphs in spaces without asymptotic c₀](jgraph/jgraph.pdf) | Written embedding theorem, with a characterization in quasi-reflexive spaces. [Files](jgraph/) |
| [Baudier and Lancien, Problem 26](https://arxiv.org/abs/2512.00817v1), p. 235 | [Hamming graphs without bounded concentration](sparse/sparse.pdf) | Written counterexample with slowly growing full-distance constants and separable iterated duals. [Files](sparse/) |
| [Ferenczi, Louveau and Rosendal, Problem 23](https://arxiv.org/abs/math/0610289v1), p. 19 | [Uniform homeomorphism of separable Banach spaces is a complete analytic equivalence relation](uniform/uniform.pdf) | Written reduction within a family of reflexive spaces with unconditional bases. This problem has different numbering from Baudier–Lancien. [Files](uniform/) |
| [Baudier and Lancien, Problem 33](https://arxiv.org/abs/2512.00817v1) and [Kalton, Problem 6.5](https://doi.org/10.1093/qmath/ham018) | [Optimal property Q without reflexive embeddability](layers/layers.pdf) | Lean checks the countable metric counterexample at constant one and both distortion formulae. The Schur example in prose has infimum one without attainment. [Files](layers/) |
| [Kalton, Problems 6.4 and 6.5](https://doi.org/10.1093/qmath/ham018) and [Baudier–Lancien, Problems 33–34](https://arxiv.org/abs/2512.00817v1) | [Weak sequential completeness and nonlinear embeddings](wsc/weak.pdf) | Lean covers the two necessity results in Problem 6.4 and quantitative upper estimates. The property Q consequences and the Schur dual construction are in prose. [Files](wsc/) |
| [Braga and Swift, Problem 1.3](https://arxiv.org/abs/1704.04468v2) and [Braga, Problems 7.1–7.2](https://arxiv.org/abs/1607.06127v2) | [One separated sphere in a superstable Banach space](superstable/superstable.pdf) | Written proof including the ℓ₁ endpoint. The literal wording of Kalton 6.6 excludes this necessary case. [Files](superstable/) |

### Large-scale geometry and groups

| Source question or subject | Manuscript | Evidence and scope |
|---|---|---|
| [Dranishnikov and Sapir, Question 1.8](https://arxiv.org/abs/1008.3868v4) and [Bedwell, Problem 8.6](https://arxiv.org/abs/1404.0421) | [Exponential controlled dimension growth](control/diameter.pdf) | Two Lean-checked constructions of groups with prescribed growth and oscillation. The guide separates consequences of earlier work. [Files](control/) |
| [Dranishnikov and Sapir, Question 3.9](https://arxiv.org/abs/1008.3868v4) | [Polylogarithmic dimension of integer lattices at fixed scale](lattice/lattice.pdf) | Lean covers the coloring estimates and small ranks. Two subquestions answered. Boundedness in all ranks remains open here. [Files](lattice/) |
| [Juschenko et al., Question 1.11](https://arxiv.org/abs/1503.04977v1) and [Chaudkhari et al.](https://arxiv.org/abs/2212.00348v3) | [Small Schreier graphs and failure of extensive amenability](canopy/canopy.pdf) | Sharp threshold for rooted growth. Uniform growth remains separate. Lean checks the counterexample to Question 4.14 and a finite estimate with hypotheses. [Files](canopy/) |

### Probability, graphs and percolation

| Source question or subject | Manuscript | Evidence and scope |
|---|---|---|
| [Van den Berg, Häggström and Kahn](https://doi.org/10.1002/rsa.20102), conjecture following Theorem 3.6 | [Disjoint forward clusters in mixed percolation](bhk/mixed.pdf) | A six-vertex counterexample in Lean and an exact enumeration of 128 states. Further bounds are in prose. [Files](bhk/) |
| [Flammant, Conjecture 2.2](https://arxiv.org/abs/2609.03492v2) and [Physics Commons PC-90611](https://openrsi.foundation/openrsi-physics/commons/p/PC-090611/) | [Reaching a boundary vertex whose increasing event occurs](relay/relay.pdf) | Written proof with numerical checks. The best general error rate remains open here. [Files](relay/) |
| [Esperet and Stehlík](https://arxiv.org/abs/1509.07716v2), projective quadrangulations | [Odd cycle transversals above the square root](projective/width.pdf) | Counterexamples for every k ≥ 7. Lean checks the graph statements for the 48-vertex example. The embedding and infinite family are written proofs. [Files](projective/) |
| [Nakamoto and Ozeki, Questions 16–18](https://ajc.maths.uq.edu.au/pdf/67/ajc_v67_p101.pdf) | [Small color classes on nonorientable surfaces](smallclasses/small.pdf) | Three positive and one negative conclusion, with the small-class convention explained in the guide. Lean checks the cylinder estimate under explicit hypotheses. [Files](smallclasses/) |
| [Aldous and Fill, Open Problem 14.8](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=463) | [The sharp loss in the harmonic bound for meeting times](harmonic/harmonic.pdf) | Quantitative orders in five classes. Prior negative answers are credited. The extent of overlap with Cao is uncertain. [Files](harmonic/) |
| [Flammant, Conjecture 2.2](https://arxiv.org/abs/2609.03492v2) | [Reaching a boundary vertex whose increasing event occurs, alternative proof](relay/alternative.pdf) | Second written argument for independent edges. Both papers address the same question. [Files](relay/) |

### Consensus times on graphs

| Source question or subject | Manuscript | Evidence and scope |
|---|---|---|
| [Schubr, edition 3, Questions 7.1–7.3](https://doi.org/10.5281/zenodo.25638991) | [Extremal diversity times on graphs and the barbell limit](extremal/extremal.pdf) | All-distinct start. Eventual unique birth–death maximizer and sharp expansions. Written proof with a finite arithmetic check. [Files](extremal/) |
| [Iwamasa and Masuda (2014)](https://doi.org/10.1103/PhysRevE.90.012816), uniform sender | [The invasion process from balanced binary colors](extremal/binary/invasion.pdf) | The eventual maximizer is the balanced double star. Two finite calculations support the written proof. [Files](extremal/binary/) |
| [Iwamasa and Masuda (2014)](https://arxiv.org/abs/1404.6360v2), uniform receiver | [Sharp asymptotic consensus times for the voter model](extremal/voter/voter.pdf) | Sharp constant and stability, with a computer-assisted bound over 242 intervals. [Files](extremal/voter/) |
| Exact integer maximization for the voter model | [Which barbell maximizes voter consensus time?](extremal/voter/optimal.pdf) | Written proof of eventual uniqueness, using the preceding asymptotic bound for the global conclusion. No effective threshold. [Files](extremal/voter/) |
| Exchangeable initial laws | [Which initial colors change the optimal voter graph?](extremal/voter/exchangeable.pdf) | Written reduction to three candidate sizes with a transition estimate. The exact critical window is unresolved. [Files](extremal/voter/) |
| [Iwamasa and Masuda (2014)](https://arxiv.org/abs/1404.6360v2), uniform edge | [The lollipop profile for voter consensus under link dynamics](extremal/link/link.pdf) | Lollipops and related graph sequences, with interval arithmetic. The unrestricted graph question remains open here. [Files](extremal/link/) |

### Analysis and geometric measure theory

| Source question or subject | Manuscript | Evidence and scope |
|---|---|---|
| Hardy–Littlewood maximal operators | [Weak maximal inequalities on cubes, power sums and nearly Euclidean balls](maximal/maximal.pdf) | Lean checks qualitative unboundedness from failure of negative type. The Euclidean problem and prior cube exponent are credited separately. [Files](maximal/) |
| Geometric case of [Erdős Problem 120](https://www.erdosproblems.com/120) | [Long missed blocks at every geometric ratio](orbits/orbits.pdf) | Quantitative and perturbation results in prose. [Zhang](https://doi.org/10.5281/zenodo.23305280) already treated simultaneous avoidance. The general similarity question remains open here. [Files](orbits/) |
| [Bukh, §7](https://arxiv.org/abs/math/0703856v2), tree avoidance and a dilation formula | [Avoiding labelled trees at one scale and at several scales](bukh/trees.pdf) | Written arguments and two exact rational tests. A positive result for supersaturability and a counterexample to the proposed maximum. [Files](bukh/) |
| [Jung and Lai, Conjecture 4.8](https://arxiv.org/abs/2410.01275v2) and [Jung, Lai and Mooroogen, Conjectures 3.1 and 3.4](https://arxiv.org/abs/2412.11062v2) | [One null set for all dilates of a perfect set](perfect/perfect.pdf) | Lean checks the core results, including the case of patterns with uncountable closure. Countable patterns in general remain outside this result. [Files](perfect/) |
| Extension to arbitrary dimensions and a prescribed locally finite measure | [A null set for analytic images of a fixed set](perfect/analytic.pdf) | Written proof for uncountable real analytic images and a separate derivative-modulus theorem. [Files](perfect/) |
| [Feng, Lai and Xiong, after Theorem 1.4](https://arxiv.org/abs/2312.01319v1) | [A Cantor set inside every set of positive measure](perfect/smooth.pdf) | Written proof for a Cantor set and for finite sums of sparse infinite sequences. The C¹ change of coordinates can depend on the target. [Files](perfect/) |
| [Feng, Lai and Xiong, after Theorem 1.4](https://arxiv.org/abs/2312.01319v1) | [Splitting scales and bi-Lipschitz universality](splits/splits.pdf) | Written proof of a sufficient condition, an obstruction and a necessary packing bound. The two conditions leave a gap. [Files](splits/) |

### Discrete and convex geometry

| Source question or subject | Manuscript | Evidence and scope |
|---|---|---|
| Brass's conjecture in [Swanepoel, Conjecture 10](https://arxiv.org/abs/1702.00066v2) | [Unit distances in normed three-space](brass/brass.pdf) | Lean verifies the geometric core construction assuming the exclusion from [Ziegler, Proposition 5.3](https://hexagonmath.org/abs/2612.08598v1). The extremal counts and classification in dimension three are written proofs. [Files](brass/) |
| [Hujter and Lángi, Problems 1 and 3](https://arxiv.org/abs/1206.0892v2) | [Multiple Borsuk covers in three dimensions](wheels/wheels.pdf) | Lean checks the finite positive answer to Problem 1. The counterexamples to Problem 3 have a written proof and a finite diagnostic. [Files](wheels/) |
| [Damian and O’Rourke (2003)](https://arxiv.org/abs/cs/0304023v2) | [Circular partitions of polygons and the tangent indisk conjecture](partitions/round.pdf) | Written proof with finite interval checks. The tangent-indisk conjecture fails. [Kish](https://hexagonmath.org/abs/2612.06099v1) already treated the unrestricted finite square. [Files](partitions/) |
| Growth-rate question related to [Erdős Problem 706](https://erdosledger.com/problems/706) | [The exponential rate of chromatic numbers with several forbidden distances](rate/rate.pdf) | Written proof of the exponential base using an earlier lower bound. The original polynomial question was already resolved. [Files](rate/) |
| Consequence of [Ziegler, Proposition 5.3](https://hexagonmath.org/abs/2612.08598v1) | [A minimum-volume proof of the strict antipodal obstruction in three dimensions](brass/obstruction.pdf) | Alternative written proof of the exclusion of K₂,₂,₂,₂. Ziegler proves a stronger result about links of four-cycles. [Files](brass/) |

### Earlier ProofAtlas studies

| Source question or subject | Manuscript | Evidence and scope |
|---|---|---|
| Rank 485, identification under stated positivity assumptions | [The two-atom threshold for identification in hierarchical causal models](earlier/causal.pdf) | Complexity of a fixed-law problem. Finite rational checks only. [Sun](https://hexagonmath.org/abs/2612.07836v1) has related identification results. [Files](earlier/) |
| Rank 293, geometric consequences for substitution windows | [Boundary dimensions of Pisot substitution windows from a pair of words](earlier/pisot.pdf) | The original spectral result has earlier proofs. The extension to boundary dimension has finite checks. The entropy argument is in prose. [Files](earlier/) |
| Rank 473, Tammes problem | [Exact packing on the sphere and compact semialgebraic sets](earlier/packing.pdf) | Technical note about an algorithm and its complexity. No new optimal configuration is claimed. [Files](earlier/) |
| Rank 96, arithmetic quantum limits | [Arithmetic quantum limits on products](earlier/product.pdf) | Explanatory scope correction with [precedent](https://arxiv.org/abs/2202.04379). The irreducible case is outside this note. [Files](earlier/) |

## Which numbering system?

[ProofAtlas](https://www.proofatlas.ai/open-problems/) ranks can change. In the edition checked on 27 December 2026, [rank 418](https://www.proofatlas.ai/open-problems/#problem-coarse-embedding-separable-reflexive-banach-spaces-stable-metric-spaces) is the separable coarse case of Kalton's question. [Rank 27](https://www.proofatlas.ai/open-problems/#problem-the-fontaine-mazur-conjecture-on-geometric-galois-representations) is the Fontaine–Mazur conjecture and is unrelated to the book's Problem 27. The earlier [Borel project](../proofatlas/borel/) addresses [rank 466](https://www.proofatlas.ai/open-problems/#problem-borel-equidecomposition-of-equal-measure-bounded-borel-sets-in-r3).

## Reading and reproducing a draft

Each folder identifies the source question, the strength of the conclusion and any limits on verification. An accompanying Lean project covers the declarations listed in that project's guide. Finite tests, where supplied, have their own narrower scope. Neither a proof checker nor a literature search establishes originality or peer review.

Use a commit permalink for the version you cite. The [version notes](HISTORY.md) separate public commits from private working dates. [SHA256SUMS](SHA256SUMS) records the current files. Run `sha256sum -c SHA256SUMS` from this directory. The older checks at the repository root are independent.
