# From constrained entries to labelled samples

These are extensions of the [conditional twist problem](Twists.md) in the brief, without a theorem number in the pinned text. All names below start with `Nilsson.`. The three parts can be used separately.

## The full rank interval without injectivity

In `Defect.lean` and `DefectLaw.lean` take linear maps p : V → A and T : V → W over any field k. Set K = ker p, C = T(K), D = K ∩ ker T, v = dim V, w = dim W, c = dim C and δ = dim D. Write Fᵤ = T + U ∘ p and fᵤ for its map V/K → W/C.

* `Defect.projectionKernel` identifies the kernel of the surjective kernel projection with D. `Defect.kernelSplit` gives ker Fᵤ ≃ ker fᵤ × D. Its first component is the natural projection by `Defect.kernelSplit_fst`. The splitting of the other component uses a chosen section. This works even for infinite-dimensional spaces.
* For finite-dimensional V, `Defect.forced_dim` and `Defect.rank_formula` give c + δ = dim K and rank Fᵤ = rank fᵤ + c. If W is also finite-dimensional, `Defect.attainable` proves that a given r occurs precisely when c ≤ r ≤ min(v−δ,w). The proof embeds k^(r−c) in both quotients and splits the first embedding, then realizes the resulting map by an actual U. In particular `Defect.exists_full` characterizes occurrence of rank min(v,w) by δ ≤ max(v−w,0).
* For finite spaces over a field with Q elements, put m = dim(V/K) and n = dim(W/C). `Defect.rank_law` transports every rank event. `Defect.maximal_exact` counts U attaining min(v−δ,w) by Q^(dim A · w − mn) times the product of Q^max(m,n) − Q^i over 0 ≤ i < min(m,n). `Defect.failure_bound` and `Defect.failure_probability` bound the proportion below this attainable maximum by Q^(−|v−δ−w|). In particular when δ > max(v−w,0), the uncorrected rank target fails for every U.

## Inert coordinates and the original equations

`InertCoordinates.lean`, `InertSampling.lean`, `InertSystem.lean` and `InertRank.lean` use the namespace `Inert`. The input `System` consists of three linear maps on the original unknown space V, a fixed block H : V → B, coordinates z : V → (Option I → k), and forced terms t : V → W. The distinguished inert position is `none`. For X = ker H, take p to be z restricted to X modulo the span of the all-ones vector, and T = t restricted to X.

* `ker_difference` and `anchor` identify this literal quotient with k^I by the differences zᵢ − z₀. `System.rigid_iff` says that T is injective on ker p precisely when Hx = tx = 0 and constant inert coordinates imply x = 0.
* Let M have row and column types ι and κ. Entries a range over **all** solutions of Ma = b with b arbitrary. Fix deleted positions D ⊆ κ, a bijection e : ρ × I ≃ D and coordinates w : k^ρ ≃ₗ W. For each v, `test_apply` evaluates the stacked system as (Hv, tv + w((∑ᵢ aₑ₍ᵣ,ᵢ₎ (zᵢ(v)−z₀(v)))ᵣ)). `System.afterFixed` and `System.rank_stacked` reduce the kernel and subtract rank H. `System.quotientKernel` and `System.quotientKernel_apply` give the further kernel equivalence under rigidity.
* Assume the finite-field setting and `SupportBound M D`, meaning that each nonzero row combination of M has support strictly larger than |D|. Then `raw_fiber` gives exactly Q^(|κ|−|ι|−|D|) solutions for each U. `raw_event` and `quotient_event` give exact event counts before and after the Hom-space quotient. The proof uses the [deletion argument](Deletion.md), with no separate randomness assumption.
* With rigidity, `maximal_exact` gives the above product formula for the stacked rank target min(dim V, rank H + dim W), multiplied by the number of raw solutions per U. Use X in place of V and dim A = |I|. `failure_probability` bounds the exceptional proportion by Q^(−|dim X − dim W|). H may have redundant rows.

## Repeated labels and approximate laws

`BinarySpectrum.lean`, `BinaryBound.lean`, `Draws.lean` and `InertDraw.lean` use k = ZMod 2. A `Sampling.Draw` has a finite sample type Ω, nonnegative weights aₓ, and arbitrary functions from samples to maps Uₓ and to labels. Several samples can give the same map or the same label. The weights need only be normalized over the entire `Sampling.Mixture`. Spaces and maps may vary between cells.

* A regular cell at d has T injective on ker p and |dim V − dim W| ≥ d, with V already the space after fixed equations. If M is its mass and b(U) the sum of weights over U, `Sampling.Draw.by_variation` bounds the failure mass by 2^(−d) M + ∑ᵤ max(b(U)−M/#Hom,0).
* `Sampling.Binary.orthogonal`, `parseval`, `energy_formula`, `mass_square` and `weighted_event` prove a second estimate by orthogonality and Cauchy–Schwarz. In `Sampling.Draw.by_spectrum` the additive error is the square root of the product of 2^(−d) and the sum over **nonzero** dual linear forms λ on Hom(A,W) of (∑ₓ aₓ (−1)^λ(Uₓ))². No independence of entries or labels is used.
* `Inert.draw` starts with weighted samples mapping into Ma = b. `Inert.regular_iff` and `Inert.rank_test` connect its hypotheses and success event to the stacked system. Under the support bound, `Inert.raw_tv` bounds the deviation by that of the aggregate masses on solutions. `Inert.flat_loss` shows that constant aggregate masses on solutions suffice for zero sampling loss on regular cells.
* `Sampling.Mixture.bound` uses the smaller error on each regular cell and charges the total mass of irregular cells. `many` gives the resulting lower bound on mass in a set containing every positive-weight successful label. `failure_tends_to_zero` assumes d → ∞ and the sum of charges → 0. `infinitely_many` also requires the mass of each fixed finite set of labels to tend to zero and a proof that every positive-weight successful sample gives a label satisfying the target predicate.

The remaining application is arithmetic. It must construct these systems and sample weights from twists, verify the support and rigidity or defect hypotheses where used, estimate the gaps and exceptional mass, control the joint sums or variation, prove escape and identify the rank conclusion with the desired Selmer property. None of those inputs is assumed to follow from the finite results.
