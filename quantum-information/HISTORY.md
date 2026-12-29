# Manuscript history and scope

## 29 December 2026

The [initial public snapshot](https://github.com/WillyNilsson/ResearchReplay/tree/d1136b32dcdb76a3a0786e6c932b7fb569269f80/quantum-information) contains seven manuscripts, their sources and finite checks. The present revision changes the first two papers and adds supporting checks. The five other manuscripts retain their original bytes. Git records a public trail for these texts. Questions about prior work require a separate comparison.

### [How entanglement orders quantum channels](order.pdf)

- Theorems 2.2–2.3 cover discontinuous pure-state scores and give one probe per failed simulation and sufficiently large fixed Bob dimension. It works simultaneously for the normalized symmetric concave scores and entanglement cost. Alice's memory is polynomial in the indicated dimensions and inverse guessing gap. The common gain may be tiny.
- Theorem 4.1 compares actual output entanglement. The sharp factor is the reciprocal of the largest probability of exact simulation with a success flag. A single witness works across the Rényi convex roofs of orders zero through one, their regularizations, formation, cost and a prescribed finite set of rank thresholds. The auxiliary dimensions for approaching this sharp factor may be extremely large.
- Theorem 4.4 explains why Schmidt number by itself gives less information. It tests whether that probability is positive. Corollary 4.5 bounds how much growth can go undetected by all binary comparisons. Its leading constant is asymptotically sharp. No exact general finite-dimensional optimum is asserted there.
- Theorem 5.1 concerns a different ratio, the deficits from the logarithmic dimensional maximum. Sections 5 and 6 distinguish what is proved for formation and cost, including the hypotheses on mutual information, separability and partial transpose.

The motivation includes [Kołodyński, Rana and Streltsov, p. 5](https://arxiv.org/pdf/1903.08663#page=5). The setting allows an idle memory within the laboratory containing the channel. The [guessing-game comparison](https://arxiv.org/abs/1512.07016), [construction of entanglement monotones](https://arxiv.org/abs/quant-ph/9807077) and [operational meaning of regularized formation](https://arxiv.org/abs/quant-ph/0008134) are prior results.

### [What binary tests miss in quantum evolution](binary.pdf)

- Theorem 5.6 gives a smooth three-level example where three orthogonal messages and a single fixed measurement detect a failure of positive propagation. They need no memory. The example uses unequal priors. Its improvement is about 0.296 percentage points. Corollary 5.7 gives the distinct equal-prior statements. Theorem 1.1 keeps positive propagation while losing complete positivity.
- Theorems 2.1 and 2.3 relate binary erasure tests to sharp information coefficients. Theorem 3.9 reduces positivity of expansion to a uniform test on pairs of vectors. It covers finite sandwiched orders strictly above one and Petz orders strictly between one and two. Positivity is shared. The actual constants may differ.
- Corollary 3.10 distinguishes pointwise from uniform positivity. Theorem 3.11 gives a sharp output-dimension threshold for retaining a positive fraction of relative entropy at fixed reference size while excluding exact recovery even probabilistically. The open-order dimension bound there is a lower bound.

See [Rivas, p. 8](https://arxiv.org/pdf/2209.03584#page=8) for the divisibility question. The complete entropy contraction formula, product and conditional results have substantial antecedents in [Xie I](https://doi.org/10.5281/zenodo.24047595), [Xie II](https://doi.org/10.5281/zenodo.24068417) and [Sandhu](https://doi.org/10.5281/zenodo.24218265). The [TrureTuring record](https://github.com/the-omega-institute/trureturing/blob/25df7392fcbab78f20659aaa75330cef21723b08/Library/QuantumChannels/hirchegeorgenuradhawilde2026conditional.md) contains the reverse-Doeblin counterexample, special filters and heralded-recovery comparison. The papers credit these results. No priority claim is made for them.

## Checking the arguments

All seven manuscripts are proposed written proofs with substantial AI contributions. The [reference index](references.tsv) identifies the cited records. Matching an identifier does not validate the associated proof. Numerical precision, finite samples and algebraic identities have narrower scope than the general results.

The new Python checks can be run separately or together with the original suite via [replay.py](replay.py). Each has a matching text log.

| Part | Diagnostic scripts |
|---|---|
| Dynamics and binary order | [Three messages](check_crossed.py), [equal priors](check_uniform.py), [erasure comparison](check_expansion.py), [entropy](check_entropy.py) |
| Finite memory and Rényi orders | [Endpoints](check_endpoint.py), [finite examples](check_finite.py), [Petz estimate](check_threshold.py), [order two](check_sandtwo.py), [strip identities](check_conditionsand.py), [two-vector proof](check_petzconverse.py), [dimension examples](check_dimensions.py) |
| Entanglement and post-processing | [Continuous scores](check_roofs.py), [rank](check_rank.py), [simultaneous tests](check_allroofs.py), [cost](check_cost.py), [two signals](check_twocost.py) |
| Probability of simulation | [Bell duals and rank witnesses](check_heralded.py), [exact phase characters](check_heralded_one.py), [binary comparison](check_binaryfactor.py) |

The two-vector proof uses estimates uniform over input pairs. The core-state argument allows unbounded spectator dimensions. Neither quantifier is verified by sampling. No Lean certificate or independent human review of these revisions is asserted.
