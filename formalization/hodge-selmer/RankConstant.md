# Identifying the two rank defects

This extends [Ranks.md](Ranks.md) and [FiniteCycle.md](FiniteCycle.md) for [ranks.tex](https://github.com/WillyNilsson/ResearchReplay/blob/7278881a6680d57cd7e0eb40858b913a53abb5e9/gln-research/hodge/lefschetz-ranks/ranks.tex) at that revision. The source targets are Lemma `spread` and `endo` (lines 217–233), the first assertion of Theorem `growth`, Proposition `constant` and its independence consequence (lines 591–614). The main declarations are in `Nilsson.CycleRank.Strings`.

## What is identified

Let n = r+1. Use ordinary strings S on total cohomology and a rational algebra of correspondences A containing the raising operator L as in [Ranks](Ranks.md). On the full grade H^r(X), `full` is exactly the algebra of actions x ↦ z(Lx) with z in A lowering degree by two. `s` is its defect, defined by the largest rank of the u-th power, u = dim H^r(X). The primitive action is instead on the root space in degree r.

* `constant` proves that the primitive defect is s given the earlier inverse maps and rational trace on the full algebra. `vanishing` proves B(X) ↔ s = 0 from these same hypotheses. This proves the equivalence needed as a parameter in the earlier finite test.
* [RankTests](Nilsson/RankTests.lean) gives `Slots.common`. Assume the earlier inverses, the two-slot model with rational traces on one section, and two `Nilsson.FiniteCycle.Section` inputs with v < w, the same s, a, complementary series p and p(0) = 1. The conclusion supplies a first differing index t, an increment of exactly one there, the indicator of B at v/a+1, B ↔ s = 0, and s = a(t−1)−v. It includes the growth difference formula when X,Y are the two exponents with common constant C. For every integer N ≥ 0 the mass in the projective-bundle calculation equals N²s/2.
* [RankWitness](Nilsson/RankWitness.lean) gives `Slots.witness`. Assume s > 0, the earlier inverses and two-slot data as above, transpose law, product and cup data on the primitive block in degree r, realization of the null classes in the chosen family and the embedding of the real algebraic numbers. It constructs α, its preimage x and a realizing bundle with only c_(r+2) = Nα possibly nonzero in positive degree. Every positive Chern class is numerically trivial. The theorem supplies a positive algebraic root for k = 2, μ = N²s/2 and an actual nonzero y in the kernel of (ξ+tH)^(e+1). The restricted tests are **not** assumed here.
* [RankIndependence](Nilsson/RankIndependence.lean) proves `Nilsson.FiniteCycle.independence` from two pairs of section models, allowing different characteristic-zero fields and different complementary series. Equal v,w,a and equal rank sequences force equal defects by uniqueness of the first differing index.

## Algebra and earlier inverses

[RankGraded](Nilsson/RankGraded.lean) and [RankFull](Nilsson/RankFull.lean) construct the full action algebra, proving closure under products by the degree rule on zLw. [RankPrior](Nilsson/RankPrior.lean) subtracts the last primitive inverse from the ordinary inverse in degree r. This leaves an algebraic operator using only previously split strings. Composing with L gives the projector onto their part of H^r(X). [RankIdentify](Nilsson/RankIdentify.lean) constructs the retraction onto the primitive space and verifies both directions of the corner identification using actual operators.

[RankCompression](Nilsson/RankCompression.lean) treats an arbitrary smaller action J on V inside a larger action I on W. The hypotheses on inclusion j and retraction π are πj = 1, 1−jπ ∈ I, πIj ⊆ J and jJπ ⊆ I. For a trace identity p of J, 1−j(1−p)π is a trace identity of I. Its complement has the same rank as 1−p. This proves `Nilsson.CycleRank.Compression.defect_eq` for rationally traced I without an assumption about a numerical quotient. [RankConstant](Nilsson/RankConstant.lean) applies this and the earlier string induction.

[RankSpread](Nilsson/RankSpread.lean) proves `spread` from weak restriction injectivity, push-pull equal to dL, commutation of pullback with raising, and the localized expression of each inverse on the section. The argument proves that dz is a two-sided inverse on the appropriate grades. [RankSlots](Nilsson/RankSlots.lean) proves `Slots.endo`, the equality of the section action algebra with ℚ times the identity plus the full zL algebra acting by zero on the vanishing part. Its hypotheses include d > 0, projection and restriction identities, algebraicity of pulled-back ambient terms, and the incidence-localization expression as a scalar plus such a term. `Slots.rational` derives the requisite trace property on the full algebra from the section trace.

## Remaining inputs

The proof does not construct the generic hypersurface, prove the existence of the incidence-localized cycle or prove weak Lefschetz, the trace formula or the group and realization hypotheses in the linked notes. The coefficient independence conclusion requires agreement of the two rank sequences and dimensions. No comparison theorem between cohomology theories, and no new proof of strict rank inequality, is claimed.

Build with `lake build Nilsson.RankWitness Nilsson.RankIndependence`.
