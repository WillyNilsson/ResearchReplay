# Lemma 13 on random subspaces

[Selmer patterns, §7.2, lines 2779–2926](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L2779-L2926) gives Lemma `lem:ramsey` and equation `eq:matrixobstruction`. The two final declarations in [Nilsson/Ramsey.lean](Nilsson/Ramsey.lean) are **`Nilsson.Obstruction.ramsey`** and **`Nilsson.Obstruction.exists_good`**. This proves the full finite-vector-space lemma, including uniformity, with no external combinatorial or probabilistic hypothesis. See the corresponding entries in [the statement log](logs/statements.log).

## Quantifiers and dictionary

Use a finite index type I with decidable equality. For each i fix a finite linearly ordered type Dᵢ of positions. Take any natural rank bound r and real ε > 0. There exists an integer n such that for **all** families Wᵢ of finite vector spaces over F₂ of dimensions at least n and **all** componentwise bilinear maps b as below, the sample space is nonempty and the probability of at least one offending combination is strictly less than ε. Thus n is independent of every Wᵢ and b. The second theorem sets ε = 1 to obtain a sample where all the ranks exceed r.

All Lean names here are in `Nilsson.Obstruction` except `Nilsson.Box.density`.

| Manuscript | Lean |
|---|---|
| 𝒟, the finite direct sum of alternating forms | `Controls W` is the dependent product of `AltSpace (W i)`. Membership in each factor means A(x,x) = 0 for every x. |
| Symmetric b with b(A,A) = A | `Output W` takes two controls to a bilinear form on Wᵢ for each i. The hypotheses are bᵢ(A,B) = bᵢ(B,A) and bᵢ(A,A) = Aᵢ for all i,A,B. No symmetry on the Wᵢ arguments is imposed. |
| Independent uniform ordered independent tuples | `Sample D W` is the product over i of the subtypes of tuples satisfying `LinearIndependent`. `Box.density` is the uniform expectation of a real indicator on this finite product. The proof constructs a sample from a basis under the dimension threshold. |
| 𝒟ᵤ | `allowed D W v` requires Aᵢ(vᵢⱼ,t) = 0 for every i,j,t. These generate all the required vanishing conditions by linearity in vᵢⱼ. |
| Nonzero combination of entries with a < c | `Pattern D` is a nonempty finite subset of the disjoint union of strictly ordered pairs in each Dᵢ. Over F₂ the support specifies the entire nonzero coefficient vector. `combination` sums those evaluations of b. |
| Bad sample | `low` compares the rank of the restriction in **both** arguments to `allowed` with r. Rank is the dimension of the image of the associated map to the dual. The event is existence of any pattern of rank ≤ r. |

## Proof and bounds

1. [Links.md](Links.md) describes the three-dimensional obstruction, amplification in blocks of five and comparison of four restrictions. A direct annihilating functional gives the obstruction. The construction permits different local witnesses on different blocks.
2. [Box.md](Box.md) proves the independent affine box estimate for an arbitrary set of pairs of density at least δ. The cost of dependence with a fixed independent J-tuple in E is at most 2^(|J|+2L+2)/|E|. The threshold requires this to be strictly below δ^(2^(2L)).
3. `Partite.lean` proves `partite_subset` by finite pigeonhole and induction. In the six positions of a coefficient table, a group that occurs once can move its index arbitrarily within its block. To add one group to the induction, ask the earlier result for larger blocks, reserve the first positions of all other groups and color each candidate by the complete finite list of tests against those reserved positions. Choose five candidates with the same list. This weaker property suffices for all three equations of `Stable`. Full order homogeneity is unnecessary.
4. `Select.lean` gives dual coordinates on every independent box and uses the preceding result with separate row and column groups indexed by Bool × Fin (4r+1). `select_stable` verifies the three equations on matrix units. `Cross.lean` constructs the cross block D(z,w) = P(z)ᵀ A Q(w). Inserting D plus its transpose recovers A on the diagonal of the restricted tensor. It also proves the control conditions and separates the row and column terms. `PairRank.lean` combines these results in `pair_rank`. Unlike the earlier `density_bound`, it needs no extraction hypothesis.
5. `Control.lean` inserts an alternating form in just one component. `Expand.lean` proves that selecting any term of any nonempty pattern leaves a sum of two single-variable expressions when its two vectors vary. Strict ordering excludes the reversed pair. `Slice.lean` applies the pair bound to this unrestricted variation on the actual product of alternating spaces.
6. `Resample.lean` reindexes the sample as a dependent sum over the rest of the vectors with an admissible pair in the distinguished component. `PairSample.lean` proves that restricting to independent extensions costs a factor of at most two when 2^(|J|+2)/|E| ≤ 1/2. Summing over the fibers keeps their actual weights. A union bound over all patterns works even though the pair and component selected depend on the pattern.
7. For m patterns use δ = ε/(2m+1). The side length L comes from the partite argument at 4r+1 blocks. `Threshold.lean` chooses one dimension threshold meeting both size conditions for all |J| bounded by the maximum of the |Dᵢ|. The proof uses the elementary lower bound |E| ≥ dim E. These bounds are sufficient for convergence and give no practical estimate on the required dimensions.

## Scope of the application

The arithmetic use after the lemma still requires the construction of the joint spaces, the switches and the affine section, and verification of the symmetric Hessian and diagonal identity. Applying this bound to the projected cochain tests requires the identifications at `eq:hessian` and `eq:obshess`. [Weighted.md](Weighted.md) explains how the final theorem `joint_controls` derives the needed ranks once the mixed-difference identity is supplied. The finite lemma alone supplies no count of twists.
