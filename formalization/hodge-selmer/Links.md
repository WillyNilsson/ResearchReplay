# Additional Selmer implications

All labels and line numbers refer to `research-notes/historical-problems/selmer-patterns/selmer.tex` at the pinned revision.

## Graph restriction, §5, lines 2235–2263

`Nilsson/Exterior.lean` completes the connection described at the end of `GraphCoordinates.md` independently of the coordinate version. The final declaration is **`Nilsson.Graph.graph_bound`** for Lemma `lem:graphs`. It uses actual Mathlib exterior powers. R denotes R₀. Take finite binary vector spaces R, U, any binary target H, a nonempty index type I and arbitrary subspaces Wᵢ⁰ of R. The sum in `Graph.domain` is the supremum of the images of ∧²(Wᵢ⁰ × U) inside ∧²(R × U). The analogous sum over graphs is `Graph.graphSpace`. Its inclusion is `Graph.graph_le`, and `Graph.portion` views it inside the domain.

The given linear Δ is defined only on that domain and is nonzero on each vertical wedge of an independent pair from U. The number of linear maps L from R to U for which Δ fails to be injective on the graph sum, multiplied by 2^dim U, is at most 3 · 2^choose(dim R,2) times the number of linear maps. This is the stated probability bound after clearing positive denominators.

* `Graph.detects` finds two linear functionals whose determinant pairing with a given nonzero exterior vector equals one, by taking a nonzero exterior basis coefficient.
* `Graph.pure` and `Graph.expand` compute the effect of adding the two corresponding rank-one maps. The coefficient of the vertical wedge is exactly that determinant. The proof extends from decomposable wedges to all exterior vectors by span induction.
* `Graph.ambient_bound` uses `Nilsson.graph_union`. In `Graph.graph_bound` a linear extension of Δ to the ambient exterior square gives a possibly larger bad set. Only vertical wedges are needed to check the detection hypothesis for this extension. No basis-wedge containment in the original domain is presumed.

## Restricting the second difference, §7, lines 2779–2926

In `Nilsson.Obstruction` the field is ZMod 2. `Obstruction.lean`, `Blocks.lean` and `Corners.lean` handle deterministic parts of Lemma `lem:ramsey`.

1. `matrix_obstruction` proves equation `eq:matrixobstruction` for every symmetric bilinear T on 3 by 3 matrices with T(A,A)=A. In fact `rankOne_obstruction` gives A=a pᵗ and B=c qᵗ. The direct computation in `annihilator` expresses S₀(e₀,e₀)−S₁(e₀,e₁)−S₁(e₁,e₀) as a combination of nine annihilator tests. Applying this functional in both coordinates would force 1=0 if every allowed test vanished.
2. `block_rank` works on matrices indexed by I × Fin 5 for every finite I. It assumes symmetry, the diagonal identity and `Stable`. This last condition consists of three coefficient equalities on matrix units. An output row or column outside a common input block can be moved to position 4 in its block. A first input row outside the other input row block and the output row block can be moved to position 3. The proof uses two frames with columns eᵢ−e₃ and eᵢ−e₄ and proves their biorthogonality. Separate local witnesses suffice. `cross_zero`, `left_out` and `right_out` give the cancellations, and `amplify` produces an identity matrix of tests. For some x,y the rank of the form xᵗT(A,B)y on the subspace xᵗA=0, Ay=0 is at least |I|.
3. `high_corner` works with an arbitrary family of binary bilinear forms S(x,y) on a finite-dimensional V, each tested on its own subspace K(x,y). The `Grid` data give a common linear map from matrices to V taking the indicated controls into K, and an expansion on its image as xᵗT(A,B)y plus a term in x and a term in y. `four` cancels the last two terms. `four_bound` proves rank subadditivity here including the change of domains. If |I| > 4r, some member of the family restricted to its own K has rank > r.

[Ramsey.md](Ramsey.md) explains how the subsequent modules discharge the block-selection, control and sampling conditions and prove the full uniform statement in `Nilsson.Obstruction.ramsey`. The arithmetic realization of `eq:hessian` and `eq:obshess` is external.

## Simultaneous realizations, §8.2, lines 3126–3190

**`Nilsson.Selmer.joint_prescription`** in `Nilsson/Joint.lean` combines `Digits.digits_polynomial` with `Selmer.Data.entire_group` and `Selmer.Data.sha_double`. It handles q=L+2≥2. The elementary case q=1 is covered by the abstract group calculation if its initial pairing is given.

Fix finitely many twists, each with a finite ordered coordinate type. A plan for a twist gives sorted exponents dᵢ+1 ≤ q and a fixed-point-free involution pairing equal exponents. The selected entries across all twists are precisely k<i with dᵢ>0. For a fixed number of selected entries and L there is a uniform rank cutoff under `Digits.TensorInverse`. For any finite bit set assume the following.

* At each bit choice and each twist a `Fiber` supplies the cochain and pairing model from `Selmer.md`, pointwise two-primary torsion, and a surjection to the proposed quotient with 2-divisible kernel. The groups themselves can depend on the bits.
* In columns of exponent one the prescribed upper triangle already holds modulo two. In each selected entry M is twice the specified polynomial output modulo 2^q. The divided output is given by L+1 weighted digits with integer polynomial degrees ≤ j+2.
* Every nonzero binary combination of the selected lowest-digit polar forms has rank strictly above the cutoff.

The theorem obtains a **single** bit assignment for which every whole group is the prescribed product, every quotient is two copies of the product on the earlier indices of the pairs, and the quotient maps are injective. `Plan.sufficient_divided` proves the modulus conversion for all required columns. No choice of a bit assignment meeting the triangular prescription is assumed. The family of arithmetic realizations, the high-rank hypothesis, positive proportions, and necessity in `thm:allsha` remain outside this implication.
