# Independent affine boxes in a dense set

This covers the density step in Lemma 13 (`lem:ramsey`), §7.2, lines 2845–2866 of `research-notes/historical-problems/selmer-patterns/selmer.tex` at the pinned revision. The Lean file is `Nilsson/Box.lean`. Every name below is in `Nilsson.Box`. Density means the uniform average of the indicator function.

## Main result

`independent_box` works in an arbitrary finite vector space E over ℤ/2. Let u be a fixed linearly independent family indexed by a finite set J. Let P be any predicate on E × E with density at least δ ≥ 0. For a natural number L, assume

    2^(|J| + 2L + 2) / |E| < δ^(2^(2L)).

Then there are anchors x,y and two L-tuples X,Y such that the concatenation of u, x, y, X and Y is linearly independent, and for **every** pair of binary coefficient vectors a,b of length L one has

    P(x + ∑ᵢ aᵢ Xᵢ, y + ∑ᵢ bᵢ Yᵢ).

Thus the directions give bases of two L-dimensional subspaces. For fixed positive δ, L and |J|, the displayed finite bound holds for all sufficiently large dimensions since |E| is two to the dimension. The Lean theorem uses the explicit inequality.

## Proof components

* `density_cut` gives the expected lower bound δ² after intersecting P with a translate by a uniform random increment sent through any additive homomorphism. The proof uses translation invariance and Cauchy–Schwarz.
* `density_corners` proves the lower bound δ^(2^n) for all 2^n binary corners using n shifts. They can come through different additive homomorphisms. `density_anchored` includes the two independently sampled anchors in the tuple.
* `dependent_bound` bounds the probability that a random I-indexed tuple is dependent together with u by 2^(|I|+|J|)/|E|. Each relation involving a sampled vector has probability 1/|E| by translating that vector. A nontrivial relation on only the fixed vectors is impossible. The union bound counts all coefficient choices, which leaves some slack.
* `anchored_independent` compares the two bounds. Two blocks of coordinate inclusions give `independent_box`.

For the complete argument, including selecting the pair, controlling the restriction and returning to independent tuples, see [Ramsey.md](Ramsey.md).
