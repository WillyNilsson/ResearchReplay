# Conditional obstruction via complemented Euclidean sections of weighted planar graph BV

Reduction for review, not a resolution of the planar problem.

For a finite oriented planar multigraph H, let C(H) be the space of real divergence-free edge currents, norm Σ ℓ_e |c_e| for positive costs ℓ. For connected H this is isometric to scalar BV on the plane dual graph modulo constants, with weighted variation Σ ℓ_e |f(left e)−f(right e)|. The inclusion follows by telescoping, and equality by dimension from Euler's formula. Disconnected components can be joined by bridges without changing the current space or its norm. Orientations are arbitrary and currents may have either sign.

**Claim.** If the transportation cost space of the Euclidean plane has no finite Rademacher cotype, there is an absolute K such that for every n≥1 some weighted planar graph BV has a K-complemented K-isomorphic copy of ℓ₂^n. Equivalently, on suitable graphs there are factorizations of I_{ℓ₂ⁿ} through C(H) of uniformly bounded norm product. Moreover the embeddings are restrictions of a map on ℓ₁^{2n} taking separate coordinates to disjoint edge sets before imposing the divergence-free condition.

## Choice of signs

Take m=2n. We need an m×n matrix S of signs, rows s indexed by labels 1,…,m, such that for all a∈ℝ^m,

    ||a||₂ ≤ C ( ||a||₁/√m + ||Sᵀa||₂/√n ).     (1)

Here and below the constant is independent of n. For completeness, choose independent fair signs. For any fixed unit a, the n coordinates of Sᵀa are independent copies X of a normalized Rademacher sum. They have E X²=1 and E exp(tX)≤exp(t²/2), so P(|X|≥u)≤2 exp(−u²/2). Consequently E exp(c|X²−1|)≤C for an absolute c>0. Taylor expansion using centering gives E exp(t(X²−1))≤exp(C' t²) for |t|≤c/2. Chernoff yields P(| ||Sᵀa||₂²/n−1 |>1/4)≤2exp(−c'n). Take k=⌊αn⌋, with α>0 fixed small, and a 1/8-net on each unit k-support sphere. At most (em/k)^k 17^k net points occur. For all sufficiently large n there is a choice good on every net. On each support the quadratic error operator has norm ≤(1−2/8)^{−1}/4 by approximating the maximizing unit vector, hence Sᵀ/√n has singular values between 1/2 and 2 on every k-sparse subspace. Arrange indices in decreasing absolute value, in blocks B_j of k except perhaps the last. Then Σ_{j≥2}||a_{B_j}||₂≤||a||₁/√k. Apply the lower estimate to the first block and upper estimates to the others to obtain (1). Bounded n are trivial after increasing C. In particular E=ker Sᵀ has dimension at least n and ||a||₁≥c√m||a||₂ on E. Write Q for the orthogonal projection onto E.

## Construction

Failure of finite cotype persists for the equivalent Manhattan ground metric. By Maurey–Pisier, finite support approximation and discretization, for every ε>0 there exist finite zero-mass charges x_1,…,x_n on a finite square Manhattan grid with

    ||b||∞ ≤ ||Σ_i b_i x_i||_TC ≤ (1+ε)||b||∞.

All charges can be taken on the same grid by moving finitely many atoms arbitrarily little. Choose 1-Lipschitz scalar potentials φ_i with ⟨φ_i,x_j⟩=δ_{ij}, by Hahn–Banach. For each label s let F_s be an optimal grid flow toward the positive part of Σ s_i x_i, using shortest grid paths. Its cost d_s lies in [1,1+ε].

Give every used edge a separate parallel copy for each label using it, with orientation that makes that label's F_s positive. Omit unused edges. This is a planar multigraph; the F_s now have pairwise disjoint supports. For an edge e write r_e for its original length, s(e) for its label, and

    δ_e = max_i |s(e)_i − Δ_e φ_i/r_e|,
    ℓ_e = r_e (1+√m δ_e).

Since |Δ_e φ_i|≤r_e, the absolute value in δ_e equals 1−s(e)_i Δ_e φ_i/r_e, so summing over i gives

    Σ_{e:s(e)=s} r_e δ_e F_s(e) ≤ n(d_s−1) ≤ n ε.

Fix ε small enough that d_s+√m n ε≤2. Then ||F_s||_{ℓ₁(ℓ)}≤2 for every s. These flows are not individually cycles, but

    J:E→C(H),   Jb=(1/√m)Σ_s b_s F_s

is well-defined because its divergence vanishes by Sᵀb=0. Its norm is at most 2 by Cauchy–Schwarz.

For c∈C(H) put a_s(c)=Σ_{e:s(e)=s}r_e c_e. For every i, summation by parts gives Σ_e c_e Δ_e φ_i=0. Hence

    ||a(c)||₁≤Σ_e r_e|c_e|,
    ||Sᵀa(c)||₂≤√n Σ_e r_e δ_e |c_e|.

By (1), T:C(H)→E given by T(c)=√m Q a(c) has norm at most C. The composition TJ=Q diag(d_s)|_E is positive self-adjoint with spectrum in [1,1+ε] on E. Composing with its inverse gives a uniformly bounded left inverse of J. Restricting to any n-dimensional subspace of E and using orthogonal projection proves the claim.

## Exact equal-cost version

There is no need to change the Manhattan lengths on the whole graph. Instead, subdivide an occupied edge for different labels as above, and replace only those parallel arcs' weights by rational approximations from above to ℓ_e. The cycle-space norm changes by at most factor two. After common scaling, subdivide each arc into its integer number of unit edges. Divergence at the added degree-two vertices forces constant current along each subdivided arc. This gives unweighted C(H) and hence unweighted edge-counting BV on the dual (a planar multigraph). This observation gives no bounded-degree assertion and no embedding of the altered lengths into the original Manhattan plane.

## Equivalent maximal vector BV growth

Let K_H(D) be the ratio between the H₀⊗_π C(H) norm and Σ_e ℓ_e |W_e|₂ for H₀=ℓ₂^D and H₀-valued divergence-free edge currents W. The elementary general upper bound is √D by coordinate decomposition and Cauchy–Schwarz. In the example W_e=F_{s(e)}(e) Qe_{s(e)} with H₀=E has vector cost ≤2m. Pairing its tensor with T has trace √m tr_E(Q diag(d_s)|_E)≥√m dim E, giving K_H(dim E)≥c√m. Thus any uniform o(√D) upper estimate for weighted planar graph BV would already imply finite cotype. This improves the exponent of the conditional obstruction only after passing to arbitrary planar graphs. It does not imply the same √D obstruction on a faithful Manhattan grid with all its original edges.

## Quantized refinement with exact primal and dual increments

A second necessary condition can be stated purely for graphs with unit edges and two labels on each edge. Use a fixed integer sign matrix S with rows s, spanning ℝ^n, and E=ker Sᵀ. Let Q be its orthogonal projection. Suppose any set of at most k distinct rows s is independent and any k distinct columns Qe_s are independent, with k≥4. This is possible for arbitrarily large k. For example take n=4^r and S the stack of a Sylvester sign Hadamard matrix H and H multiplied on the right by diagonal signs (−1)^{x·y} on columns indexed by pairs of binary strings of length r. The two orthonormal bases H/√n and H diag(signs)/√n have cross inner products of magnitude 1/√n by summing first over x. Every principal k by k Gram submatrix of the normalized rows is positive definite for k<1+√n by strict diagonal dominance. Since Q=I−SSᵀ/(2n), the same is true of Qe_s after normalization. This choice is independent of the random construction above and no full proportional Kashin claim for these structured signs is needed.

Failure of finite cotype implies that, for this fixed S and arbitrarily small η>0, there is a nonempty finite oriented plane multigraph, with primal vertex potential Φ in ℝ^n and dual face potential Y in E, such that on every edge e, oriented from tail to head,

    Φ(head)−Φ(tail)=α_e ∈ {±s:s row of S},
    Y(left face)−Y(right face)=Qe_{b_e}   for a row index b_e,

and all but η times the number of edges satisfy α_e=s_{b_e}. The count is unweighted. A connected component can be taken by averaging; each has its own dual potentials. Each b_e is a coordinate index, not a vector.

To prove this refinement, start with the parallel split graph in the preceding construction with original lengths r_e. All input lengths, charges, plans and potentials may be rational. Indeed the grid and charges can be approximated rationally with arbitrarily small change in the distortion, then rescaled by a rational factor. Optimal plans have rational extreme points, and the feasible linear system for the calibrating potentials has rational data. For each arc with b_e=s, let τ_e=F_s(e)>0. Then e↦τ_e Qe_s is a vector circulation by linearity of the divergences. Use any fixed rational right inverse of Sᵀ to express

    Δ_e Φ−r_e s=Σ_t c_{e,t} t,   Σ_t |c_{e,t}|≤C_S r_e δ_e.

Replace this arc by a serial chain with principal step r_e s and additional steps |c_{e,t}| sign(c_{e,t}) t for the nonzero coefficients; carry the same circulation throughout the chain. Although this lengthens a graph route, the original potential values on original vertices are unchanged, and the extra product of lengths and fluxes is at most C_S m n ε by the calibration estimates. Principal products have total Σ_s d_s≥m. Scale all primal lengths by a common denominator and all fluxes by a second common denominator, then split each chain link of integer length L into L unit serial links. Replace each unit link with integer flux M by M parallel unit copies. The primal and dual increments above follow by direct construction and planar exactness. The fraction of mismatched edges is at most C_S n ε.

This reduction does not give a weighted planar embedding of the expanded graph into a faithful square grid. In fact it forgets much of the Euclidean geometry. Any uniform positive mismatch-density lower bound would suffice for the negative answer to the original question.

## Quantized angle count

Write B for the number of mismatched edges in a connected graph of the preceding type. There are no loops or bridges since both increments are nonzero. Assign the discrete angular distance 0 to equal oriented labels, π to opposite labels and π/2 to different underlying labels. This is the distance between signed coordinate vectors on a unit sphere. Around each vertex use the cyclic sequence of outgoing dual labels Qe_b with sign set by whether the edge orientation agrees with the outgoing direction. Around each face use the cyclic sequence of primal labels α oriented along the boundary walk. Both sequences sum to zero. A sequence with t≤k distinct underlying labels therefore contains both signs of each of those labels. Its total cyclic angular distance is at least 2π by the triangle inequality between an antipodal pair and back. A sequence with t>k has at least t transitions between different underlying labels, hence angular distance at least tπ/2.

At each corner where the two edges match the prescribed label identification, the vertex angle and the face turn add to π, because traversal reverses exactly one of the outgoing signs. At other corners their sum is at most 2π, and there are at most 4B such corners, counting incidences with multiplicities. Euler's formula now gives

    4+(1/2) Σ_{z:t_z>k}(t_z−4) ≤ 4B,

with z ranging over primal vertices and faces. This rules out a perfectly matched finite graph and controls the total number of distinct-label incidents at high-order junctions by the defect count. It does not bound the ratio B/|edges|. A large flat region of degree-four tiles contributes no surplus to this argument.

## Threshold caveat

For real-valued lengths and flows one could contract all primal edges shorter than t, and independently all dual edges shorter than u, retaining the edges with r≥t and τ≥u. Edges short on both sides create an obstruction. The primal and dual contractions are not generally dual to one another. In matroid terms, with E partitioned between C={r<t, τ≥u}, D={r≥t, τ<u}, B={r<t, τ<u}, R={r≥t, τ≥u}, perform the C contractions and D deletions first. A remaining parallel connection through B can collapse both the endpoints and incident faces of a retained edge R when independently contracting B in primal and dual. Padded partitions at scales t,u make a single tiny edge have simultaneous separation probability of order rτ/(tu), but integrating this bound across scales loses logarithms. I have not found a valid multiscale amortization.
