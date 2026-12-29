# A rigidity reduction using random repetitions of coordinates

Investigation. No conclusion about finite cotype.

Assume that for every m and ε>0 there are finite charges Tz in the Euclidean plane with
$\|z\|_\infty\le\|Tz\|_{TC}\le(1+\varepsilon)\|z\|_\infty$.
Write $X_s=Ts$ and fix for each sign s a finite plan $F_s$ of minimal cost, oriented toward positive mass, with $F_{-s}$ reversed. Fix 1-Lipschitz potentials $f_i$ with pairing $\langle f_i,Te_j\rangle=\delta_{ij}$. Thus the total integrated deficit $1-s_i(f_i\circ\gamma)'$ on s-segments is at most ε for each i. Segments carry their shipment mass times arc length. Geometric overlaps do not identify their parameter points.

## Proposed necessary condition

Fix d. There are arbitrarily accurate d-dimensional examples obtained by signed repetitions of coordinates in higher dimensions, with the following simultaneous property. Take any face of the signed d-cube, meaning a collection A on which one coordinate is fixed. For arbitrary nonnegative $a_z$ on A summing to one, concatenate the weighted segment flows $a_z F_z$ and, optionally, extra connectors of total cost $o(1)$, into finitely many oriented weighted paths and loops in any way preserving all weighted pieces. Allow subdivisions and splitting shipments. The total weighted cost of segments differing from the majority label of their respective paths tends to zero, uniformly in these choices. Extra connectors always count as discarded. All loops together have negligible total length. Here and below all o(1) terms are along the examples.

Consequently, if $Y=\sum_{z\in A}a_z X_z$ and $\|Y'-Y\|_{TC}=o(1)$, then there are zero-sum subcharges $Y'_z$ of $Y'$ splitting it conformally, with
$$
 \sum_{z\in A}\|Y'_z-a_z X_z\|_{TC}=o(1).
$$
Conformally means each atom is split using nonnegative fractions of its signed mass. The same choice of examples works for every such face, coefficient vector and perturbation. For the proof of this consequence add a minimal list of connectors for the difference and decompose into paths from actual negative terminals of $Y'$ to actual positive terminals and loops. Assign each path's two ends entirely to its majority label and sum. The cost of the misassigned pieces bounds the total error up to a factor of two. Finite network decomposition suffices here.

## Proof of the proposed condition

Take m large. Map d-signs to m-signs by $(Dz)_j=\sigma_j z_{k_j}$ with the $k_j$ independent uniform on $[d]$ and $\sigma_j$ independent fair signs. Omission of an index has probability tending to zero. Fix a face A and initial sign z in it. Conditional on $s=Dz$ the $k_j$ remain independent uniform.

Fix small $\rho>0$. Call a point of an s-segment with its oriented unit tangent e forward bad for this repetition if some unit-speed path starting there follows segments of the image face, possibly with arbitrary connectors, and satisfies the following requirements over a positive time interval [0,R].
* For every $r\in(0,R]$ the distance from the point at time r to the starting point plus $re$ is at most $\rho r$.
* For every j, the jth potential increment up to r differs by at most $\rho r$ from the integral of the jth signed label along the path up to r, using zero for connectors. Connector time is at most $\rho r$ for every such r.
* At time R the total time spent on labels other than s, excluding connectors, is more than $10d\rho R$.

For a second repetition with the same initial s, assume all ordered pairs $(k_j,k'_j)$ occur. No point can be forward bad for both. Compare the two witness paths up to $r=\min(R,R')$. Their endpoints are within $2\rho r$. The potential increments, multiplied by $s_j$, are thus within $2\rho r$. If $k'_j$ is the fixed face index, the second path has normalized jth increment at least $(1-2\rho)r$. On the first path every unit of time flipping that index j from s loses two units of normalized integral. Thus at most $3\rho r$ can be spent flipping j. As $k_j$ ranges over every index with $k'_j$ fixed, the total time on all labels different from s on the first path is at most $3d\rho r$. Interchange the two paths to bound the second, contradicting the shorter witness.

Define backward bad points by reversing paths and all signs. The same argument applies. To avoid any measurability issue with arbitrary witnesses, take K independent repetitions conditioned on s, and for each choose any measurable subset of its bad points. The resulting forward bad sets are disjoint whenever all pairs of repetition lists realize all pairs of indices. Failure probability is at most $K^2d^2(1-1/d^2)^m$ for d≥2. The same is true backward. There are finitely many repetition maps at fixed m. Taking suprema of measures of measurable subsets separately for each map gives expected bad length at most
$$
 2(1+\varepsilon)\big[1/K+K^2d^2(1-1/d^2)^m\big].
$$
In a fixed finite network decomposition the actual marked points in the argument below are measurable, by continuity and testing rational intermediate proportions along each path. Pull back these sets to the original segments. Splitting a segment across several paths cannot increase total bad length beyond its original mass times the length of the union. Sum the displayed bound over finitely many fixed face and label choices, then take K=m to infinity. One can choose the repetition good simultaneously for any prescribed finite list of ρ's, then take a diagonal sequence.

To use the bad point estimate, let a particular path decomposition be given. Write L for length and e₀ for the unit direction of its chord, arbitrary for a degenerate chord. For the jth coordinate fixed on the image face, the potential with that sign accumulates roughly the full length. Thus the sum of $L-|\Delta x|$ with multiplicities is at most $\varepsilon+2c$, where c is total connector cost. Loops already have total length at most this. Also
$$
 \int|\gamma'-e_0|^2=2(L-|\Delta x|).
$$
Apply the one-dimensional weak maximal inequality on each path to $|\gamma'-e_0|^2$, at threshold $\rho^2/4$, in both directions. Outside a total weighted length $O((\varepsilon+c)/\rho^2)$, the initial tangent e and each prefix average velocity differ by at most ρ. Both the backward and forward versions hold. For each of the m coordinates the nonconnector deficit is nonnegative with integral at most ε over the full plan. Use the same inequality for the sum of those deficits, and separately for connector time. Outside further length $O((m\varepsilon+c)/\rho)$, all prefixes meet the potential error bound after decreasing the working thresholds by a fixed factor. In particular these bounds are uniform over all decompositions and the connector choices.

At a remaining point of label s outside the repetition bad sets, both the forward and backward portions of its path have relative impurity at most $10d\rho+\rho$. The entire path therefore has this same relative impurity. Paths containing no such point have total cost bounded by the exceptional length plus connector cost. First choose fixed ρ, send K, m to infinity and $m\varepsilon,c$ to zero. Then send ρ to zero, using the diagonal sequence.

## Limitation

This only constructs a separate conformal disaggregation of the terminal charge for each requested face decomposition. It does not show that they refine one another or follow the same optimal transport routes. Opposite terminal masses can cancel on arbitrarily small scales in transportation norm. Treating them as if their pointwise signs were stable would be an error.
