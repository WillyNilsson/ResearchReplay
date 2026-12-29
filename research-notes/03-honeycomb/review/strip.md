# AI review · Checks on the strip calculations

These checks are part of the mathematical investigation and have no external referee status. The two arguments below answer different questions.

## Reduction with any number of crossings

Two readings of [the divided-power proof](../triple/reduction.md) found no gap, subject to the fixed-height and local covariance inputs in [the three-path proof](../triple/three-id.md). Points specifically checked were as follows.

* The column order puts the three alternatives for the first free exit in (2) in the correct ranges. A reflection and one translation on the smaller pack exchange the two half-lines of shifts. For $h\ge 2j$ they cover all shifts. The midpoint on the larger side means that of the prescribed inner top block.
* The generic-parameter calculations provide regular divided powers. They do not assume any analytic family of commuting physical tile matrices. In (5) the twisted product rule gives one copy of the symmetric factorial. When multiplying by $R$ on the right, terms with an odd index on the right vanish at the root and all even signs agree. A possible hidden contribution from singular factorials in (9) or (19) is excluded by the strict inequality $\lfloor\ell/2\rfloor>\lfloor a/8\rfloor$ when $\ell\ge2$ and $a\le2\ell+2$.
* We checked the adjoint phases by reversing the order of the site multipliers. In (17) the term containing $J X^{[a-1]}_k$ vanishes after passing $J$ through the divided power and using $J^2=0$. The cancellation of the marked top slot in (22) uses both $\beta(P,N)\Lambda(P,N,\tau)=1$ and $\Lambda(P-1,N-1,\tau)=0$. This cancellation works also on the branches with a leading $J$.
* We ran [the check](../triple/reduction-cert.py) and compared its two step tables, bounds on the child indices, flags and initial vectors with §§4–7. The finite computations plus the period-four argument cover all $j$. Individual finite strip examples would not justify extrapolation.

The transfer to $S_k$ needs the estimates in [the gluing proof](../deformation/all-arms.md), including two separate first-hit histories. In the lower induction, free ends on the upper side contribute two factors of order $H^{-1/4}$, and only the other $k-2$ top histories have to remain disjoint for this upper estimate. The power identity $2\Delta_{k-1}=5k/4-2+\sigma_{k-2}+\sigma_k$ then forces the lower bound. This review does not certify the imported exponents and tail estimates.

## The centered strip profile

* The positive-root analysis in [the edge note](../tracecheck/strip-edge.md) was separately checked against [the angular argument](../deformation/angular.md), including the projections, staircase inequality, sector deformation, weighted comparison, regularized tail and the two logarithmic coefficients. Its exponent $5/48$ belongs to the **square** of the strip polynomial.
* A reading of [the reflected calculation](../deformation/open.md) checked charge signs and phases, scalar powers, contour cancellations, the staircase estimate and final interpolation. For instance the effect of replacing $q_\ell$ by $q_\ell+(-1)^\ell$ in (7) at $Q=1$ uses $\sum_{\ell>0}(2(-1)^\ell-1)/\ell^2=-\pi^2/3$. With the stated constants this accounts for $32T/27$.
* Another reading caught a missing regular mean in the initial periodization. The factor $\exp[-17\lambda^2 Q^2/(3T)]$ is included in [the strip formula](../tracecheck/strip.md), (8), and the reflected calculation, (2). It is one in the neutral sector and differs from one by $O(1/T)$ in the charged sector. It preserves the limiting powers and the profile. The check of finite sine products in [open.py](../deformation/open.py) passes. The large-contour bounds use the earlier comparison and smearing estimates as inputs.

The statistical claim concerns an unnormalized mass at a fixed horizontal offset comparable to the height. The analytic function remains to be identified. Even the exact predicted function on the whole strip would leave the shape-dependence question in other domains.
