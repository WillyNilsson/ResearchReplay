# AI review · Cross-audit of three-bridges.md

Check, 2026-12-29. No further mathematical gap seen after cross-checking the double-row argument. Key delicate points:

* Cumulative transport in §1 must bound the **sum** of signed horizontal spins over both rows at every internal cut. Each half-step alone need not telescope, while the paired sum does by conservation with U-turn spins summing to zero.
* A possible pole of $p_N^2 H_2$ must first annihilate its closure. Surjectivity from $L_N^4$ onto the closure kernel, including every vacant subset, is needed. There is no injectivity claim for closure. The leading-pole test uses a fixed regular $t$ at the limiting specialization so no interchange of $v\to0$ with the approaching divisor is needed.
* Coherent $K$ and local top reflection are checked in closure.md and coherent.py. Staying in positive or in negative strand conventions throughout, with the opposite terminal phases compensated, avoids confusion about the factors of $q$.
* Mixed source convergence uses the same fixed-width transient estimate as sa10 near the lists in question. A rational identity continued to other lists should be interpreted as a literal infinite sum only when convergence holds. All uses at the homogeneous combinatorial model are on the convergent branch.
* Exact3 initial grids were also run successfully here. The finite rational proof does not check the imported $D_{22}$ asymptotics, the later disordered-arm survival inference, or conformal invariance.
