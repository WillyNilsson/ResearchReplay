# A horizontal displacement surgery

Internal draft conditional on the estimates and conclusions of `direct.md` and `simple-upgrade.md`. The goal is to transfer unnormalized critical chord masses under small changes of domains and marked positions, not to evaluate any limiting mass.

## Assertion

Work with a fixed smooth bounded marked Jordan domain as in those notes, and two converging approximations with the same limiting marked data. The two pure flat patches persist with the same normals and a common positive radius. Use ordinary inner approximations, or require the full admissible patch on the inner side of each marked cut and eventual inclusion of every compact interior subset. The lattice scale is $R$ on both sides. Write $Z_R,Z'_R$ for the corresponding chord masses.

Then $Z'_R/Z_R\to1$, and the two normalized curve laws can be coupled at distance tending to zero in probability, for the uniform curve distance modulo increasing reparametrization. The argument is sequential, so it is uniform for convergent families retaining the stated compact geometric bounds. All assertions depend in particular on the cited preprint inputs of the preceding notes.

Translate both marks and their domain together to align their sources. This is a lattice translation by $o(R)$. It remains to compare a terminal displacement $\Delta=o(R)$. Take two nonparallel pure normals $N_i$ with $N_i\cdot(b-a)>0$. Their tangential unit lattice vectors form a lattice basis, so split the terminal shift into these two directions, both partial shifts of order $o(R)$. An intermediate approximation can keep the source fixed and move the terminal chart rigidly by the first shift, smoothly tapering off outside it. Thus we treat a single horizontal displacement $\Delta$, with vertical $N$ fixed. The two terminal heights $H$ in these vertical coordinates are identical.

## Two good middles

Use the trials and fixed refinement of §§1 and 4 of `direct.md`. Reserve $p>96$ of the disjoint interior triples there, but now fix one small dyadic $\delta>0$. Except for an input mass $o_\delta(1)R^{-5/4}$ in the iterated limit, at least two of these triples have successes at this **one** parameter. Indeed the case of one success pays $C R^{-2}\delta^{-2}$ in the calculation there using that success, and gains $C\delta^{(p-1)/16}$ from the other failures. With no success, continue from $\delta$ to successively smaller dyadics, charging the first success against the preceding failures as in (7) of that note. The sum and the last total failure obey the same little-oh estimate. Choose $\delta$ small enough first. At this fixed value we can also exclude every retreat of scale below $\tau R$, with arbitrarily small probability loss by (6) of that note, taking $\tau>0$ small afterwards.

Select the first two successes by a fixed deterministic ordering. On each choose an M piece with residual height at least $\delta R$, breaking ties by a fixed rule. All probes at its two ends reach heights at least $\kappa R$, for $\kappa>0$ fixed after the preceding choices. The two pieces are disjoint. Call the residuals $Y$ and $Y_*$. The latter pays for the exact displacement, leaving the former free to be tested. More precisely, for any nonnegative $F$ of the first residual, the input integral of $F(Y)$, with the trial probabilities, on these compact choices is bounded by

$$
C_{\delta,\tau}\, R^{-5/4}
   \int_{\delta R\le \mathrm{ht}(\sigma)\le C R}
      F(\sigma)\, R^{-\alpha}\,d\mathcal R(\sigma),
  \qquad \alpha=3/4 .
\tag{1}
$$

Here the residual is read in its original vertical orientation, or reflected and rotated as appropriate for the fixed orientation. This is (2) and (3) of `direct.md`, using the full tested-string integration, the $Y_*$ atom, and (4) there at the ends. Fix all types and the choice of pieces first, then drop restrictions other than the needed tests and the indicated $Y$ restriction. In the compact regime the number of records of this kind is bounded and the tails of the two outer chains are summable. The bound also holds when $F$ is one of finitely many functions chosen according to position in the fixed record.

## Coupling one renewal block

Put $k=\lfloor\varepsilon R^\alpha\rfloor$. For any fixed $J$, the part of the normalized occurrence measure on the right of (1) with fewer than $J k$ jumps costs at most $J k R^{-\alpha}$. In all other strings the first $J k$ jumps have, as an upper bound on their distribution, a fixed constant times the product of their iid irreducible laws. Indeed restart at that occurrence and bound the remaining occurrence mass by $C R^\alpha$. In particular with probability loss $O_{\delta,\tau,J}(\varepsilon\eta^{-\alpha})$, each of the $J$ consecutive $k$-blocks has diameter at most $\eta R$, by the diameter tail and truncation in PC Proposition 2.2.

For the product law of $k$ jumps, let $p_k(w)$ be its endpoint displacement mass. At fixed $\varepsilon>0$,

$$
\sum_w |p_k(w)-p_k(w+\Delta)|\ \longrightarrow\ 0.
\tag{2}
$$

In fact the two one-band irreducibles with horizontal displacements differing by a unit give the horizontal generator in the difference group. In the Fourier proof of PC Proposition 6.2, the modulus of the characteristic function $\phi$ is one only on a finite set of points of the dual torus, and is bounded near each by $\exp(-c\,\mathrm{dist}^\alpha)$. At each such point $e^{i\theta\cdot\Delta}=1$. Fourier inversion with the extra difference multiplier gives the uniform bound

$$
|p_k(w)-p_k(w+\Delta)|\le C|\Delta| k^{-3/\alpha}+C e^{-c k}.
$$

This is $o(R^{-2})$ for $k\asymp_\varepsilon R^\alpha$. Sum on boxes of radius $L R$ and remove the tails by the iid diameter bound, taking $L$ large. This proves (2). For downward bridges apply the corresponding lattice symmetry.

Use the subcoupling of the two $k$-block laws obtained by assigning to $(w,w+\Delta)$ mass $\min(p_k(w),p_k(w+\Delta))$ and drawing block shapes independently conditional on these two displacements. Both marginals are bounded by the ordinary critical product weights. Require both diameters at most $\eta R$. The lost mass in the first marginal under the product law is $O(\varepsilon\eta^{-\alpha})+o_R(1)$. This can be used as a conditional rejection probability for each given first block. By (1) and the occurrence bound after $J k$, the total loss for any selected one of the first $J$ blocks is at most $C_{\delta,\tau,J}(\varepsilon\eta^{-\alpha}+o_R(1))$ in normalized input mass. Sum over the $J$ potential positions in taking this bound. The block need not have been chosen independently of its shape.


## A reversible location rule

There is a deterministic upper bound $M$, depending only on the fixed depth, for the number of trial levels $L,U$ and all lines used in the fixed refinement of the central bridge. Use $J>2M$ in the preceding construction. The first $J$ consecutive $k$-blocks in $Y$ have vertical height intervals with disjoint interiors. At most two of these intervals, including endpoints, can meet each trial line. Choose the **first** block meeting none of them. Replace it by its coupled partner and translate the whole following tail by $\Delta$. The partner has the same height because the translation is horizontal. The insertion and translation are lattice compatible, and all turns near the original recoding records are unchanged up to translation.

Here is why a successful substitution is uniquely decodable on the other side, in the sense needed for the marginal bound. Use the same auxiliary trials. Every trial line has the same list of port crossings, in the same chronological order and at the same levels. In the first split, the choice of branch and of extrema is therefore unchanged. Indeed an extremum on an interval outside the replaced block is unaffected, while an interval used for a maximum or minimum that contains the entire block has both of its bounding levels from that block available as before. No interior point of a strict block is at one of its two bounding heights. The first-hit and chosen extreme points defining these intervals are outside the block. The same argument applies inductively to each split in the fixed refinement, taking the first or last visit as the tie rule. The height range for sampling each trial line is unchanged. The trial probabilities in both computations agree.

The success tests at the one fixed $\delta$ are also unchanged. The selected leaf has the same stopped strings at both ends, because the altered block is inside its residual and has strict end cuts. Every other leaf is unchanged up to translation, and every height and dyadic label used by the tests is the same. In the selected M, the residual before and after the altered block is unchanged up to translation. Renewal cuts there persist since the block stays strictly between its bounding cuts, and the replacing block has exactly $k$ irreducibles. Thus the same consecutive-block intervals and the same first acceptable index are recovered. This reasoning does not require the internal renewal heights within that block to remain unchanged.

On the joint space of inputs and trials apply the block subcoupling, multiplying by the ordinary weights of all unchanged pieces. Only the actual central $k$-block is replaced. Its critical weight is its iid product weight. All original local recoding modifications lie outside that interior block and do not enter the ratio. Given the second path and its trials, the selected index and every unchanged portion of the first path are determined by the rule and the inverse translation. All possible first blocks then have total incoming subcoupled weight at most the ordinary weight of the second block. Thus the second marginal, like the first, is bounded by the ordinary chord-and-trial measure. We can discard pairs failing any desired checks without harming either marginal bound.


## Admissibility and closeness

Fix the compact parameters $\delta,\tau$, hence $\kappa$. With arbitrarily high probability the original chords have a fixed positive scaled separation between any two points whose intervening subarc has vertical range at least $\kappa/2$. Also points with initial and terminal subarcs both of such range stay a fixed positive distance from the domain boundary. These statements follow by compactness, curve tightness and subsequential simplicity with boundary avoidance in `simple-upgrade.md`. For example, on a uniformly convergent subsequence any contrary pair at distance tending to zero has a limiting equal-point pair with a nonconstant intervening arc. The same compactness argument keeps all points on the tail away from a small source patch and all points on the prefix away from a small terminal patch whenever they are separated from the corresponding mark by such range.

Choose $\eta$ small relative to these separations and to the desired curve tolerance. Each altered block lies at vertical depth at least $\kappa R-O(1)$ from either end of the chosen M piece. Inside that piece, strict renewal cuts keep the replacement disjoint from both adjacent strings. If two retained portions on opposite sides of the replacement are considered and at least one lies outside the piece, their intervening original subarc has vertical range at least $\kappa R-O(1)$, so a shift of $o(R)$ cannot produce an intersection. The same separation keeps the new block, of diameter at most $\eta R$, away from all portions outside the piece. It lies inside both approximating domains for large $R$. For the rest, the initial mark's patch is unchanged and the terminal mark's patch translated by $\Delta$. Outside those patches the boundary-avoidance conclusion yields clearance in probability: after excluding small neighborhoods of the two marks, every subsequential limit avoids the remaining compact boundary. The prefix cannot approach the other mark and the suffix cannot approach the initial mark, by the separation property and the macroscopic portion in between. Hence both unchanged parts, the second translated, lie in the appropriate domains. The output is a valid chord.

These pairs have uniform curve distance at most $2\eta+o(1)$, since the paired blocks have the same starting point, both small diameters, and the tails differ by the small translation. For any positive loss and accuracy budgets choose $\delta,\tau$ first, then the geometric separation margins, then $\eta$, then $\varepsilon$, taking $R$ sufficiently large last. This constructs a subcoupling of mass at least $1-o(1)$ times the first total weight, by diagonalization. Interchanging the two domains gives the reverse comparison of the totals. Divide by the larger total, then couple the remaining subprobabilities arbitrarily. This proves the claimed continuity.
