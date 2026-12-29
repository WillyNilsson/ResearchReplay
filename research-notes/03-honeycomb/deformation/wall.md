# Local wall transfer from the strip

Working proof conditional on angular.md, gates.md, width.md and the discrete estimates of tracecheck/direct.md and simple-upgrade.md. Not a proof of a conformal scaling limit.

## Geometry and theorem

Let $D_R$ be a bounded honeycomb approximation of a fixed domain on the inner side of a supporting horizontal wall. We need diameter $O(R)$, two separated marked boundary ports $a,b$ away from that wall at heights $\gtrsim R$, with the fixed pure flat charts and exterior access of direct.md. Along the wall there is a consecutive interval $I_R$ of order $R$ ports with a full flat chart of radius $c_*R$ at each. Use the orientation of the chord so that its contacts along this wall appear from left to right. We assume a disk so this order holds by planarity. Write $Z_R(B)$ for the prescribed chord mass after appending a single exterior row along $I_R$ with all three free sides vacant, B the one-row variable. Let $Z_R=Z_R(0)$.

Put $\lambda=\pi/8,\ C=\cos\lambda,\ c=\cos(3\lambda),\ B_0=(C-c)/(2C)=1-1/\sqrt2$, and

$$
a(B)=\frac{c+CB}{1-B},\qquad V(a)=\cos\!\left(\tfrac43\arccos a\right).
$$

Use the slit-plane branch of angular.md. Given consecutive ports $x,x+1$ on the old wall let $H_R(x,1)$ be the total product weight of a pair of disjoint chords in $D_R$ from those ports to $a,b$ in order. Our claim is

$$
Z_R(B)-Z_R=
 \frac{3\sqrt3}{16\sin(3\lambda)}
 \frac{V(a(B))}{V(C)}\,
 \sum_{x,x+1\in I_R} H_R(x,1) + o(R^{-9/4}),                              \tag{1}
$$

uniformly when $|B|\le B_0,\ |B(1-B)|\le B_0(1-B_0)$. One can retain a bounded factor depending on the leftmost contact port $x$ on both sides. The sum of adjacent masses is $O(R^{-9/4})$. We do not assume any lower bound for these masses in the proof.


## 1. Good levels with an extra power

Recall the gate definition in gates.md. On the iid renewal event $S(1,T)$ there exist fixed $c_1,\epsilon>0$ such that at least $c_1\log_2 T$ distinct dyadic scales have a gate with both horizontal positions within $M s$ of the origin, except for absolute probability $O(T^{-\alpha-\epsilon})$. Indeed in the proof of (7) of gates.md there are that many disjoint available quadruples up to a change of fixed constant. The construction in §4 can choose the central port positions in bounded horizontal windows since the finite templates have bounded geometry after scaling. Conditional on the retained guards, in each available quadruple there is a fixed positive probability of the indicated bounded gate. The replacements are independent in each prescribed disjoint family. The lower tail for the number of successes has exponential decay in the number of available groups by the elementary product exponential-moment bound. Use $S(1,T)\lesssim T^{-\alpha}$ after this conditional estimate. This proves the asserted power saving.

Consequently, fixing a sufficiently small $\theta>0$, the same statement with a smaller $c_1$ holds using only scales $R^\theta\le s\le R^{1-\theta}$ whenever $T\asymp R$. In addition all portions before any common renewal in that scale range stay within horizontal distance $R^{1-\theta/2}$ of the origin except for probability $O(R^{-A})$ for any prescribed fixed $A$. For the latter bound sum the unconditioned occurrence measures of the two individual arms up to height $2R^{1-\theta}$ and use width.md (2) to sufficiently high order.

## 2. Prescribed exterior marks

Write $\mu_D$ for the unnormalized measure of the disjoint pair starting at adjacent ports $x,x+1$ on a flat portion of the wall and ending at the two marks as above. We prove

$$
\mu_D(1)\lesssim R^{-13/4}.                                             \tag{2}
$$

To implement the gate property on these finite pairs we mean common levels crossed exactly once by each **entire** arm, with gap and positions as above. The distinction between an initial bridge's renewal and an entire arm's clean level is addressed below.


Apply the two level trials of tracecheck/direct.md §1 to each arm from its launch to its mark, with the wall normal as vertical. In each list the first piece $A_i$ is already a weak upward bridge of span at least $cR$ with the prescribed initial port. Recode its upper end as usual. The central $B_i$ is a macroscopic weak bridge, its sign depending on the level trials. Each terminal $C_i$ needs the one-end comparison of that note. Combine the two lists into one chain, reversing the first list, and keeping a turn between the two adjacent launch ports. The first-hit portions of the two first pieces are disjoint to a fixed fraction. All relative translations are determined by the two fixed launches, and there are two prescribed displacement equations.

Refine the two central bridges independently by the fixed-depth outer trials. Charge their two full vector equations separately at successful M middles as in direct.md §4, retaining all required first-hit tests near the launch. The two middles belong to different arms and each vector fixes its own middle with the other shapes given. The subdyadic gains (6) and sums (7) of direct.md apply separately. For total failure on either side take more than 160 triples and drop both equations. Apply (4) there at the two unanchored terminal ends and sum their added chains by §3a. The one adjacent-port turn has the same cost as any other macroscopic turn in the resulting alternating chain. Thus the free product scale is $R^\alpha$, and the two atoms cost $R^{-4}$, proving (2). Except for an arbitrarily small error at that scale of mass we may take the two success parameters and all original retreat scales in compact positive ranges as in direct.md. The same applies to the number of pieces in the two extended end chains, by their summable tail.

### No later low returns

The mass for either arm to revisit height at most $R^{1-\theta}$ after reaching height $cR$ is $o(R^{-13/4})$, for any fixed sufficiently small $c>0$. For that arm choose $y$ the last minimum after the first visit to $cR$, and $z$ a preceding maximum. Cut out the first upward bridge to $z$ and its following retreat from $z$ to $y$, of macroscopic spans differing by at most $R^{1-\theta}+O(1)$. On the remaining path from $y$ to its remote mark perform the same two-level decomposition, now relative to $y$. Its initial portion is again a macroscopic weak bridge and the two new large pieces simply precede that list. Use the same endpoint charges as for (2) inside the two reserved central refinements. The two additional spans retain their closeness condition after both atoms have been removed. At their turn use a small fixed fraction $\sqrt\xi$ of the standard probe threshold. If both are Z, BB gains $C\xi^{\alpha/2}$. Otherwise an M residual pays a translated height restriction of width $\xi R$ for large $R$, gaining $C\xi^\alpha$ before a worst GG cost $C\xi^{-\alpha/2}$. All estimates are uniform with the other turns unaltered. Let $\xi\downarrow0$. The extra cuts were deterministic, so no sum over their locations is needed apart from the shapes themselves.


### Keeping a rare event at the two launches

We give details of a polylogarithmic comparison to the iid pair law. Use only the compact ranges in the proof of (2) and the simple reinsertion of the two vector-charged middles there. This keeps first-hit disjointness at a fixed positive fraction at every turn. Let $q_0$ be a sufficiently small fixed multiple of $R$ on those compact ranges. Keep the two initial strings through the first renewals reaching $q_0$, with disjointness to the respective first hits of $q_0$, and an event on these two strings of absolute probability $P$ (including this disjointness) under the two independent iid streams. We claim the relative cost beyond the compact bound in (2) is at most

$$
C(1+\log R)^4 R^\alpha P.                                              \tag{3}
$$

The end comparisons can be performed before estimating this event, since the first pieces and their initial launches are unchanged by extension.

To see (3) fix the two near strings in their natural stopped law. At the opposite end of either first piece choose an ordinary probe to depth $q$ a sufficiently small fixed fraction of the smaller incident scale. If its string and the near string share no jump, the intervening occurrence measure costs at most $C R^\alpha$, giving the ordinary M baseline for this piece. The opposite turn is estimated as usual. The two near probabilities replace the launch turn factor $R^{-\alpha}$.

If the two probes share a jump, it is necessarily a macroscopic giant included in the near string and already paid for there. The far end consists of a prefix of height $f<q$ followed by that giant. For this turn we need only the following cruder estimate, uniform in the fixed giant. If the opposite incident worker probe is G, use the ordinary ordered E test at a sufficiently small fraction of $1+f$, or the empty test at bounded depth. This uses the order of the genuine first-hit crosscuts, and stops before or at the far prefix birth and the worker's good stop. Summing that prefix to its birth costs $C(1+f)^\alpha$ per birth dyad after the E test, while the remaining good-stop worker continuation costs at most one. Thus the turn with this prefix costs $C(1+\log R)$, which pays together the missing $R^\alpha$ piece baseline and $R^{-\alpha}$ turn factor.


If the other worker probe is B with a prefix of height $g<q$, apply the ordinary E test before both births at a sufficiently small fraction of $1+\min(f,g)$. The remaining prefix sums cost $C(1+f)^\alpha(1+g)^\alpha$ per dyad-pair by renewal, so this gives at most $C R^\alpha(1+\log R)^2$ before the worker jump charge $R^{-\alpha}$. Indeed the latter jump is untested from this side, and if it is shared by a Z piece of the worker we keep the usual charge $R^\alpha$ for the Z piece and $R^{-\alpha}$ per B end, allowing the ordinary test assignment on its other end. Thus the product of piece and turn baselines is again paid with the indicated logarithmic loss. These are simultaneous estimates in the same order of integration as in continuum/ordered.md, with the two near strings held fixed. This proves (3).

Apply (3) with $T=q_0$ to the power exceptions of §1. Low renewals up to $2R^{1-\theta}$ in these two strings are canonical for the original first pieces, since recoding is confined to their remote extremes. They remain clean levels on the entire arms except for the low-return event just proved, used with $2R^{1-\theta}$ as threshold. Consequently outside mass $o(R^{-13/4})$, at least $c_1\log_2 R$ of the dyadic scales from $R^\theta$ to $R^{1-\theta}$ carry a gate with both positions controlled by $Ms$, and all prefixes before such gates are horizontally within $R^{1-\theta/2}$ of the origin at $x$. Here and below a fixed decrease of $c_1$ is understood. The conclusions follow first with arbitrary compact-truncation error in (2), and then by sending that error to zero.


## 3. Comparing lower statistics

For the reference measure $\mu_T$ take disjoint pairs of strict bridges from the same adjacent starts in the whole strip to a common terminal height $h$ summed over $[R,2R]$, with terminal ports $u<v$ and extra factor $v-u$ in the measure. A fixed additive shift of this height interval will also be allowed. The adjacent identity gives

$$
\mu_T(1)=\sum_h B_h\asymp R^\alpha.
$$


For this reference measure any window of sufficiently large fixed logarithmic length contained in the preceding mesoscopic scale range has a bounded-position gate except with arbitrarily small relative probability, choosing its length and then the position cutoff. To see the transfer from §6 of gates.md, first remove $v-u>LR$ at arbitrarily small relative cost by the respective identities with $u\le y<v$. At least half the interval then lies at distance at least $LR/4-O(1)$ from $x$, so use the ordinary lateral tail there. For the remaining part bound the weight by $LR$. Count the possible common terminal renewals of the two iid streams in the indicated height interval. The event $S(1,R/2)$ is necessary. Stop at the first common renewal at or above the lower endpoint of the interval. This is a joint renewal stop, obtained for example by alternating the first stop of one stream at or beyond the current level of the other until they coincide or overshoot the interval. The presence and geometry of any earlier common renewal are then determined. The expected number of possible terminal heights at or after this common renewal is at most $C\sqrt R$ by $\sum_{j\le 2R+O(1)}B_j^2$, dropping all later avoidance. Thus for any such earlier event $E$ the reference mass on this truncation is at most

$$
C L R^{3/2}\ \mathbb P[E,\ S(1,R/2)].                                  \tag{4}
$$

The claimed transfer follows from $3/2=2\alpha$ and (8) of gates.md, including the lateral cutoff there. Anomalous prefix widths in the preceding range are also negligible by §1.


Take a bounded lower statistic $F$ of all visits below a fixed depth, with the same rule on both measures. We claim, uniformly in $F$,

$$
\big| \mu_D(F)\mu_T(1)-\mu_D(1)\mu_T(F)\big|
          =o(R^{-13/4+\alpha})\|F\|_\infty.                              \tag{5}
$$

Work under the product of these measures, normalizing by $R^{-13/4+\alpha}$. In the mesoscopic range use consecutive windows of $l$ dyadic scales each, and blocks of $W$ windows each. Choose $W$ sufficiently large depending only on $c_1$ and fixed. By §2 outside negligible mass at least a fixed positive fraction of the windows for sample D have a gate with controlled positions. Consequently at least a fixed positive fraction of blocks have two nonadjacent such windows for D. Indeed each block failing this can contribute at most two occupied windows. Given D select two such windows for each of those blocks, with no regard to sample T. By (4) choosing $l$ sufficiently large and increasing the lateral cutoff, the relative probability under T of missing a gate at either selected window can be made arbitrarily small for each block. By Markov's inequality, with arbitrarily small error in the product measure there are at least $c'\log R$ blocks with two nonadjacent **jointly** occupied windows. Here jointly occupied means that each sample has a gate with the chosen position cutoff in that window. Their exact levels can differ.

In every such block use the first and last jointly occupied windows as lower and upper windows. For each sample use its first qualifying level in that lower window and its last in that upper window. Insist in addition that all prefixes up to the highest selected upper levels remain within horizontal distance $R^{1-\theta/3}$ of $x$. This removes negligible mass by §2 and (4). It places every such prefix strictly in the common flat chart. The requirement concerns only portions below these last selected cuts.


Erase in both samples the two intervening bridges of each selected block, retaining between selected blocks an unordered pair of records as in gates.md §6 with names fixed at the top. Either reconnection across each block is possible. The cuts are clean, so all prefixes at a lower cut stay below the incident level, and the remaining portions after an upper cut stay above theirs. Between the two cut levels one inserts disjoint strict bridges with the given four endpoints, respecting the common horizontal restriction. There is no other condition from the exterior domains even on a record exchanged between samples. The collective selection rule is invariant. In earlier windows than the chosen first one and later windows than the chosen last one, the qualifying statuses are just kept or exchanged together. Within the first and last chosen windows the selected first and last cuts are preserved since their earlier and later histories respectively are intact. The same applies to the clean-level tests there, because all later or earlier replacements are on the correct side of the cuts. The highest selected upper levels and the exterior weights, including the terminal gap, are fixed.

The two-bridge mass at each assignment is bounded above and below by constant multiples of $s^{-5/2}$ with $s$ the block scale, by the ordinary atom and corridor estimates. The constants may depend on the fixed aspects and lateral bound. The lower corridors of bounded scaled width fit in the horizontal restriction since $s\le R^{1-\theta}$. After adjoining independent continuous labels if needed to distinguish identical records, the resulting binary assignments therefore have product weights with probabilities bounded away from 0 and 1. Conditional on the retained data the sign of $F_D-F_T$ changes with the assignment parity. Its conditional mean is bounded by $2\|F\|_\infty$ times an exponentially small factor in the number of selected blocks. First let $R\to\infty$, then the preceding arbitrary errors tend to zero. This proves (5). The same proof applies to any fixed-depth feature read up to this height, including whether the two arms cross a low horizontal cut exactly once and the positions of all low visits.


## 4. General fixed contact patterns

Write $H_R(x,d;\mathcal A)$ for the disjoint pair mass from $x,x+d$ with both arms avoiding a fixed finite set of centers $\mathcal A$ above the wall, measured relative to $x$. Write $H_T(d;\mathcal A)$ for its counterpart in the whole strip summed over $h\in[R,2R]$ with terminal-gap weight as in §3. We obtain

$$
H_R(x,d;\mathcal A)
   = \frac{H_T(d;\mathcal A)}{\sum_h B_h}\,H_R(x,1)
      + o(R^{-13/4}) .                                                    \tag{6}
$$

Here $d$ and $\mathcal A$ in relative coordinates are fixed, and errors are uniform in the indicated domain charts.

Indeed take a fixed even $m\ge 2d$ and extend the domains below the old wall by $m$ rows across a whole neighborhood of the launches, leaving a full flat chart of radius comparable to $R$ on the new wall. In the reference use total heights $h+m$. Apply (5) with the following statistic. Prescribe disjoint two-arm prefixes from adjacent starts at $x,x+1$ on the new wall to $x,x+d$ on the old, ask that each arm cross the old wall exactly once, and impose avoidance of $\mathcal A$. Monotone prefixes exist by the $\pm1/2$ shifts of successive bands. For example keep the left port oscillating left then right, let the right port move right on every odd step and move left on the even ones except for $d-1$ right steps instead. In particular these prefixes have positive fixed weight. The remaining arms are exactly the original disjoint pair with avoidance, since they must stay strictly above the old wall. On either measure the statistic therefore extracts the desired mass times the same prefix weight. This also proves $H_T(d;\mathcal A)\lesssim_d R^\alpha$ and $H_R(x,d;\mathcal A)\lesssim_d R^{-13/4}$.


Use the same pads and (5) also with $d=1$ and empty avoidance. Eliminate the total padded domain mass by this second identity, using $H_T(1;\varnothing)=\sum_h B_h$ and the preceding bounds. This gives (6) without any division by the mass of chords in a prescribed domain.

The same formula applies when $\mathcal A$ is the union of a specified finite list of mutually disjoint arch trajectories in the old domain connecting fixed intermediate ports, summing over the arches with their critical weights. To see it, first truncate them at fixed diameter. For large $R$ this gives the same finite family on both sides. For fixed endpoints the half-plane arch total is finite by the ordinary arch bounds, so their unbounded-diameter tails tend to zero. Use the independent product bound for these tails with the preceding $O_d$ estimates for the pair, then remove the truncation.


## 5. Excursion expansion and calibration

Call the leftmost contact on the old wall $x$ and its rightmost contact $x+d$. A nonempty contribution through the new row is a sequence of positive-length intervals of lengths $l_1,\ldots,l_k$ there, interposed with old-domain arches of strictly positive gaps $j_1,\ldots,j_{k-1}$, with

$$
d=l_1+\cdots+l_k+j_1+\cdots+j_{k-1}.
$$

In fact the occupied row intervals are disjoint by the vacancy rule and pair consecutive visits in the spatial list. In the old domain the two exterior marks must be paired to the visits, with no old arch enclosing either such visit. Any run of old arches to the left of the first such visit, or right of the last, would have even length in visits and form closed components together with the new intervals. Thus the exterior marks connect to the two extreme visits in the prescribed order. Between these, each old arch must also join consecutive visits. Any innermost skip at the first available old pairing would enclose an even block paired entirely inside by the new intervals and the old arches. This proves the asserted order.

As in sa10 §4, the weight of the row intervals is

$$
\prod_{i=1}^k 2c(1-B) B^{l_i}.
$$

The remaining mass is precisely the extension of (6) to the indicated old arches. This expansion is identical in form for the reference sum

$$
\sum_{h=R}^{2R} \big[ m(C^h,a(B))-m(C^h)\big],                         \tag{7}
$$

now with $x=0$ on the row, reference height $h$ measured from the old wall, and the two marks on the opposite wall free with their gap weight. Indeed translate each arch to put its first contact at 0 instead of its first exterior mark. This bijection preserves the exterior gap. Reflection to the opposite side and exchange of rows in sa10 ensure the same expression (7).


Here the formula is first used for sufficiently small $B$, where the expansion is absolutely convergent and the spectral identities hold. On the full indicated region, absolute interval weights are dominated termwise by those at the physical $B_0$. The region is radially star-shaped, since $r|1-r e^{i\theta}|$ is increasing for $0\le r\le B_0$. Its image under $a(B)$ avoids the negative slit. Thus the same formula holds by continuation and dominated convergence, with the finite physical majorant supplied by sa10.

### Tail at fixed contact

We need the sum over $d>L$ negligible relative to $R^{-13/4}$ per $x$ and to $R^\alpha$ in (7), in the limit $R\to\infty$ followed by $L\to\infty$. Use ordinary physical $B_0$ throughout by domination.

Recode the path at the first descent into the new band. It passes through the downward-pointing triangle under $x$, then the upward-pointing triangle over $x+1/2$ of the new wall, and then the downward one under $x+1$. Cut the edge between the first two. Launch the arm leading back toward the left mark at the bottom port $x-1/2$, through its upward triangle and then the original downward one at $x$. Launch the other at $x+1/2$ through its original upward triangle. By the order just proved the added triangle was unused. This recoding gives a disjoint pair, is recoverable and has bounded weight ratio. For a finite row one may dominate by adding a whole ordinary layer in a larger chart containing $I_R$, extending on both sides by a small fixed fraction of $R$. This allows the same recoding at the ends. For (7) one has the shifted heights $h+1$ and unchanged exterior gap. In either case $d>L$ forces a visit within two bands of the new wall at distance at least $L-O(1)$ horizontally from these launches.


This is an all-low-visits feature in (5), so it suffices to show vanishing relative probability under the reference. By (4) after the terminal-gap truncation it suffices to prove a bound $o_L(1)R^{-\alpha}$ in the iid law intersected with $S(1,R/2)$. Indeed after the first common high renewal no such visit can occur. The event that there is no strong gate from dyadic scale 8 through $\sqrt L$ costs $C R^{-\alpha}L^{-\epsilon'/2}$ by (8) of gates.md. Otherwise mark just one gate level $j\in[s,2s]$ at one of these scales, dropping multiplicity control. The required visit must be earlier. The pair prefix must therefore have diameter at least $L-O(1)$ on one arm. The prefix mass summed over that dyadic range of $j$ is at most $C_p s^{\alpha-1/4}(s/L)^p$ by width.md (2) and the other arm's bridge mass. The restart costs at most $C(s/R)^\alpha$ by the gap bound of gates.md. This gives

$$
C_p R^{-\alpha}\sum_{s\le\sqrt L,\ \mathrm{dyadic}}
       s^{2\alpha-1/4}(s/L)^p =o_L(1)R^{-\alpha}
$$

for large $p$. This proves the claimed tail estimate.


### Calibration

For fixed $L$ use (6) on each pattern with $d\le L$, at the ports with $x+L\in I_R$. There are only $O(L)$ exceptional end ports, and their full contributions are $O(R^{-13/4})$ each by the same recoding and (2). Let $L$ grow after $R\to\infty$. The preceding estimates replace the fixed-$x$ coefficient of $H_R(x,1)$ by (7) divided by $\sum_h B_h$, with total error $o(R^{-9/4})$, uniformly in $B$. Finally angular.md gives

$$
\frac{\sum_{h=R}^{2R} [m(C^h,a)-m(C^h)]}{\sum_{h=R}^{2R} B_h}
    \longrightarrow
     \frac{3\sqrt3}{16\sin(3\lambda)}
        \frac{V(a)}{V(C)}
$$

uniformly on the required compact set. This proves (1), including the bounded leftmost port factors by the absolute error estimates. Analyticity on a disk about zero gives the corresponding asymptotic identities for every fixed derivative at zero.
