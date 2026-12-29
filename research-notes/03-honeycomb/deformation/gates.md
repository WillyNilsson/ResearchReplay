# Pair synchronization and renewal mixing

Proof draft. We use width.md as a separate input. This note uses $\alpha=3/4$, the irreducible renewal law of PC and MC, and tracecheck's ordered-turn estimates. The intended result is complete universality of fixed microscopic contact statistics under any nondegenerate pair continuation at a macroscopic distance. It would transfer the angular strip calculation to deformation of a straight wall away from the endpoints. Conformal identification would still need a mechanism taking local normal velocities to arbitrary conformal vector fields.

## Definitions

Two independent infinite upward renewal walks start at ports $0,d$ on a common line. Let $S(d,R)$ denote both the event and probability of disjointness up to their respective first hits of level $R$. This only tests two first-hit crosscuts, and in particular assigns no constraints to later returns. Write $D_h[d,u]$ for the critical weight of a disjoint pair of strict bridges from gap $d$ at level 0 to gap $u$ at level $h$, summing the common horizontal translation of the upper pair. By reversal and translation $D_h[d,u]=D_h[u,d]$. From sa1 §10.1,

$$
\sum_{i\le x<j} D_h[1;i,j]=b_h(x),\qquad \sum_u uD_h[1,u]=B_h .
$$

Here $D_h[1;i,j]$ denotes the same measure with exact upper ports $i,j$, in the compatible shifted lattice. In particular $\sum_{u\asymp h}D_h[1,u]\lesssim h^{-5/4}$. If in addition one of those upper ports is farther than $Mh$ from the origin, the bound improves by $O(M^{-1/4})$ by summing $b_h$ outside radius $Mh/2$. This is useful for retaining absolute lateral locations.

A **gate** in the dyadic window $[s,2s]$ is a common renewal level there with gap in $[s,2s]$. A strong gate means at least $c\sqrt s$ such levels, for a fixed sufficiently small $c$. All levels are counted in lattice units. We can use powers of 2 throughout. The following is the main target.

$$
\mathbb P\big[S(d,T),\ \text{no strong gate at any dyadic }s\text{ in }[d,T/4]\big]
 \ \le C(d/T)^{\alpha+\epsilon}. \tag{NG}
$$

The extra exponent, even if arbitrarily small, is essential. Here and below a fixed bounded change in the endpoint ratios is harmless, since one can require the coarse height bins below to be within the trimmed interval throughout, losing only boundedly many bins. One may start at absolute height $h_0\in[0,2d]$ and take all dyadic windows $[s,2s]$ in absolute levels, using $T$ for the relative first-hit height. This will allow restarts at earlier gates.

## 1. Separated launches on average

First $S(1,T)\lesssim T^{-\alpha}$ is the scale-uniform adjacent ordered-turn estimate from continuum/ordered.md, with independent infinite arms. Its G/B proof applies directly with no remote ends. The sum over unbounded B jumps uses $\sum_{r\ge cT}r^{-\alpha}(1+\log^+(r/T))\lesssim T^{-\alpha}$ over dyadic jump heights $r$, as in continuum/simple.md §1.

We will use

$$
D_h[1,u]\lesssim h^{-9/4}\quad(u\ge1),\qquad D_h[1,u]\gtrsim h^{-9/4}\quad(u\asymp h). \tag{2}
$$

Take $R=s=h$ in the following comparison. For the upper bound apply a fixed many-triple atom trial as in tracecheck/direct.md separately to each arm at its prescribed height. Charge a residual's displacement on one arm and only its height on the other (relative factors $R^{-2},R^{-1}$). These constraints do not involve the two starting probes. The alternating chain's free base mass $R^\alpha$ now gives $R^{-9/4}$. For the lower bound average over intervening $r\in[s/8,s/4]$ and gaps $v\in[c s,C s]$. The total $\sum_{r,v}D_r[1,v]\gtrsim s^{-1/4}$ there follows from the adjacent identity, lateral tails and the averaged unweighted adjacent bound in PC §10.1 (or the same atom proof). The remaining disjoint connectors to gap $u\asymp s$ have weight at least $c s^{-3/2}$ by two fixed-end corridors and a common shift sum. The second moment over two cuts is bounded by $C\sqrt s$ times the first by $\sum_{r\le s}B_r^2\lesssim\sqrt s$. This gives $s^{-9/4}$. For precision on the upper bound use the first-success dyad separately on each arm. The two central height probes retain only necessary stopped-string conditions at their respective terms, so their M middles remain free. After fixing all other data first integrate the left middle with its full vector determined by the right, and then integrate the right middle with its height alone prescribed. The latter uses $D_i^{-\alpha}B_j$ with $j\ge\delta h$, hence costs at most $C h^{-1}\delta^{-2}$ including GG. The sums (7) of direct.md converge separately, and total failure on either side costs $o(h^{-3})$ even after dropping both constraints by choosing more than 128 triples. The first leaves at the launch preserve the required disjointness up to a fixed fraction. In the lower bound one can also bound the small-gap contribution to the adjacent first moment by $C c^2 B_r$ directly from the upper bound. Large gaps $v>C r$ pay the lateral tail since at least half the interval lies outside $[-Cr/4,Cr/4]$.

The averaged estimate is

$$
\sum_{u\in[s,2s]}S(u,T)\lesssim s(s/T)^\alpha .
$$

Indeed $D_h[1,u]\asymp s^{-9/4}$ for $h,u\asymp s$, by (2). Prepend the pair from adjacent starts at an arbitrary height $h\asymp s$. Count marked common renewal levels $h$ with gap $u\asymp s$ and with disjointness to further height $T$. The first moment is $\asymp s^{-5/4}\sum_u S(u,T)$. The second moment is at most $C\sqrt s$ times this first moment, by cutting at the later marked level, using the same upper bound for the earlier prefix mass and the intervening sum $\sum_{r\le Cs}\sum_v D_r[v,u]\le\sum_{r\le Cs}B_r^2\lesssim\sqrt s$. The later mark already entails the earlier survival requirement. Every counted input has $S(1,T)$. Cauchy–Schwarz proves the assertion.

## 2. Simultaneously populated bins

Except for probability $C(d/T)^{\alpha+\epsilon_1}$ in the original product law, on $S(d,T)$ a positive fraction of large logarithmic bins contain a renewal of each arm. The extra exponent in this assertion is important. A single overshoot spanning the whole height range costs only $(d/T)^\alpha$ before imposing disjointness.

Use $J=\log_2(T/d)$, assumed large. Let $K$ be a large fixed integer chosen below. Take successive coarse bins $[a,2^K a)$ with dyadic $a$, starting just above $8d\,2^{\sqrt J}$ and ending below $T/8$. The number $n$ of such bins is $J/K-o(J)$. All these bins refer to heights relative to the pair's start.

By width.md (1) with a small absolute fraction, say $10^{-4}$, outside an event of probability $O(2^{-2J})$ each initial path up to first height $s$ stays within $Ms$ of its own starting abscissa at all but $10^{-4}J$ dyadic scales $s$. Fix this $M$ first. If the left arm satisfies that width condition at $s$, on survival the right arm cannot visit abscissa $<-2Ms$ before reaching $s$. Indeed the first-hit crosscuts preserve order, or one can use a horizontal ray to the left exterior of the left crosscut. Use the reflected condition if the roles are reversed.

Suppose fewer than $\theta n$ coarse bins are simultaneously populated. Assign each of at least $(1-\theta)n$ bins to an arm for which it has no renewal. There are at most $3^n$ assignments. Choose as worker the arm with at most $n/2$ assigned bins, and first expose the other, called the obstacle, with the specified empty bins. An elementary overshoot bound for one renewal stream gives cost $C^m 2^{-\alpha K m}$ for $m$ specified empty bins. In fact for disjoint ordered intervals $[a_j,b_j)$ the cost is at most

$$
C^m\prod_j (a_j/b_j)^\alpha .                                           \tag{5}
$$

Starting anywhere at a renewal below $a$, the probability to overshoot the interval is bounded by $C(a/b)^\alpha$, by a birth sum to $a$ and the jump tail when $b>2a$. For several intervals split each run according to the final interval skipped by the same overshoot. Its cost $C(a_i/b_j)^\alpha$ is no larger than the corresponding product with a single leading constant. Restart if the overshoot lies in a gap. There are at most $2^m$ groupings.

For the worker retain the assigned empty bins. Within every other coarse bin place consecutive inspections over subintervals of the form $[r,s]$, $s=2^k r$, disjoint in their interiors. Here $k$ is a fixed integer chosen after $M$, then $K\gg k$. Permit any one of the $k$ offsets of this finer dyadic grid, the same offset throughout. The number $N$ of inspections lies between $J/(3k)$ and $2J/k$ for large $J$. On the two width events, by averaging offsets, one choice has both required width bounds at all but $N/10$ of the upper endpoints $s$. It suffices to sum over those $k$ possible offsets without recording any exceptional width set.

Call an inspection empty if there is no renewal in $[r,s/4)$. Otherwise take the first renewal there. If its abscissa is at most $(M+1)s$ in absolute value and the obstacle's width at $s$ is satisfactory, the inspection is eligible. Conditional on the history through that renewal there is probability at least $\delta=\delta(M)>0$ to violate the required side condition before reaching $s$. The worker can displace to beyond the forbidden side at a further height between $s/4$ and $s/2$ using a fixed macroscopic corridor. More explicitly sum ordinary bridge weights to a window of heights in that interval and a transverse interval beyond the forbidden coordinate. The PC corridor bound gives expected count of such renewals at least $c_M s^\alpha$, the second moment is at most $C s^{2\alpha}$, and every such prefix stays below $s$. This proves the conditional bound. It is independent of $k$ once $k\ge4$.


For precision, fix a pattern with $m$ assigned empty coarse bins of this worker and $f$ empty fine inspections. Of the $N-f$ remaining attempts, omit the last attempt before each run of prescribed empty intervals. There are at most $m+f$ omissions. At least $0.9N-2f-m$ eligible attempts remain on the width event for the chosen offset. With a fixed obstacle the joint probability of this pattern and continued survival is bounded on this event by

$$
C^{m+f}2^{-\alpha K m-\alpha(k-2)f}
             (1-\delta)^{0.9N-2f-m}.                                    \tag{6}
$$

Here is a stopping argument to justify multiplication. Ordered runs of empty intervals are estimated by (5), starting from a fresh renewal below their first threshold. The preceding omitted occupied attempt provides such a renewal. If a run overshoots a required occupied interval entirely the pattern is impossible. Otherwise restart at the overshoot, which can itself serve as the first renewal of the following occupied interval if it lands there. Within a consecutive sequence of occupied inspections, eligibility is known at the first qualifying renewal, and avoidance to the upper endpoint is decided by the first renewal reaching or exceeding that endpoint. This is no later than the next occupied inspection's first qualifying renewal. Multiplying the survival indicator at eligible steps by $(1-\delta)^{-1}$ gives conditional expected factor at most one. A run ending before a prescribed empty interval omits its last attempt so no conditioning on a future overshoot is needed. Equivalently, induct backward on the runs with the survival indicators and these compensating factors, always discarding impossible occupation patterns. This gives (6) even though the number of eligible attempts is random.

Sum (6) over empty inspection sets. Choose $k$ large so that the exponential cost $(1+C 2^{-\alpha(k-2)}(1-\delta)^{-2})^N$ is more than covered by $(1-\delta)^{0.4N}$. The remaining factors per assigned coarse bin are absolute once $M$ is fixed. Include the obstacle cost, sum assignments, and choose $K$ sufficiently large relative to $k,\delta$. Finally take $\theta>0$ sufficiently small. The factor $2^{-\alpha K(1-\theta)n}$ combined with $(1-\delta)^{N/2}$ now beats $2^{-(\alpha+\epsilon_1)J}$ including all exponential counting costs for some $\epsilon_1>0$. This proves the population assertion.

## 3. Guards for a local replacement

From $\theta n$ populated bins one can select at least $c_\theta n$ disjoint ordered quadruples of populated bins with successive indices separated by at least two, each quadruple spanning at most $L_\theta$ indices. Take every second such bin, group in consecutive fours and discard groups of span above a sufficiently large constant by the total available length. There are finitely many offset patterns including the first index modulo $L_\theta+1$. Thus a fixed family of disjoint quadruple windows has at least $c'_\theta n$ eligible occurrences, for one choice among finitely many families.

In each quadruple use the first and fourth bins as auxiliary windows. In the first take each arm's first renewal at or above its lower endpoint, requiring the stop still in this bin. In the fourth make the analogous choice. The second bin $[a,b)$ provides the two lower cuts, each the first renewal at or above $a$, required to be below $b$. The third bin $[g,h)$ provides the two upper cuts, each the **last** renewal strictly below $h$, required to be at least $g$. Here $g\ge 2^K b$, and all ratios within a quadruple are confined to fixed compact ranges. The lower guards run from the auxiliary first stops through the lower cuts. The upper guards run from the upper cuts through the auxiliary fourth stops. All may be read in reverse as needed.


By (1) of width.md a second time, with an arbitrarily small fixed fraction after $K,\theta$ are fixed, all but an arbitrarily small fraction of the chosen quadruples have the two first auxiliary stops within $M'a$ of the origin horizontally except for probability $O(2^{-2J})$. Here $M'$ can be arbitrarily large, independent of $J$. We now require good guard geometry. By this we mean that in the region between the two lower and two upper cuts there are disjoint simple routes connecting the corresponding endpoints, one for each arm. Each route is confined strictly between its own lower and upper levels, is normal near the cuts, and has room for prescribed-end corridor constructions. In the lower and upper staggered overlaps it must avoid the retained part of the other guard. In a central interval $[s,2s]$ of absolute dyadic heights with $s$ a fixed multiple of $b$, e.g. $s=8b$, there must be room for two separated nearly vertical routes at horizontal separation $3s/2$, with open windows about them. Use $K$ large enough for these choices. Uniformity here means that after scaling by $a$ a finite set of compact corridor templates with the same positive clearance and local endpoint rules suffices, allowing small changes of all positions.

We claim that conditional on the histories through the first auxiliary stops in the stated horizontal range, the following has arbitrarily small probability by choosing sufficiently many such templates with sufficiently small positive clearances. The event is that all required stops are present, that the two staggered overlaps are feasible in the original order, but that no good template applies. Feasibility at the lower end means that the lower of the two tips can exit above the higher level on the correct side of the higher tip, staying strictly above its own tip level and avoiding the opposing guard until this exit. This is necessary under $S(d,T)$ by first-hit crosscut order and the renewal at that tip. At the upper end impose the reflected requirement, by reversing the two disjoint first-hit crosscuts from $T$. It is enough to use the portions of the guards within those overlaps. Thus these tests and the template condition can be evaluated from the retained data, before inspecting any disjoint bridge replacements.

### Compactness and geometry for the claim

Use spatial units $a$ and condition on the auxiliary first stops. The two streams are independent from there. Up to their first renewals in the last auxiliary bin, retaining only the event of those stops lying inside that bin, they have tight laws as curves. Every subsequential limit of either is supported on simple arcs of area zero. Indeed append a free ordinary bridge of height in $[a,2a]$ to each such stopped string. Its mass is $\gtrsim a^\alpha$ and the original stop is recovered uniquely. The ordinary bridge estimates of width.md, or the PC diameter tail, reduce to a bounded box. Each prescribed height and terminal of this free-height bridge of bounded diameter is covered by tracecheck/direct.md and simple-upgrade.md in a larger rectangle, away from the sides. The conclusions are uniform on compact configurations by the sequential formulation. A portion of any limiting simple arc retains the same properties. The auxiliary lower and upper marks may be included in this convergence by extracting the corresponding cutting times. All ranges here can be made compact with arbitrarily small loss.

Each selected lower or upper tip, when present, has a distribution whose subsequential limits are absolutely continuous in the plane. For a lower tip discard a last jump born within $\xi a$ of the auxiliary start, at cost $O(\xi^\alpha)$ by its macroscopic jump tail. Discard also a terminal jump of height below $\xi a$. Indeed for that jump height $j$ the possible birth heights occupy a window of width $j$ about the threshold, so their mass is $O(j a^{\alpha-1})$, giving total cost $O(\xi^{1-\alpha})$. In the remaining part, the exact port bound on the prefix is $O_\xi(a^{-5/4})$, and the jump measure has total mass $O_\xi(a^{-\alpha})$. Their convolution has atom at most $C_\xi a^{-2}$. For an upper tip at height $y\in[g,h)$ its mass at a fixed port is the ordinary bridge atom times $\nu(J\ge h-y)$. The total for $h-y\le \xi a$ is $O(\xi^{1-\alpha})$, the remaining atom is again $O_\xi(a^{-2})$. This proves the asserted absolute continuity, allowing subprobabilities and dropping any extra conditions for each bound.


At the higher lower tip, its preceding lower guard has no other point at that tip's height in the limit. To check this one-arm assertion discard final jumps of height below $\xi a$ as above. The only possible return within $o(a)$ of the terminal level from a fixed macroscopic depth, read backward, would occur within the same final giant jump, taking the depth below $\xi a/2$ if necessary. Its dyad is comparable to $a$ for the fixed $\xi$ and fixed bins. The return estimate $K_N$ of continuum/ordered.md bounds this event by $o(a^{-\alpha})$ in the jump measure, cancelling the $O(a^\alpha)$ birth sum with a little-oh to spare. An interval constant in height is excluded by the no-flat result for ordinary bridges. For the upper guard read in reverse, the corresponding jump is the first after the upper tip, of height at least $h-y$. Remove $h-y\le \xi a$ first. Its maximum allowed height is bounded by the terminal auxiliary bin. The same argument applies from the near side of that jump. Let $\xi\downarrow0$.

In the independent product limit the tips at the two lower levels have unequal heights. The lower of these tips $p$ lies away from the opposing compact null-area guard $K$, and its height $l$ is not any local maximum or minimum value of that arc. The latter values belong to a countable set, by taking rational subintervals. The independence asserted here is before imposing feasibility or any disjointness. Restricting to such events cannot increase the null probabilities. The upper end enjoys the same properties in reverse.

Here are the planar details for these limiting data. Write $u>l$ for the other lower tip level, with tip $q$ and guard $K$ from a level below $l$. Assume $p$ is on the left arm. We need an upward route from $p$ in the slab $[l,u]$ to the top strictly left of $q$, avoiding $K$. Work in a large rectangle containing these data with plenty of horizontal room. A component of $K$ in the closed slab is the image of an interval, by simplicity. Except for isolated points on the lower line it is either an excursion from that line back to it or the final crosscut from there to $q$. In fact no intermediate point of any such interval can touch the bottom, by exclusion of local minimum values, and $q$ is the unique top point. No bottom-to-bottom excursion can straddle $p$, and the final crosscut must start strictly to its right. Otherwise the same obstruction to the required access persists in the approximants. At each lower endpoint of the obstructing subarc there are points just below the lower line arbitrarily close in the appropriate outward time direction, by absence of a local extremum there. Cut the approximating subarc between these points and its compact interior, at neighboring lower-line hits. In the case of the final crosscut retain its actual top endpoint. This gives the same separating crosscut between the approximating levels, contradicting feasibility.


Consequently a route exists from $p$ to a top point strictly left of $q$, with open clearance from $K$. For completeness the elementary rectangle alternative used here is that if a compact set blocks all arcs between two small boundary intervals, some connected subset of that compact set joins the two complementary boundary sides. Map the quadrilateral to a rectangle with the small intervals on opposite sides, approximate the obstacle by the closed squares meeting it in a sequence of finer meshes, and use the square-grid crossing alternative (follow the outer edge of the squares reachable from the first side). A subsequential Hausdorff limit of the resulting crossing chains is connected, stays in the compact set and touches the other two sides. In the present case take the intervals sufficiently small about $p$ and a top point left of $q$. A joining component would be one of the ruled-out obstructions. The intervals can be joined to their central points in the free boundary neighborhoods.

Perturb the route to a simple polygonal one with normal endpoint stretches. At height $u$ the second route can start vertically from $q$, and the ordered pair can go to the desired central windows by disjoint routes. The upper pair of guards is handled in reverse. All nonincident portions now have fixed positive clearance. The same compact templates with small perturbations work at nearby data. If the asserted uniform probability conclusion failed, take subsequences of the normalized starting positions and joint independent stopped curves and marks as above. In a convergence coupling, any feasible approximants tending to the good limiting data have such corridors eventually, with uniformly positive clearances. Taking an increasing union over finite sets of rational templates and decreasing positive clearance bounds then proves the assertion. This argument only needs feasibility to pass obstructions to approximants.

For each fixed disjoint family of quadruple windows, the probability of bad feasible geometry in at least $c''_\theta n$ of them with the indicated bounded first stops can thus be made $O(2^{-2J})$. Indeed for any prescribed subset of the offending windows multiply the small conditional probabilities by restarting at the first auxiliary stops. The tests in the preceding window are already determined by its last auxiliary stops, before the next first ones. Summing over subsets costs at most $2^n$. The choice of small conditional probability is made *after* $K,\theta$ and all window patterns have been fixed.

We call a quadruple available if its required stops occur and it admits a retained template, including the first horizontal bound. In particular availability uses only the auxiliary guard records and the specified cut positions. Combining the estimates so far yields

$$
\mathbb P[S(d,T),\ \text{no family with at least }c_1 J
          \text{ available quadruples}]\le C(d/T)^{\alpha+\epsilon_1}.       \tag{7}
$$

The same conclusion holds if all candidate quadruples of the allowed finite patterns are considered together. For clarity in later applications, include **all** valid quadruples on the fixed dyadic grid with the stated pattern bounds and with the auxiliary levels between $8d$ and $T/8$. The deletion of the lowest logs was used only to derive (7). Thus the absence of such quadruples on a height interval is inherited by a shorter initial interval.

## 4. Inserting a synchronized cut

At an available quadruple fix everything outside the portions between the two selected cuts of each arm. The first lower cut and last upper cut are recovered from the retained data for any pair of replacement bridges strictly between the respective cuts. Earlier renewals and later renewals persist and no new earlier or later marks become possible. In this disintegration the weights of the two removed bridges are exactly their critical weights, since cutting at renewals gives the occurrence measure. The total possible mass of those bridges is at most $C s^{-5/2}$ by the prescribed displacement bound, $s=8b$ as above. This is purely an upper bound and needs no avoidance between them.


The available mass preserving all required avoidance and creating a strong gate is at least $c s^{-5/2}$. In the central section mark a common level in a subinterval of order $s$ about $3s/2$, and at that level two ports in the open corridor windows of spacing and width comparable to $s$. Their separation lies in $[s,2s]$. At each choice the four prescribed half-connectors have mass at least $c s^{-5}$ by the PC corridor proof in continuum/trace.md. They join across the common level as strict bridges. The first marked moment is thus at least $c s^{-2}$. For two marks, the four outer halves cost at most $C s^{-5}$ with their endpoint positions fixed. Sum the first two positions and first level at cost $O(s^3)$, then the second two through the intervening independent bridges, costing at most $\sum_{j\le s} B_j^2\lesssim\sqrt s$. Hence the second moment costs $C s^{-3/2}$. Removing outputs with fewer than $c_0\sqrt s$ marks costs at most $C c_0 s^{-2}$ in the first moment by the total mass upper bound. Choose $c_0$ small and use Cauchy–Schwarz. This proves the claimed lower bound. No part of the unmodified path outside the staggered overlaps can interfere, since all its heights on the respective sides are outside the relevant cut levels.

## 5. Closing the estimates without a circular constant

First prove the sharp bound on $S(d,T)$ using (7), not (NG). Set

$$
K_N=\sup_{1\le d\le T\le N}(T/d)^\alpha S(d,T).
$$

If there are no available quadruples pay (7). Otherwise classify by the first available quadruple, in increasing order of its central scale $s$, breaking ties by any rule. At each scale there are only a fixed number of candidate patterns. For this estimate use only the relative grid with launch at level zero. By §4 we can upper-bound the mass for this choice by a constant times the mass with a strong gate at $s$, dropping exact firstness but retaining absence of any available quadruple in the initial height range up to $s/C_*$. Take $C_*$ a sufficiently large fixed constant that the retained records end strictly below the chosen lower cuts. Those earlier records are unchanged by every replacement. To avoid any issue with events outside this range, only enforce survival to level $s/C_*$ in the retained prefix event. The resulting pair with strong gate still survives to $T$.

For $s\le Ld$ insert a gate mark at cost $C/\sqrt s$. Its prefix to height $j\in[s,2s]$ at prescribed gap $u\in[s,2s]$ costs at most $C s^{-3/2}$ by the free bridge atom and total mass. The averaged estimate of §1 on the further survival to relative height at least $T/2$ now bounds this part at fixed $s$ by $C(s/T)^\alpha$.


For $s>Ld$ with $L$ large retain the earlier no-available requirement. With survival there its unconditional probability is at most $C(d/s)^{\alpha+\epsilon_1}$ by (7). The number of common levels through height $2s$ has $p$-th moment $O_p(s^{p/2})$ by ordering them, using independent renewal and $\sum_{r\le 2s}B_r^2\lesssim\sqrt s$. Thus the weighted marked prefix sum, after $C/\sqrt s$, is at most $C(d/s)^{\alpha+\epsilon_1/2}$ by Hölder for large $p$. Restart at its marked gate and bound the further required survival by $C K_N(s/T)^\alpha$. Summing over $s$ yields

$$
K_N\le C_L+C K_N L^{-\epsilon_1/2}.
$$

Choose $L$ large. This proves $S(d,T)\lesssim(d/T)^\alpha$.

Now fix any family of disjoint quadruple windows. At each available window excise the middle pair as in §4. In doing so all other windows' availability and the selected guard data in this window remain unchanged. All replacement pieces are confined to the indicated disjoint vertical bands. On the survival event, having fixed the retained portions, the possible replacements therefore have product weights with the separate avoidance restrictions at each pair of guards. In particular at every available quadruple the conditional probability of producing a strong gate is bounded below by the same positive constant. The same conclusion follows by sequential disintegration, retaining already created gates at the other windows. Consequently the mass with at least $c_1 J$ available and no strong gate is bounded by

$$
C(1-c_2)^{c_1J}\,S(d,T).
$$

Together with (7), the finite number of window families and the just-proved bound on $S(d,T)$, this proves (NG), including its shifted version.

## 6. Mixing on intermediate scales

We claim that the absolute probability of $S(1,T)$ with no strong gate at any $s\in[r,t]\subset[1,T/4]$ is at most

$$
C T^{-\alpha}(r/t)^{\epsilon'} .                                        \tag{8}
$$

Take the last strong-gate scale $\ell<r$ and first $v>t$, up to $T/4$. If the left gate is absent substitute the initial launch, with formal scale 1. If the right is absent run the middle estimate to the terminal height, with formal scale $T$. At each present gate insert a common mark at cost $C/\sqrt s$. The mass through a left mark is bounded by $C\ell^{-\alpha}$ after this normalization, by the adjacent identity at the start of this note. Between marks retain the absence of all strong gates at absolute scales between $4\ell$ and $v/16$, along with survival to further height $v/4$. Apply shifted (NG) starting at the left mark, whose launch height is at most $2\ell$ and whose gap is at least $\ell$. That estimate on its central scales costs $C(\ell/v)^{\alpha+\epsilon}$. When the right mark is present, Hölder for its normalized count loses at most $\epsilon/2$ of this exponent, exactly as above. The future after it costs $C(v/T)^\alpha$ by the separated launch bound. Bounded ratios cost a fixed constant. Geometric summation over $\ell,v$ proves (8).


In fact $S(1,T)\gtrsim T^{-\alpha}$ by (2) and the same two-cut second moment as in §1, counting disjoint common cuts at height and gap comparable to $T$ before requiring any further continuation. Thus (8) gives a relative probability bound. For a fixed scale $s$, on survival the chance of a strong gate but no corresponding mark with both horizontal positions within $Ms$ of the origin is at most $C M^{-1/4}$, conditionally on survival. Insert the normalized strong-gate count, now with at least one such remote endpoint, and use the lateral version of the adjacent identity followed by the separated launch bound. Hence in a window of fixed aspect we can restrict to gates with both positions controlled, with arbitrarily small probability loss by increasing $M$.

Consider two independent samples conditioned on $S(1,T)$. Divide the intermediate logarithmic scales into long disjoint bands. Each band has a lower and an upper subwindow of fixed large aspect and the upper subwindow starts at least twice as high as the lower ends. The preceding estimates imply that, except for arbitrarily small probability in each band, there is at least one ordinary gate with the indicated bounded horizontal positions in each subwindow on each sample. By Markov's inequality, with arbitrarily high probability at least half the bands satisfy this simultaneously. For every such band choose the first such level of the lower subwindow and the last of the upper, separately on each sample. No multiplicity factor is needed.

Excise the two disjoint bridge segments between these marks on each sample. Pairing either lower port pair to either upper pair has total weight comparable to $s^{-5/2}$, by two prescribed-end corridor estimates for the lower bound and the free atom for the upper. Here $s$ is the scale of the band. Constants can depend on the fixed aspects and lateral cutoff. Bands are disjoint. Given the remaining unordered pairs of records between the bands, anchored by the two assigned names at the top, both choices of how to reconnect across each band are possible. Prefixes and suffixes meet only at their common horizontal cuts. The selected first and last marks remain selected after changing a connector. Every other band's collective success status is invariant under exchanging the sample labels below an entire band. The conditional reconnecting choices thus factor, and the probabilities of either assignment are bounded below independently of the number of bands. The parity of the assignments tends to fair. If some retained pieces coincide exactly, one may attach independent continuous labels to the pieces in each intervening region, count with those labels retained, and then forget them. The identical label densities leave the same conditional weights.


Consequently if $A$ is any bounded statistic of the two initial paths through first height $r_0$, and $B$ any bounded statistic of the continuations after first height $t_0$, with $1\le r_0<t_0\le T/4$ and $t_0/r_0\to\infty$, then

$$
\left|\mathbb E[AB\mid S(1,T)]-\mathbb E[A\mid S(1,T)]\mathbb E[B\mid S(1,T)]\right|
   =o(1)\,\|A\|_\infty\|B\|_\infty.                                       \tag{9}
$$

Indeed use the expectation of $(A_1-A_2)(B_1-B_2)/2$ in the two samples. Place all bands strictly between $r_0$ and $t_0$. The upper statistic does not change, whereas the sign of the lower difference is precisely the parity sign. With at least half the bands available the conditional parity bias is exponentially small in their number. Take this number to infinity for each fixed choice of aspects and lateral cutoff, then let the small exceptional probability tend to zero. The same proof allows initial statistics of all portions below $r_0$, since after a selected gate there can be no further visits that low. Likewise the continuation statistic can include all portions above $t_0$. A bounded observable involving external randomness independent of the initial streams is allowed by integration.

This statement compares all controlled continuation weights to the same possibly varying local law. It does not by itself assert that this local law has a limit or that the scaling limit is conformally invariant.
