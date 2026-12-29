# Three renewal streams from neighboring launches

Working proof. All analytic and compactness inputs of deformation/gates.md, deformation/width.md, direct.md and simple-upgrade.md are assumed. The only new strip input is

$$
\sum_{x<y<z} T_h[0,1,2;x,y,z]\ \lesssim h^{-3},                        \tag{T}
$$

by three-id.md or the integrated proof and Proposition 8.1 of sa7. Write $\alpha=3/4$. The target here is

$$
\Pr(S_3(T)) \le C T^{-2\alpha-\epsilon},\qquad \epsilon>0,               \tag{1}
$$

where three independent iid upward renewal streams start at adjacent ports $0,1,2$, and $S_3(T)$ is disjointness up to the **first hits**, not overshoots, of height $T$. The exponent is weaker than that suggested by (T) but contains a strict improvement over the second-derivative threshold. This note also gives the corresponding estimate for remote finite chords separately below.

The key is to pay quantitatively for absent renewals in a long logarithmic bin. If one giant covers the bin, a pair of surviving workers pays an additional power beyond ordinary pair survival, by being forced to avoid that giant. This does not require independence of avoidance events under any conditional giant law. All missing jumps have already been exposed when a bin begins.

## 1. Conventions, widths and fresh starts

At scale $D\ge1$ permit two or three fresh streams to start at (possibly different) absolute heights in $[0,D]$ with $|x_i|\le D$. Each may have a specified disjoint past below its own start level from the common line 0. Require disjointness of the entire paths through their respective first hits of absolute height $T>D$. Thus the order of the crosscuts is known, and all their intermediate common renewal cuts inherit this order. A history ending at a renewal is of precisely this kind. Uniform estimates do not require any bounds on lateral positions of these **deterministic pasts**. If considering just one worker we may omit its past.

Put $J=\log_2(T/D)$. Use complete dyadic intervals in the absolute height coordinate and ignore $O(1)$ extreme intervals. By (1) of width.md, for any fixed $A,\eta>0$ there is a fixed $M$ so that, except with probability $C_{A,\eta}2^{-AJ}$, each fresh stream up to its first hit of height $s$ has $|x|\le Ms$ at all its points from its start onward at all but $\eta J$ dyadic values $s\in[2D,T]$. Indeed use the estimate on relative heights through height $s$ itself and add the initial horizontal position. We can repeat this assertion with different $A,\eta,M$ in the same argument. A good width for an external obstacle means the same bound on the portion above its prescribed initial level up to the first hit of $s$. In applications the obstacle crosses an entire bin $[a,b)$ in one jump, so only its portion from first hit of $a$ to first hit of $s$ matters. The force-to-collide arguments below use only subarcs in an intermediate height slab $[s/3,3s/4]$ reaching both sides of that slab.

We use the following two estimates for deterministic obstacles.


**One worker.** There is an absolute $\eta_1>0$ such that for every fixed $M$, if the obstacle has width at most $Ms$ at all but $\eta_1 J$ dyadic $s$ in the range, then

$$
\Pr(\text{worker avoids obstacle through first }T)\le C_M (D/T)^{\epsilon_1(M)}
                    \quad(\epsilon_1(M)>0).                             \tag{2}
$$

Use the preceding width estimate for the fresh worker with $\eta_1=10^{-3}$ and $A=3$. Take inspections $[r,s]$, $s=2^k r,\ k\ge4$, consecutive with disjoint interiors. By averaging over the $k$ offsets of this finer dyadic grid, one offset has both satisfactory width bounds at all but $N/10$ of its $N=J/k+O(1)$ upper levels. It suffices to sum over offsets. An inspection is empty if the worker has no renewal in $[r,s/4)$. A specified collection of $m$ empty inspections has probability at most $C^m2^{-\alpha(k-2)m}$ by (5) of gates.md, valid also from a fresh start below the first interval. Choose $k$ a sufficiently large absolute integer. Having $N/3$ or more empty then costs $O(2^{-cJ})$ by a union bound.

Otherwise in at least $N/2$ inspections there is a first renewal at or above $r$, below $s/4$, whose horizontal position is bounded by the worker's width constant times $s$, and the obstacle's width at $s$ is satisfactory. These three conditions for an eligible attempt are known **at that renewal**. Given its history there is a probability $\delta>0$, depending only on the two width constants, of hitting the obstacle before first height $s$. Indeed impose a bridge corridor extending to the left of $-2(M+1)s$ below height $s/3$, then crossing to the right of $2(M+1)s$ strictly within $[s/3,3s/4]$, and continuing to an open terminal window between $4s/5$ and $9s/10$. It must meet any indicated obstacle subarc. The ordinary corridor bound in continuum/trace.md is $\gtrsim_M s^{-5/4}$ for each of order $s^2$ terminal renewal choices. The second moment of their count is $O(s^{2\alpha})$ by ordering renewal marks and dropping constraints. Cauchy–Schwarz gives the stated probability. We may of course omit a fixed initial number of small heights.

Each such trial is decided by the first renewal at or above $s$, no later than the next attempt's renewal. The product of noncollision indicators compensated by $(1-\delta)^{-1}$ at each eligible step has expectation at most one by successive conditioning. Thus the probability of avoiding all attempts with at least $N/2$ eligible is at most $(1-\delta)^{N/2}$. This proves (2). In an empty inspection no lookahead beyond the next first renewal is required.


**Two workers.** There is an absolute $\eta_2>0$ such that, for every fixed $M$, with at most $\eta_2 J$ dyadic exceptions to the obstacle width $Ms$,

$$
\Pr(\text{two workers survive and avoid the obstacle through first }T)
       \le C_M (D/T)^{\alpha+\epsilon_2(M)}
                           \quad (\epsilon_2(M)>0).                       \tag{3}
$$

Here and below “survive” for several workers includes the specified pasts. We first explain the use for staggered starts of the pair estimate in deformation/gates.md. In particular with no obstacle we have the upper bound $C(D/T)^\alpha$.

Apply §§2–4 of gates.md with the absolute dyadic grid and initial scale $D$. The population proof in §2 works without change of exponents. The missing intervals start above $8D$, so the jump bound (5) there still holds from either start. Widths are as above. If the order-side forcing argument there is used, it suffices instead to force collision by a horizontal crossing corridor as in (2), keeping the same conditional success probability convention. This version does not require the deterministic pasts to have bounded width. The order comparisons for the guards are valid as stated since the two full first-hit crosscuts are disjoint. The compactness and conditional probabilities of good guard geometry depend only on two fresh streams at the first auxiliary stops, with all earlier paths below the relevant slabs. Consequently (7) of gates.md holds from the staggered starts: except with probability $C(D/T)^{\alpha+\epsilon_0}$, on survival there is one among finitely many disjoint families with at least $c_0 J$ available windows. The positive constants here, the family patterns and template bounds are independent of any external obstacle. Use the same convention of including all translated patterns on the dyadic grid.

For the bare survival bound classify by the first available window (increasing central scale $r$). Insert a strong pair gate there as in §4 of gates.md, retaining no earlier availability up to $r/C_*$ for a sufficiently large fixed $C_*$. The normalized count at the gate is $C r^{-1/2}$ times a sum over common renewals in $[r,2r]$ of gap $[r,2r]$. The total common renewal count up to $2r$ still has $p$-th moment $O_p(r^{p/2})$: for the first mark use Cauchy–Schwarz on the two shifted renewal masses, each with square sum $O(\sqrt r)$, then the identical bound for successive differences. For $r>C_*D$, apply the no-availability probability estimate to the earlier range, retaining survival there, and use Hölder with sufficiently large fixed $p$. This costs $C(D/r)^{\alpha+\epsilon_0/2}$ after normalizing the count. At smaller $r$ use the ordinary moment. After a gate mark, the common-start pair estimate proved in gates.md §5 gives $C(r/T)^\alpha$ for the remaining survival. The retained earlier tests are measurable by that mark, as the required first auxiliary stops all have to lie below it. Summing over dyadic $r$ proves the bare staggered bound.

To obtain (3) take the available windows for the **bare pair**, ignoring the obstacle in defining them. Each uses a central scale $r=8b$ in the notation of gates.md, with central height room up to well beyond $4r$. Set $s=4r$. In the disjoint family with at least $c_0 J$ available windows, at least $c_0 J/2$ have a satisfactory obstacle at this height by taking $\eta_2<c_0/4$. At each such window reroute the two connecting corridors through the central slab so that one crosses horizontally as in (2), and the other stays completely to its right or left in that slab according to the order. The outer one can have ample room since the bounds on the retained guards are fixed, independent of $J,D,T$. Enlarge the fixed template box as needed. The two replacement masses are together at least $c_M r^{-5/2}$ by the prescribed-end corridor bound and independent disjoint tubes; the total conditional unnormalized mass of any two replacements is at most $C r^{-5/2}$ by the ordinary bridge atoms. All replacements preserve the bare pair restrictions. Conditioning on the remaining pieces of the bare surviving pair simultaneously at the available windows of a given disjoint family gives independent choices between the cuts, as in gates.md §§4–5. Availability within this family and the histories determining it are unchanged. Requiring obstacle avoidance thus costs a factor at most $(1-\delta_M)^{c_0J/2}$ on top of the bare bound. Add the no-availability error and sum over families. This proves (3).


## 2. Bins without three renewals

For the three fresh streams with specified pasts as above, put $J=\log_2(T/D)$. Choose consecutive logarithmic bins $[a,b)$ with $b=2^K a$, starting with dyadic $a$ between $8D$ and $16D$ and ending just below $T/8$. There are $n=J/K-O(1)$. A fully populated bin contains at least one renewal of each stream, at possibly different heights. We claim that for sufficiently large fixed $K$, some $\theta,\epsilon_3>0$ give

$$
\Pr(\text{three survive},\ \text{fewer than }\theta n
             \text{ fully populated bins})\le C (D/T)^{2\alpha+\epsilon_3}.       \tag{4}
$$


### 2.1 Recording the jump costs

For each stream record the bins where it has a renewal. In each such bin record the lower dyadic endpoints $A,C$ of the dyads containing its first and last renewal there. Write

$$
I=[\log_2(A/a)/K,\ \log_2(C/a)/K],\qquad \ell=|I|.
$$

For an unoccupied bin put $I=\varnothing,\ \ell=0$. In chronological order expose each stream through its first renewal at or above $a$ as the bin starts. Thus a stream with no renewal in the bin is an **already known obstacle**. For a stream with a renewal in it, its position and actual height at its first renewal there are also known. On advancing the bin, expose these active streams to their respective first renewals at or above $b$. The unexposed tails at each step are independent fresh streams.

These records have a bound with one factor of

$$
2^{-\alpha K(1-\ell)}                                      \tag{5}
$$

per stream per bin and an overall factor $C_1^{n+1}$. Moreover, given the histories at the start of a bin, one may multiply this bound by a uniform upper bound for **any tests on the active workers up to first hits of their indicated $C$**, using the known obstacles and histories. When the stream already starts at or above $C$, only its known history is used in such tests. Predetermined failures can simply be discarded. The costs of the tests can differ according to the records, and are required uniformly for all entering histories allowed by the restrictions retained at this bin.

Indeed, the first landing into the initial occupied bin at $A_1$ or later costs $O((a_0/A_1)^\alpha)$ where $a_0$ starts the entire list, by summing $O(a_0^\alpha)$ prior marks and the jump tail when $A_1\ge2a_0$. Use cost 1 at bounded ratio. If the stream is absent throughout, substitute the end $b_*$ of the whole list for $A_1$. After an occupied bin, let $A'$ denote the indicated first landing dyad at the next occupied bin, or $b_*$ if there is none. The probability factor is $O((C/A')^\alpha)$. To see this, stop at the first renewal at or above $C$ (using the entering renewal if already there). At this stop all the tests just stated are decided. If $A'\ge4C$, one of the renewals in $[C,2C)$ must be followed by a jump of height at least $A'/2$. The expected number of candidate marks conditional on the stop is at most $C_2 C^\alpha$, including the stop itself; at each the jump tail is at most $C_2 (A')^{-\alpha}$. At lesser ratio use 1. This argument applies separately to the independent tails of all the active workers after their respective stops. The tests may involve those workers jointly up to the stops. The initial and successive factors telescope into (5) for each worker, since the total log length not covered by its active intervals is the sum of the gaps between them. The estimates multiply formally by backward induction over bins, even when a jump exposed now crosses many future bins. There is no conditioning of an unexposed jump on a future overshoot.


### 2.2 A strict gain in each typical bin missing a worker

Call a bin typical if each of three global width assertions below holds on it for all three streams. Each asserts at most $\delta K$ exceptional dyadic heights in the bin for its own fixed $M,\delta$. We choose these constants independently of $K,n$. For any prescribed small fraction $\eta_*>0$ of atypical bins the width estimate permits making the probability of more than that fraction $O(2^{-3J})$. The order of choosing the width constants matters; a separate decoupling of $\eta_*$ from the gains is given below.

In a typical bin without all three workers, choose one of the absent streams as obstacle. Its shape through the bin is known. Write $\ell_1,\ell_2$ for the other active lengths, allowing zeros, $m=\max\ell_i$, and $v=|I_1\cap I_2|$. The power in (5), in units $2^{-K}$, is $3\alpha-\alpha(\ell_1+\ell_2)$. We will improve it to at least $2\alpha+\tau$ for some uniform $\tau>0$.

* Fix the first width tolerance $\delta_1<\eta_1/32$ and its width constant $M_1$. These widths are used only on the obstacle in (2). Let $e_1=\epsilon_1(M_1)>0$ and choose $v_0<\min(1/8,e_1/(32\alpha))$.
* Fix $\delta_2<\eta_2 v_0/8$ and its $M_2$ for the obstacle in (3). Write $e_2=\epsilon_2(M_2)>0$.
* Use a third width bound for horizontal launch positions, with $\delta_3>0$ so small that $2\delta_3<\min(1/16,v_0/4)$ and $2(\alpha+e_2)\delta_3<e_2v_0/2$. Choose its $M_3$ afterwards.

For a worker with $m\ge 1/4$, (2) applies with upper height $C$, lower scale $D'=C_3 2^{\delta_3 K} A$ where $C_3$ is fixed sufficiently large in terms of $M_3$. In fact within $\delta_3 K+O(1)$ dyadic levels above the actual starting renewal there is a good third width bound, since this worker's active interval is long. That width bounds the **known** starting position by $D'$, as the renewal is before the first hit of the higher level. We may simply test this known starting position and discard all other information about the worker's future widths. The logarithmic length available in (2) is at least $K(m-2\delta_3)$ for sufficiently large $K$, and the number of bad obstacle levels is at most $\delta_1 K$. This gives an extra power at least $e_1/8$.

For $v\ge v_0$, use (3) with $D'=C_3 2^{\delta_3 K}\max_i A_i$, upper height $\min_i C_i$. Both starting positions are controlled exactly as above, and earlier histories on these streams are below their respective starts. The length available is at least $K(v-2\delta_3)$, with at most $\delta_2 K$ exceptions. Thus the gain is at least $\alpha v+ e_2v_0/2$. In either use, the obstacle width requirement can be restricted to the known obstacle portion from height $a$; disregard a bounded number of bottom dyads. The tests use only the workers through first hits of the respective $C$ and hence are permitted in §2.1.

Use just one estimate at a time. If $v\ge v_0$ the last gain gives the claim since $\ell_1+\ell_2\le1+v$. If $v<v_0$ and $m\ge1/4$, the single-worker gain suffices since $\alpha v_0< e_1/32$. If $m<1/4$ then (5) alone gives at least $5\alpha/2$. This proves the asserted strict excess.


Here is the promised order of the width choices. For the first three assertions allow at most $1/10$ atypical bins altogether, a **fixed** fraction. When choosing each $M_i$, use the global width tail with a small fixed multiple of $\delta_i/100$ as exceptional-height fraction, and exponent 3. Having obtained the gain $\tau$, use a **fourth** width bound with arbitrary large $M_4$ and arbitrarily small $\delta_4$ to retain the bare exponent $2\alpha-\tau/10$ on every bin missing a worker except an arbitrarily small fixed fraction. Indeed for $v\le \tau/(10\alpha)$ use (5) alone. For larger $v$ the same starting-position argument using $M_4$, $\delta_4\ll\tau/(20\alpha)$, and the bare staggered pair estimate yields gain at least $\alpha v-\tau/10$. This estimate does not require the obstacle to satisfy any width bound.

Hence, taking the fourth exceptional fraction and $\theta>0$ sufficiently small after $\tau$, on the event in (4) and outside the global width exceptions we retain power at least $2\alpha+\tau/2$ **on average** over the $n$ bins. We may sum over all choices of the exceptional bins. The total number of bin records, including first and last dyads for each occupied stream and the width flags, is at most $[C(K+1)^6]^n$. All additional per-bin constants are fixed before choosing $K$. Choose $K$ large so these costs together consume less than $\tau/4$ in the average power. The omitted end intervals cost a constant depending on $K$, and the global width exceptions already have a stronger bound. This proves (4).


## 3. Available windows for three guards

From $\theta n$ fully populated bins select a positive fraction of disjoint ordered quintuples of such bins, with consecutive indices differing by at least two and total index spread bounded. Take alternate fully populated bins, group in consecutive fives, and discard quintuples spanning more than a sufficiently large constant by the bound on their total span. There are finitely many pattern types, including the first index modulo a larger fixed constant; templates of a given pattern on this subgrid have disjoint height windows. Use all such patterns at every allowed dyadic scale, as long as all heights are between $8D$ and $T/8$. The extra bin compared to the pair proof in gates.md is used for an independent placement estimate.

On each stream retain:
* the first renewal at or above the start of the first bin, required inside it (the conditioning stop);
* the analogous first renewal of the second bin (the lower auxiliary stop);
* the first renewal of the third bin $[a,b)$, required inside it (the lower tip);
* the **last** renewal strictly below the end of the fourth bin $[g,h)$, required inside it (the upper tip);
* the first renewal of the fifth bin, required inside it (the upper auxiliary stop).

Here $g/b\ge2^K$; all aspect ratios are in fixed compact sets. Lower and upper guards are the parts from each auxiliary stop to the respective tip. Use the same definition of availability as in gates.md §3 with three disjoint routes instead of two. Specifically, bound the absolute horizontal positions of the conditioning stops by $M'a$, and require one of a fixed finite collection of polygonal templates for disjoint routes joining corresponding tips, each strictly between its own tip levels. The templates have positive clearance from the opposing guards in the staggered overlaps, normal end stretches and uniform room for the prescribed-end corridor estimates. In the central interval $[r,2r]$, $r=8b$, require nearly vertical corridors about three well-separated positions of order $r$ in absolute value with open windows for cuts. The horizontal bound on conditioning stops holds in all but an arbitrarily small fraction of the selected quintuples except with probability $O(2^{-3J})$ by choosing $M'$ after all bin constants, using the width at any dyadic height just above each first bin.

We need the following uniform geometry assertion. Conditional on the histories through the conditioning stops in their bounded range, the probability of all the required marks, with disjoint guards and discrete feasibility in the original order, but no available template, can be made arbitrarily small by enlarging the finite template list, at sufficiently large scales. Feasibility only needs to be imposed pairwise: at the lower end the lower of two tips must have an escape above the higher level on the correct side of the higher tip, strictly above its own level and avoiding the opposing guard, and analogously at the upper end in reverse. This is necessary under survival by the disjoint crosscuts. The claim is conditional before any avoidance restriction is imposed.


### 3.1 Compactness and absence of guard contacts

Scale by $a$. As in gates.md §3 the stopped paths from the conditioning stops on the event in question are tight as curves, with limiting simple arcs of area zero and no flat germs, and high probability compact containment. Append an ordinary bridge of height in $[a,2a]$ beyond the upper auxiliary stop, of mass $\gtrsim a^\alpha$, recover the stop uniquely, and use direct.md, simple-upgrade.md and the width tail on the resulting ordinary bridge. Each of the lower and upper auxiliary stops and each tip has absolutely continuous limiting position. For a first renewal landing at or above a threshold, first remove a jump born within $\xi a$ of the conditioning stop or of height at most $\xi a$. These cost $O(\xi^\alpha+\xi^{1-\alpha})$, the short jump by summing $O(j a^{\alpha-1})$ birth mass for height $j$ before the threshold. On the remainder the ordinary prefix atom is $O_\xi(a^{-5/4})$, multiplied under convolution by jump mass $O_\xi(a^{-\alpha})$. For the last renewal before $h$ use the ordinary prefix atom times the tail at the remaining distance, again removing remaining distance $\le\xi a$ at cost $O(\xi^{1-\alpha})$. These bounds hold before survival restrictions, retaining only whatever single-stream mark events are required.

The height of each tip at its own guard is attained only there, as in gates.md §3. For a lower guard, discard terminal jumps of height below $\xi a$. A second point at the terminal height separated by a fixed positive height retreat would necessitate a return in the last jump seen backwards from fixed macroscopic depth (truncate this depth below $\xi a/2$). Its jump measure is $o(a^{-\alpha})$ by the return estimate of continuum/ordered.md, with birth mass $O(a^\alpha)$. A constant-height interval is excluded by no flat germs. For an upper guard in reverse use the jump after the tip, first excluding distance $\le\xi a$ to $h$. Let $\xi$ decrease. Independence of the three fresh streams before restrictions and the preceding absolute continuity imply distinct lower tip heights, distinct upper tip heights, and that no tip height is a local extremal value of another guard. Such values lie in a countable set for any path, by rational subintervals. Each selected endpoint lies away from the opposing compact null-area guard.

For three arms we additionally need that disjoint guards in the approximating data have **disjoint limiting guards** almost surely. We verify this by randomizing the relative placements. Conditional on the original histories through their conditioning stops, discard the same $O(\xi^\alpha+\xi^{1-\alpha})$ exceptions at the lower auxiliary stops. Each such stop has position atom $O_\xi(a^{-2})$, and its future relative stream is independent. For a uniform domination, extend the future at the upper auxiliary stop by a free ordinary bridge of height in $[a,2a]$ as before. After division by $c a^\alpha$ we may ignore all mark requirements on the resulting ordinary bridge of height between $c'a$ and $C'a$ relative to its lower auxiliary start. Thus joint limiting data of the lower auxiliary placements and these future relative shapes are dominated, on compact sets, by a constant times planar Lebesgue measure on each starting position times independent finite limiting ordinary bridge measures. Indeed the discrete domination is a product of the counting measures with atoms $C_\xi a^{-2}$ and the normalized relative shape measures; extract a common weakly convergent subsequence on compact restrictions or by tightness. We may include the selected guard cutting times as extra marks and use this domination on the projection forgetting them.


Now apply §1 of simple-upgrade.md to pairs of subintervals of the enlarged relative shapes with rational cutting times, in any chosen limiting parametrizations. For almost every pair of placements, any intersection of such subarcs is stable under uniform perturbations. The assertion for **all** such rational pairs holds simultaneously and is independent of the actual guard cut selections. More intrinsically, almost surely every contact interior to two subarcs of the enlarged shapes forces an intersection under small perturbations of those subarcs, by choosing smaller rational subintervals about the contact. This property is measurable, for instance by a choice of parametrizations of the simple limiting curves by a strictly increasing continuous functional of their initial compact ranges, such as a weighted sum of truncated negative distances from a dense set. Thus along disjoint approximants an interior contact is impossible. Endpoint contacts were already excluded by the single-stream bounds and independence. Removing the $\xi$ cutoffs proves the claim. All these null statements pass to submeasures restricted by feasibility or survival, without dividing by the probability of those events.

### 3.2 Ordered routes

Consider the three limiting lower guards from below all the tip levels to the three respective lower tips. In reverse order of tip height, extend each guard from its tip to a common higher line by a simple route strictly above its own tip and disjoint from all previously extended guards. Use three prescribed target points in the required horizontal order on that line. The lower guards of tips still to be processed lie below the current tip level. For the highest tip the extension is immediate.

At a tip $p$ of height $l$, the previously extended guards in the slab above $l$ are disjoint compact sets. No bottom-to-bottom excursion in this slab can straddle $p$, and every final crosscut from the bottom to its assigned target must begin on the correct side of $p$. Indeed the extensions of the higher tips never affect the intersections with the current lower line; they stay strictly above their respective higher tip levels. Any offending subarc would already be an obstruction in the unextended higher guard, including the last crossing up to its own tip. These obstructions persist in the approximants: at the lower endpoints of each obstructing arc there are points just below the lower line arbitrarily near in the appropriate outward time direction by exclusion of local extremal values. The interior of the subarc stays strictly above $l$. Use nearby crossings of the approximating lines, preserving their strict side positions, and in the final case retain the actual higher tip. The strict maximality at that tip and exclusion of contacts with $p$ justify the same separation. This contradicts pairwise feasibility as in gates.md §3.


Consequently the elementary rectangle alternative used in gates.md §3 gives a path with clearance from $p$ to its ordered target. For clarity, use a large rectangle containing all these data, with small open bottom and top windows about $p$ and its target. A compact obstacle blocking all paths between them has a connected subset meeting both complementary boundary sides, by grid approximation and the planar crossing alternative. The obstacles here are a finite **disjoint** union, so such a subset lies in one previously extended guard. Its components in the slab are images of intervals by simplicity. Since it meets the upper line only at its target, such a blocking component would give precisely one of the ruled-out obstructions. The windows are chosen small enough that their centers connect freely to them. Perturb to a simple polygonal route with normal end stretches. This completes the inductive construction. The upper three guards are handled in reverse. The ordered routes can now be connected by disjoint polygonal corridors with the stipulated central windows.

These constructions have positive clearances for all nonincident parts. The same template with small adjustments works for nearby data. Passing to subsequences in any hypothesized failure of uniformity, couple convergent curves and marks as in §3.1 and use the clearance in the limit. An increasing exhaustion by finite rational templates and decreasing positive clearance cutoffs proves the uniform geometry assertion. Orientation can be treated separately for each of the finitely many assigned permutations.

As in gates.md §3, in any specified disjoint family the event of a prescribed set of bad feasible windows with the conditioning stops in their bounded range is bounded by the product of arbitrarily small conditional bounds. Tests on one window are decided by the last auxiliary stops before the next conditioning stops, with impossible overshoots discarded. Sum over subsets, choosing the conditional bound after $K,\theta$ and the patterns have been fixed. Omit a fixed number of the smallest scales if necessary. From (4) and the width bounds we obtain

$$
\Pr(\text{three survive},\ \text{no available window between }
      8D\text{ and }T/8)\ \le C(D/T)^{2\alpha+\epsilon_3}.                 \tag{6}
$$

Use all valid absolute placements of the fixed list of window patterns. We only need absence of any available window in (6). In particular (6) does not require that a synchronized level is already present.


## 4. Last insertion of a common level

Return to the three adjacent launches, with $D=2$. At an available window fix everything outside the three segments between lower and upper tips. Those tips remain the first and last specified renewals for every replacement by strict bridges between them. The replacements have unnormalized critical weights as in gates.md §4, with total at most $C r^{-15/4}$ by the three prescribed atoms. Use the template corridors to require a marked common level $j\in[r,2r]$ and a port in each of the three ordered open windows of width comparable to $r$. All six half-bridges have lower bounds $c r^{-5/4}$ with the six endpoints fixed, so the first moment of such marks is at least $c r^4 r^{-15/2}=c r^{-7/2}$. In the second moment, order the marks and keep the three lower and three upper atom bounds. Sum the first three positions and level as before, and use

$$
\sum_{i\le r} B_i^3\le C r^{1/4}
$$

for the intervening three independent bridges. This gives second moment $O(r^{-13/4})$. Discarding counts below $c_1 r^{1/4}$ costs at most $C c_1 r^{-7/2}$ in the first moment. Thus taking $c_1$ small and applying Cauchy–Schwarz leaves total mass $\gtrsim r^{-15/4}$ with at least $c_1 r^{1/4}$ common levels in the central windows. All replacements preserve survival. The staggered overlaps were constrained in the templates, and all other retained portions are entirely outside the relevant levels.

If no available window exists, pay (6). Otherwise classify by the **last** available window in increasing central scale $r$, breaking ties arbitrarily. Sum over the bounded number of patterns at each scale. Use the preceding comparison for this particular window, retaining absence of any available window with all bins above $C_*r$ where $C_*$ is a sufficiently large fixed constant. This absence is unchanged by the replacements: the earlier window ends below $C_*r$, and every later test uses only absolute heights, positions and guard data strictly above that height. Dropping exact lastness, bound the mass by a fixed constant times the sum over common renewals in these three central windows, **divided by $r^{1/4}$**.

For a marked level $j\in[r,2r]$, the three prefixes to it are strict disjoint bridges. Their total mass is at most $C r^{-3}$ by (T). Each continuation starts at a position of absolute value $O(r)$ on that line. Apply (6) to the fresh continuations with these specified pasts, increasing the new start parameter to a fixed multiple of $r$ so all its tests are above $C_*r$. The cost is $C(r/T)^{2\alpha+\epsilon_3}$, also valid by the trivial estimate at bounded ratios. Thus all cases for this scale cost

$$
C r^{-1/4} r\cdot r^{-3}(r/T)^{2\alpha+\epsilon_3}
              = C r^{-9/4}(r/T)^{2\alpha+\epsilon_3}.
$$

Shrink $\epsilon_3$ so $2\alpha+\epsilon_3<9/4$. Summing over dyadic scales proves (1).


## 5. Remote endpoints of finite chords

Let $D_R$ be any convex honeycomb polygon with diameter at most $C R$, all sides on pure lattice cuts. Launch at $0,1,2$ on a supporting horizontal wall. Choose any three remote ports $a,b,c$ at distances at least $c_* R$ from the launches, with no mutual separation required. They may lie on the launch wall itself. With any fixed pairing of the launches to them, write $Z_R(0a;1b;2c)$ for the disjoint chord mass. We obtain

$$
Z_R(0a;1b;2c) \ \le C' R^{-21/4-\epsilon'},\qquad \epsilon'>0.       \tag{7}
$$

In particular summing two of the remote marks gives $O(R^{-13/4-\epsilon'})$, and summing all three gives $O(R^{-9/4-\epsilon'})$. Convexity ensures there are $O(R)$ ports. The same proof bounds any family with global supporting pure lines at its marks and these diameter and separation conditions.

Take vertical height normal to the launch wall. With any fixed small $\delta>0$, discard arms of maximum height below $R^{1-\delta}$. Their mass is $O(R^{-A})$ for any prescribed fixed $A$. Indeed their lengths $n$ (after bounded port edits) are between $cR$ and $C R^2$ by the separation and simplicity. By sa3 §3, the critical mass of all walks of a given such length from a fixed start is polynomially bounded, by taking a box of radius $O(n)$. Theorem 1.1 and Corollary 1.2 there give simultaneous diameter upper bound $n^{3/4+\eta}$ and vertical span lower bound $n^{3/4-\eta}$ outside arbitrarily small polynomial probability. For sufficiently small $\eta$ the former and the required diameter $\gtrsim R$ imply that the latter exceeds $2R^{1-\delta}$. Sum the errors over lengths and bound other arms by independent polynomial costs.


### 5.1 Decomposition at the natural height

For each remaining arm write $h$ for its maximum height (port or vertex, bounded convention changes immaterial), $L$ for the lower end of its dyad, and $H$ for the height of its remote terminal. The scales $L$ for different arms may differ. Use this one-end variant of direct.md.

* If $H<0.7h$, split at a global maximum. The first piece $A$ is a weak upward bridge of span comparable to $L$, the last piece $C$ starts at its global maximum with terminal at least $0.3h$ below it.
* If $H\ge0.7h$, choose a vertical-height cut uniformly among the lattice levels between $0.3h$ and $0.4h$. Use the last minimum after the first crossing and a maximum up to that minimum, with the empty retreat convention at a single crossing. This gives a first weak upward bridge $A$ of span comparable to $L$, a retreat whose dyadic scale $s$ costs $O(s/L)$ in trial placement, and a terminal $C$ starting at its minimum with terminal at least $0.3h$ higher.

Refine **$A$ itself** by the fixed-depth outer trials of direct.md §1, and reserve many disjoint interior triples as in its §4, separated by several leaves from both ends of $A$. Thus the first leaf from the original launch is an upward bridge of span at least $c_d L$, with bounded recoding only at its opposite extreme. In particular its first hits through any fixed smaller height are genuine original hits. Charge the specified vector for this arm using the reserved triples as in direct.md §4, with scale $L$. The successful atom costs $C L^{-2}$ with the summable parameter multipliers there; total failure can be bounded by $O(L^{-p/32})$ for arbitrarily large fixed $p$ by choosing the fixed depth. The test-string version of the argument applies without restricting the chosen parameter to any compact range. The first leaf's launch history is disjoint from all inserted trials and retained. The other end $C$ still has any initial first-hit turn test at its extreme, unaffected by removing the vector.


After this removal, $C$ needs at most the single-end comparison (4) of direct.md. If the remote terminal's exterior pure normal is vertical, $C$ is already a weak bridge: a bottom terminal has $H=0$ and a top terminal is at the global maximum. Otherwise use a connector in the exterior half-plane of that terminal's **global** supporting line, to a terminal window of order $L^2$ possible positions at vertical displacement between $0.1L$ and $0.2L$ towards the initial extreme of $C$. Keep every connector strictly on the starting side of its terminal horizontal line until its end. Such corridors of scale $L$ exist also when the first outward normal points vertically away from the desired displacement: start with a short normal segment, move towards the lateral exterior with a positive margin in the supporting half-plane, and turn to a final vertical segment in the prescribed direction. There are only finitely many oblique normals. As in direct.md thin the mass to $c L^\alpha$ per slot. There is no need to divide the slots into bounded horizontal bins: for any two representations the portion between slots is a strict bridge relative to the parallel oblique lines by global support of the later input and exterior confinement of the earlier connector. Its length displacement in the normal coordinate is at most $C L$ by the size of the earlier connector. Equal levels again force equal slots. Thus (4) applies as stated.

The end then splits into the alternating chain of direct.md §2 with spans comparable to $L$, nonincreasing up to bounded recodings. The number $k$ of end pieces satisfies $k\le C R^2 / L$ since all spans are at least $c L$ and the extended simple path fits in a box of size $O(R)$. In particular $k\le C L^2$ for $\delta<1/10$. All summable bounds of §3a there therefore apply at scale $L$. The test event comparing the launches is independent of the terminal extensions; use (4) with the other shapes fixed, with no square-root loss on that event.


### 5.2 The launch event

Before integrating the turn probes on the three individual lists, preserve the entire three initial strings of their first leaves up to first renewals reaching $T_0=c_d'\min_i L_i$ with $c_d'$ sufficiently small. In particular survival through first hits of $T_0$ is necessary. For any event of probability $P$ on these stopped strings under the iid renewal law, the joint upper bound for the three lists, including this event and the three atom charges, is

$$
C(1+\log R)^6 P\prod_{i=1}^3 L_i^{\alpha-2}.                 \tag{8}
$$

Here and throughout the statements apply to unnormalized masses. On a given strict bridge the stop is intrinsic, and a specified stopped string has the same product weight as its occurrence in the stream.

For precision about small scales we detail the comparison of wall.md §2 yielding (8). Fix the near stopped strings. For a first leaf of scale comparable to $L$ let $u\le C L$ be the smaller incident scale at its other end. Use an ordinary probe there with $q=c u$ for a sufficiently small fixed $c$; bounded turns use the empty test. If the two probes do not share a jump, the intervening occurrence measure costs at most $C L^\alpha$, exactly the ordinary baseline. If they share a jump then this jump has height comparable to $L$, is already charged, and the far end is B. Its prefix to that jump in the reverse direction has height $f<q$. If its neighbor is G, use only the ordinary avoidance test $E$ of continuum/ordered.md through a sufficiently small fraction of $1+f$, rounded down. Use the prefix dyad to set this threshold, before the marked birth. The first-hit crosscuts used by this test are genuine. The prefix costs $C(1+f)^\alpha$ per dyad, canceled by the test. The opposite continuation to the G stop costs at most one. This costs $C(1+\log R)$, within the combined baseline $C L^\alpha u^{-\alpha}$ up to this logarithm.


If the neighbor is B with pre-jump height $g<q$, use $E$ at a small fraction of $1+\min(f,g)$, before either marked birth. The two renewal-prefix sums after this test give at most $C u^\alpha$ per dyad pair: their product before the test is at most $C(1+f)^\alpha(1+g)^\alpha$. Charge the neighbor's bad jump at the ordinary $O(u^{-\alpha})$ cost. If the neighbor has Z type, use its usual piece and B-end budget; its jump has not been tested at all from this side and so is available for any charged test on the other side. This yields the baseline again up to $C(1+\log R)^2$, uniformly in the near stopped string. All other pieces retain the ordinary probes of direct.md, in particular the failures on disjoint interior triples and the close-pair gains in the remote end. The small retreats are summable with their placement factors by (6) there. These integrations are in the same relative coordinates as its (2), and only disjoint local strings or the prescribed giant sharing records are used. There is no turn cost *between* lists in this calculation. The prescribed launches fix their translations. Integrate the three near strings last at cost $P$, proving (8).

Use $P\le C T_0^{-2\alpha-\epsilon}$ by (1). Since $L_i\gtrsim R^{1-\delta}$, we have a bound up to polylogarithms of $R^{-(1-\delta)(21/4+\epsilon)}$. Choose $\delta>0$ sufficiently small after $\epsilon$, and sum the logarithmically many dyads per arm. This proves (7).


## 6. Sharp transfer with the conditional estimate

Assume in addition the first-history estimate in deformation/conditional.md and the sharp $S_3(T)\lesssim T^{-9/4}$ estimate of deformation/three-survival.md. Then in the same setting as (7) the stronger bound is

$$
Z_R(0a;1b;2c)\ \lesssim R^{-6}.                   \tag{9}
$$

It includes terminals on the launch wall itself, with no mutual separation required. More generally the transfer works with any fixed power $\sigma$ in $S_3(T)\lesssim T^{-\sigma}$, giving $R^{-15/4-\sigma}$. We detail the uniformity where some path's vertical height is much smaller than its horizontal range.

### 6.1 Tagged estimates away from the first history

In a chain with one marked first piece as in conditional.md, write $f$ for any nonnegative normalized function of its initial history to the first hit of $b$. In this use $b$ is a small fraction of that piece's scale. We can retain a single factor

$$
\exp(c\,\mathrm{diam}_x(P)/t)                 \tag{10}
$$

on an **unmarked** piece $P$ of scale at most $C t$, at the price of an absolute constant in the counting bound. For this use do not require any extra M residual atom or close-pair height restriction on $P$. The obligatory E, F and paired tests, including their return tags, remain in force. The parameter $c>0$ can be taken fixed depending only on the indicated fixed ratio $C$ and estimates, not on $f$. This estimate concerns one factor per entire list.

Here are details. Split $P$ into stopped strings or pre-giant prefixes, possible giants, and an occurrence middle as in the ordered-turn estimate. Take $S=C't$ in (6) of exponential-row.md (EW), or the actual dyadic scale if smaller. For stopped strings imposing a height cutoff may be needed for this tilt; it is a necessary restriction since every string is in $P$. Use (7)–(8) of EW for ordinary blocks, with the fresh or designated giant tilt from its (4)–(5). This applies to prefixes before bad jumps as well as the tested strings themselves. To see the only modified case, when a worker in $P$ faces the marked obstacle in $F_f(h,r)$, repeat the single marked-jump calculation in EW for an ordinary worker jump of dyadic height $a$.


In the early obstacle-birth case keep $F_f$ at half the worker birth dyad, using the $O(1)$ bound of conditional.md, then charge that worker birth and its tagged jump. In the early worker-birth case keep the ordinary designated-jump $F$ test with the exponential tilt on that jump, then the later birth count and $\mu_r$ of mass at most one. For comparable births retain the earlier $E$ test and count both births and fresh charges. The cutoffs are as in EW, chosen large enough for the smaller $F_f$ test's birth restriction. The bound is $C(h/a)^\alpha(1+\log_+(h/a))$, since the factor $r^{-\alpha}$ in (8) there is simply replaced by one. Summing with $a/S$ as in EW proves (10) on this worker. In any test with simultaneous return tags take Cauchy–Schwarz between the tilted estimate at twice the rate and the original tagged estimate, preserving a positive power on all summable tags. Only a bounded number of strings comprise $P$, so use Hölder for their combined tilt. If $P$ carries an untested pre-giant prefix, its occurrence mass up to the birth dyad and tilt are treated together by EW. All charges are at the block level as in EW and conditional.md, so no change of the height-scale powers is required.

For any event measured by the three first-hit histories of height $b$, the launch comparison underlying (8) now costs exactly its iid probability, with no logarithms. Indeed condition on each **individual first-hit** path of positive probability by taking its normalized indicator as $f$; these are countably many. Use the marked estimates independently on the three lists, then sum those bounds with the three probabilities over the required histories. This need not hold for arbitrary functions of the three stopped **renewal** strings, which contain more information.


### 6.2 Finding horizontal displacement on an unmarked piece

Use §5 with arm scales $L_i\ge c R^{9/10}$, and put $L=\min L_i$. Also discard paths with a subarc of vertical span at most $C R^{9/10}$ and diameter at least $c R$. For any fixed $c,C>0$ these cost $O(R^{-A})$ for any prescribed fixed $A$. Apply the same sa3 argument as in §5 to the middle subarc, summing over its possible starts in the box. Its two other portions are bounded independently by the polynomial box estimate. Total failure on any arm in the displacement trials is likewise negligible by choosing the fixed depth sufficiently large. Constants can depend on that depth.

We will show, for any fixed $p>0$, that the mass at these height scales is bounded, apart from the preceding negligible errors, by

$$
C_p \,(L/R)^p L^{-\sigma}\prod_i L_i^{-5/4}.                   \tag{11}
$$

When $L\ge c_0 R$ for a fixed sufficiently small $c_0$, use §5 with the preceding first-history comparison at a fixed small multiple of $L$. Consequently consider $L<c_0R$ and select one arm realizing this minimum. Its horizontal displacement is at least $c_2 R$ by terminal separation. Keep the decomposition of §5.1 and the fixed-depth refinement of its first bridge. Among the resulting bounded number of pieces (including the terminal $C$ and any small retreats), at least one has absolute horizontal displacement $\gtrsim R$. Take the union over these possibilities. If this witness is not the very first leaf, (10) with $t=L$ suffices for (11). Indeed omit from the reserve list any triple touching the witness or a neighboring turn, still retaining the required fixed number of trials. Keep the ordinary probes on its turns. Thus the original atom and trial estimates apply, and the witness gives an extra factor $C e^{-cR/L}$.

For a witness contained in the terminal $C$, use the event comparison (5) of direct.md for that end, since the width event persists on extension. The unweighted and width-event estimates both retain the same first history, which is on another piece, so there is no square root on its probability. If the extended end has $k$ pieces, one has horizontal diameter at least $cR/k$. Use (10) on that piece, omitting its close-pair height restriction if any. This costs at most a fixed power of $k+1$ beyond the usual tail, also counting the witness choices. The gain $C e^{-c R/(kL)}$ thus yields any fixed power of $L/R$ after summing the superexponential tail in $k$, also after the Cauchy–Schwarz square root. These arguments use the history at a sufficiently small multiple of $L$.


### 6.3 Peeling the first leaf

It remains possible that the very first leaf of the selected arm has absolute horizontal displacement $\gtrsim R$. Use nested stages of the initial peeling in deformation/three-survival.md §1 with nominal scales

$$
t_j=t_0 4^{-j},\qquad t_0=c_d L ,
$$

where $c_d$ is chosen sufficiently small for the first leaf to have span between $t_0$ and a fixed multiple thereof. At stage $j$ use the current actual initial weak bridge before recoding. Its span is at least $t=t_j$ on entry. Choose a trial uniformly between $t/4$ and $t/3$, taking the last minimum $y$ after first crossing and a maximum $z$ before $y$ (empty retreat allowed). Whenever $z\ge t/2$, retain the initial bridge to $z$ and continue with this same trial window and a fresh choice. Record the two peeled pieces. At the final split $z<t/2$, record the two new peeled pieces as well, and retain the new initial bridge for the next stage. Its span is between $t/4$ and $t/2$, as needed. Work with the actual heights, allowing bounded lattice conventions. The second and subsequent entries thus have a span between $t_j$ and $2t_j$. Make the local recodings only on the frontier. Stop this procedure before $t_j<R^{9/10}$.

At some stage the sum of absolute horizontal displacements of the pieces peeled **at that stage** must be at least

$$
c_3 R(t_j/L)^{1/2}.                               \tag{12}
$$

Otherwise their geometric sum is small by choice of $c_3$, leaving the excluded displacement on an initial subarc of span $O(R^{9/10})$. Take a union bound over the witnessing stage, performing no further peeling beyond it. Tests on the original first-hit histories are retained through $b=c'_d t_j$ for a sufficiently small fixed $c'_d$, still strictly before the first retained piece's far end. All peeled pieces are unmarked.


Here is the uniform cost of the new stages. At a stage with $k$ nonterminal splits the two pieces peeled at each such split have spans $\asymp t$. At the final split the upward piece has span $\asymp t$, while the retreat of scale $s$ has placement factor $C s/t$, giving the same summable gain $C(s/t)^{1-\alpha}$ as before. Use the paired-height tail of three-survival.md §1 on the $k$ nonterminal pairs. Their span differences sum to $O(t)$ before bounded local recodings, since each is the drop in the current terminal height. Again $k\lesssim R^2/t\lesssim t^2$. Except for $O(\sqrt{k+1})$ pairs these differences are bounded by $Ct/\sqrt{k+1}$. With probe thresholds reduced by $(k+1)^{-1/100}$ on internal turns of the list of peeled nonterminal pairs and fixed-fraction thresholds at the junctions, the M-close-pair or BB gains thus give $C^{k+1}(k+1)^{-c k}$, allowing a fixed number of omitted close-pair restrictions. The power count is unchanged up to a constant for each stage: replacing one piece by $2k+3$ pieces adds $2k+2$ turn costs, all ordinary stage spans being comparable to $t$, and the exceptional small retreat was just accounted for. The fixed span ratio at successive stages introduces only fixed constants at the junctions. For a prescribed final list, all intervening trial restrictions cost at most 1 apart from the stated final-retreat factors, by independence and the level-placement argument of direct.md. All scale choices, recodings and local records cost at most $C^{k+1}$ per stage.


On the witnessing stage one of the $2k+2$ peeled pieces has diameter at least $c R(t_j/L)^{1/2}/(k+1)$, up to a bounded edit. Use (10) on that piece with $t=t_j$, allowing one omitted height restriction. For any fixed $q>0$ the exponential gain is at most

$$
C_q (k+1)^q (L/R)^q(t_j/L)^{q/2}.
$$

It is important that only this stage requires a tilted piece. Summing over the counts and scales of all the stages therefore gives the bound

$$
C_q\, C^{j+1}\,(L/R)^q(t_j/L)^{q/2}
                  t_j^{-\sigma}\prod_i L_i^{-5/4}
$$

by first-history linearity and the original atom estimates. The constant $C$ in the geometric stage factor is independent of $q$. Choose $q\ge p$ so large that these terms sum to (11). Finally sum (11) over the three dyads: for a given minimum $L$ the two other dyads sum geometrically, and $p>15/4+\sigma$ suffices for the last sum. This proves (9) with the additional inputs.
