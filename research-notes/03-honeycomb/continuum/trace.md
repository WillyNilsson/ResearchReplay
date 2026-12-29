# From smooth-domain ratios to curves

Proof draft. The discrete estimates cited here are conditional on the specified recent preprints. The argument does not establish the smooth-domain partition function asymptotic.

## Scope of the reduction

Let $D$ be a bounded smooth Jordan domain with two marked boundary points $a,b$ in flat portions parallel to lattice cuts. Lattice paths have ports on these straight cuts with normal entry, a lattice spacing of order $1/R$, and the usual critical weight per visited center. Use compatible approximations of the domains, for example inner triangle approximations with the common straight boundary portions kept fixed. Write $Z_R(D;a,b)$ for the unnormalized mass. For a smooth subdomain $U\subset D$ agreeing with $D$ near both marks, set

$$
V_U=\overline D\setminus\overline{D\setminus U}.
$$

Denote by $H_D(a,b)$ the boundary excursion kernel (the constant normalization cancels).

These are sufficient inputs for the reduction.

1. For all such $U$,

$$
\frac{Z_R(U;a,b)}{Z_R(D;a,b)}
 \longrightarrow
 \left(\frac{H_U(a,b)}{H_D(a,b)}\right)^{5/8}.
\tag{A}
$$

2. A local stability assertion at the marked boundary portions. For new port positions $x,y$ obtained by moving $a,b$ inward and tangentially by at most $\eta$ in scaled units, move the flat neighborhoods in parallel to the new positions, with a smooth transition just outside the original smaller neighborhoods. Write the new domain as $D_{x,y}\subset D$. It suffices that

$$
\lim_{\eta\downarrow0}\liminf_{R\to\infty}
 \inf_{x,y}\frac{Z_R(D_{x,y};x,y)}{Z_R(D;a,b)}\ \ge 1,
\tag{B}
$$

and $Z_R(D;a,b)\ge c R^{-5/4}$. It is enough to use any smaller compatible family of smooth local shavings, with a fixed-width flat neighborhood of each new mark. The full unnormalized kernel asymptotic with a common bounded positive amplitude (possibly depending on each oriented marked lattice cut), stable for vanishing smooth perturbations of the domain and marked locations, implies these assumptions. Lattice phases of the parallel cuts should match by translation.
3. The critical bridge estimates and the ordered-turn input listed in `ordered.md`, plus the prescribed-port corridor lower bound and the planar displacement atom described below.

Part (A) alone gives convergence of the closed ranges. Part (B) is used below in moving from fixed ports to the bridge ensembles. The alternating-turn argument addresses genuine macroscopic backtracking, which does not follow from range convergence in purely deterministic curve theory.

## Closed ranges

Compactness in the Hausdorff metric gives a subsequential limiting closed range $C\subset\bar D$. It is connected and contains $a,b$. Let $S$ be the simple chordal SLE $8/3$ range. Chordal restriction identifies the right side of (A) with $\Pr(S\subset V_U)$. The comparison of discrete subdomains, in a coupling with almost sure Hausdorff convergence, gives

$$
\Pr(C\subset V_U)\ \le\ \Pr(S\subset V_U)
 \ \le\ \Pr(C\subset\overline U).
\tag{3}
$$

For the first inequality, a compact subset of $V_U$ has positive distance from the closed removed set. Away from the common flat pieces use nested inner approximations, so all triangles close to that compact set and admissible in $D$ are also admissible in $U$. For the second, any subsequence of paths in $U_R$ has limiting range in $\bar U$. These inequalities do not require a separate continuity-event claim for $C$.

We spell out the passage to a determining class. For a finite family of tests put $O=\cap V_{U_j}$, relatively open in $\bar D$, and only retain its component containing both marks. If such a component does not exist the containment event for either connected range is empty. The part inside $D$ is simply connected. Indeed it is a component of the intersection of simply connected planar domains whose complements on the sphere are connected and intersect at infinity. The relative boundary charts are half-disks, so adjoining relatively interior pieces of $\partial D$ does not connect two distinct interior components. This marked component admits an increasing exhaustion by $V_{W_n}$, where $W_n$ are smooth Jordan domains agreeing with $D$ near the marks and $\overline W_n\subset O$. Here and below closure containment is in the relative plane $\bar D$. One construction uses a smooth coordinate map from $\bar D$ to a closed disk. Cover a prescribed compact subset of the component by finitely many small open disks and relative half-disk charts with closures in $O$. Join this finite family by finitely many thin paths in $O$ meeting the interior, thicken, and fill the bounded complementary components away from the boundary circle. A disk in the complement of the interior component cannot be enclosed, by simple connectivity. The thickened union can be chosen to be a finite piecewise smooth region meeting the boundary circle on finitely many arcs, then rounded smoothly while retaining the compact set and staying in $O$. For example take a finite polygonal approximation in boundary charts and smooth the finite corners by local inward or outward perturbations with smooth tangency on the retained boundary arcs. Iterating over an exhaustion by compacta also containing the preceding closures gives the assertion.

Applying (3) to $W_n$, then using compactness of the ranges inside $O$, yields equality of the probabilities for this finite intersection of tests. Thus the joint laws of all countably many test indicators agree. Use a countable subfamily with the following property. For every simple arc $A\subset D\cup\{a,b\}$ joining the marks and every $\epsilon>0$, there is a test with $A\subset V_U\subset A^\epsilon$, where $A^\epsilon$ denotes the open $\epsilon$-neighborhood. To see the existence for an individual arc, use a topological rectangle around the arc meeting the boundary in two short arcs at the marks (Jordan–Schoenflies in boundary charts), take it inside $A^\epsilon$, then smooth an interior approximation as above. Countably many tests suffice by second countability of the hyperspace, since containment in $V_U$ is open and the neighborhood inclusion can be made strict. Couple $C,S$ with identical indicators by regular conditional probabilities on this countable vector. Almost surely $C\subset S$. Connectedness and the two marks give $C=S$. This handles all Hausdorff subsequences.

## Two equal-height extrema are unlikely in the free-height bridge ensemble

Here lengths and heights are in unscaled lattice units. For any one lattice normal chosen as vertical, let $\mu_R$ be critical weight on strict bridges from a fixed root to all terminal ports and all integral heights in $[cR,CR]$. Its mass is $O(R^\alpha)$. Fix $r>0$. A peak of prominence $rR$ on a path means a maximum on a specified time interval whose two endpoint heights are at most the maximum minus $rR$. Use two intervals with disjoint interiors and separated peaks. Define valleys by reversing the signs. The event $E(r,\xi)$ is that two such peaks, or two such valleys, have heights within $\xi R$. We claim

$$
\lim_{\xi\downarrow0}\limsup_{R\to\infty}
     R^{-\alpha}\mu_R(E(r,\xi))=0.
\tag{4}
$$

The event is unchanged or preserved when a path is extended at either end.

Use an ordered ternary tree to split a weak bridge. For an upward one, take a maximum downward change in height between an earlier and a later point, and if it is at least $rR/3$ split at those two points. They can be centers with a fixed tie rule. The first point is a maximum before the second, and the second a minimum after the first. The three children are therefore weak bridges up, down, up. Each has span at least the downward change and at most its parent's span. For a downward bridge reverse the convention. Stop when every piece has reverse oscillation less than $rR/3$. All leaves after a split have spans between $rR/3$ and $CR$, and the chronological leaves alternate orientations. The same holds for any partial tree with unused children retained as leaves.

First bound the probability of depth at least $k$. Retain only one branch of $k$ splits with all siblings as leaves, so there are $2k+1$ leaves. There are at most $3^k$ possible branch choices. Each complete or partial tree of the given shape is recovered from the ordered leaves and their bounded recoding records. For a parent of span $h$ and chronological children of spans $a,d,c$ we have

$$
h=a-d+c,\qquad d\le a,c\le h .
$$

If one child continues and its height drops by at most $R/\sqrt{k}$ from the parent, the other two spans differ by at most $R/\sqrt{k}$. For a continuing middle child both outer spans belong to the same interval $[d,h]$. Total decrease along the branch is at most $CR$, so all but $O(\sqrt k)$ sibling pairs satisfy this bound. The pairs are disjoint.

Apply (1) of `ordered.md` with $q_e=\lfloor c'R(k+1)^{-\lambda}\rfloor$ throughout, for fixed $\lambda>0$ small. We only need the $\limsup$ at each fixed $k$, so the rounding causes no loss. If at least one quarter of leaves are M, at least $k/5$ disjoint close pairs for all sufficiently large $k$ contain an M, counting each pair only once. The middle kernel of one such leaf costs $C(k+1)^{-\alpha/2}$ after the other shape is fixed. These restrictions are independent between pairs and uniform in the end probes. The full chain bound is then at most

$$
C^k R^\alpha (k+1)^{2k\lambda\alpha-\alpha k/10}.
$$

If there are fewer than one quarter M, at least half the turns up to a bounded error are BB, since each Z has two B ends. More precisely a turn that is not BB uses an M end, and a GG turn uses two M ends. Thus $\#\mathrm{BB}-\#\mathrm{GG}\ge 2k-2\#\mathrm{M}\ge k-O(1)$. Equation (1) now bounds the mass by $C^k R^\alpha(k+1)^{-\lambda\alpha(k-O(1))}$. All label choices and branch choices are exponential in $k$. Choosing $0<\lambda<1/40$ proves

$$
\lim_{k\to\infty}\limsup_{R\to\infty}
    R^{-\alpha}\mu_R\{\text{tree depth at least }k\}=0.
\tag{5}
$$


Below depth $k$, the tree has bounded size depending only on $k$. Each peak of prominence $rR$ occurs, with the same height, at an internal junction of leaves. Indeed if it is in an upward leaf, its right boundary must occur before the right endpoint of the peak interval because a decrease of $rR$ inside that leaf is impossible. The boundary height is at least the peak height, hence equal to it. For a downward leaf use the left boundary. The argument for valleys reverses signs. If the peak occurs at a junction already, use that junction. Two disjoint peak intervals give distinct junctions. For $\xi<r/4$ and $R$ large they cannot be adjacent since every leaf has span at least $rR/3$.

For prescribed two junctions separated by at least two leaves the height difference is a signed sum of the intervening spans. Choose one turn strictly inside this list of leaves. At that turn alone set $q=\lfloor c'\sqrt{\xi}\,R\rfloor$, and take all other thresholds $c'R$. If its two incident leaves are Z, the BB multiplier gives $C\xi^{\alpha/2}$. Otherwise an incident M has a residual height restricted by the signed sum to an interval of width $2\xi R+O(1)$. It gains $C\xi^\alpha$, while even the GG multiplier loses at most $C\xi^{-\alpha/2}$. The other factors are bounded at fixed $k,r$. Summing the bounded number of possibilities, taking $\xi\downarrow0$ and then $k\to\infty$, proves (4).

## Connector and gluing lemma

For a fixed piecewise smooth simple route in an open corridor of positive relative width from a prescribed port to another, with straight initial and final stretches normal to the two locally flat pure boundary cuts, the mass of chords within the corridor is at least $cR^{-5/4}$. The constant can be uniform in a sufficiently small neighborhood of the endpoint positions. The route can wind.

Here are details of this use of *Critical honeycomb chords with prescribed boundary endpoints* (PC), §3. Choose disjoint arms of the route from the two ends until they approach a small disk in its interior. In that disk arrange two terminal parallel segments with the same directed normal, with separation $\ell R$ and endpoints on a common cut. Choose $\ell>0$ sufficiently small so that the half-plane arch of diameter $A\ell R$ from PC Proposition 2.1(ii) fits in the disk on the far side of the common cut. Earlier parts stay clear of this arch. The two arms can be polygonal lines using only the six pure normals, with turns of at most $\pi/3$. To construct them, use a sufficiently fine triangular grid of the allowed directions in the open corridor, join prescribed initial and final straight pieces by interior grid paths in the disjoint tubes, erase loops, then bevel each $2\pi/3$ turn by a short segment in the intervening grid direction. All these geometric choices have positive clearance from the complement and nonincident pieces, except at their intended junctions. Only finitely many macroscopic segments are used. The starting cut of each leg is normal to the preceding direction and the terminal cut normal to its own direction. Hence PC Proposition 2.1(iii) gives mass at least $cR^{-1/4}$ to the free landing port of that leg within a narrow corridor. Choose tolerances successively small to keep all junctions in their prescribed windows and the terminal gap between fixed multiples of $\ell R$.

Vary each interior junction cut in a window of $\asymp R$ levels and use one common terminal-level window. The $p$ legs and completing arch have averaged indicator first moment at least $cR^{-p/4-5/4}$. For two independent lists of levels the relative order at a given junction is determined in its isolated crossing neighborhood. The two cuts there split off a strict bridge of their difference height, and the long portions between neighborhoods cost $O(R^{-1/4})$ each by the two-cut upper bound. The terminating arch at the higher common cut costs $O(R^{-5/4})$. Averaging the $p-2$ ordinary difference bridges and the two sharing the terminal level gives an extra factor $O(R^{-(p-2)/4-1/2})$, since the negative powers $1/4,1/2$ are integrable. The second moment is at most $C R^{-p/2-5/4}$. This is the proof of PC Proposition 3.1 with the local junction neighborhoods placed along the chosen corridor. Cauchy–Schwarz gives the lower bound. In particular it gives the lower bound on $Z_R(D;a,b)$ used above.

Take one of the lattice normals as vertical. Surround $\bar D$ by a much larger horizontal strip. Choose a fixed bottom root $p$, and allow the upper terminal port $q$ to vary over a small two-dimensional window of order $R^2$ choices on the upper side, varying both height and transverse position. Every resulting strip has height comparable to $R$. In the exterior of $D$, connect $p$ to the patch at $a$, and the upper terminal window to the patch at $b$, by two disjoint tubes. Require locally perpendicular approach to the marked flat pieces. This is possible in the annulus between the two Jordan boundaries, with the outer marks chosen freely. The tubes have a little clearance for the variation of $q$ and of the local marked ports below.

Let $P_a,P_b$ be small disjoint rectangular patches centered at the marks and use the local inward coordinates $\lambda_a,\lambda_b$ perpendicular to the corresponding flat pieces. Let $x,y$ run over two-dimensional windows of ports in these patches, at nonnegative inward distance at most $\eta_0 R$ and tangential displacement at most $\eta_0 R$, for $\eta_0$ fixed sufficiently small. A central admissible chord from $x$ to $y$ lies in the same ambient domain $D_R$, subject within $P_a$ to $\lambda_a>\lambda_a(x)$ on centers and within $P_b$ to $\lambda_b>\lambda_b(y)$. Denote its total critical mass summed over $x,y$ by $S_R$.

For each $x$, choose a submeasure of critical connectors from $p$ to $x$ inside the first exterior tube with total weight exactly $cR^{-5/4}$. For each $y$, choose a submeasure of connectors to variable $q$ in the second tube of total weight exactly $cR^{3/4}$, using $cR^{-5/4}$ per terminal port and a window of order $R^2$ such ports. This is possible by the lower bound just proved, by thinning with factors between zero and one. Require both outer connectors to stay outside $D_R$ except in the corresponding patch, to stay strictly on the outer side of their own local cut in it, and once they reach any candidate slot in the inner part of the patch to remain in that patch until the junction. The last property holds in the direction toward the central chord, by using a thin final tube segment lying well inside the patch past its first approach to the slot window. These are open corridor conditions with the designated terminal flat cut. They can be enforced uniformly by taking $\eta_0$ small. Every allowed concatenation is simple.

For an output bridge, sum over its representations the products of the two thinning factors. For any fixed $x,y$ the representation is unique, because the two corresponding local cut segments in the patches are crossed only at their junction ports. Let $N$ be the resulting nonnegative function. The first moment is $c'R^{-1/2}S_R$. For two representations, order their two cuts separately on each side in the direction from the outer connector to the central chord. The two orders may disagree. On one side the difference arc is a strict bridge between the local cuts. Indeed it stays inside the patch by the connector condition at the inner cut, lies strictly beyond the outer cut by the central condition at the outer cut, and lies before the inner cut by the outer condition there. The inner slot is later along the connector, with the larger inward coordinate. A tie forces the ports to coincide. Since the patches are disjoint both cuts on the first side precede both on the second side. Between the two innermost cuts is a central admissible chord for these slots, even if they came from different lists. On each end retain the thinning factor only for the outermost connector and drop the other, which is at most one. These outermost connectors are genuine chosen connectors to their slots. For fixed inner slots the difference masses summed over the independent outer slots are at most $\sum_{j\le CR}B_j\le C R^\alpha$ apiece. Their shapes determine the outer slots. The outermost connector masses have the uniform product bound $CR^{-1/2}$ by construction. Thus

$$
\int N^2\,d\mu_R\le C R^{2\alpha-1/2} S_R=C R S_R .
$$

Together with $\mu_R(1)\le C R^\alpha$, Cauchy–Schwarz gives $S_R\le C R^{11/4}$.

If a central event $E$ implies a bridge event $E'$ on concatenation, restrict the first moment to these inputs, bounding its second moment by the one just proved. The result is

$$
\frac{S_R(E)}{R^{11/4}}
 \le C\left(\frac{\mu_R(E')}{R^\alpha}\right)^{1/2}.
\tag{6}
$$

This holds separately for any of the lattice normals chosen as the exterior vertical direction. The thinning is useful because no upper bound for fixed ports of the winding connector tubes has been assumed.

## Removal of the fixed ports

At each of the original marks start an independent sequence of irreducible bridges in its own inward normal direction. Take the first $k=\lfloor\varepsilon R^\alpha\rfloor$ pieces, retaining only those configurations with sum of diameters at most $\eta R$ at each mark, for $0<\eta<\eta_0$. The discarded probability is $O(\varepsilon\eta^{-\alpha})$ by the tail and truncation bound. For their endpoints $x,y$, append an arbitrary central chord of the shaved domain $D_{x,y}$ in (B). This construction is injective. For each end, the first $k$ positive local levels crossed exactly once in its patch recover the $k$ irreducibles. All visits of the prefix to those levels occur in the patch. The appended path cannot cross the levels at or below its cut anywhere inside the patch. The other prefix is outside. Product probability for the two prefixes is their critical weight. Consequently (B) makes the normalized unrepresented mass tend to zero in the successive limits $R\to\infty,\ \varepsilon\downarrow0,\ \eta\downarrow0$.

For any given $x,y$, the joint probability of their prefix displacements is bounded by $C k^{-16/3}\le C_\varepsilon R^{-4}$, by the planar atom bound PC Proposition 6.2. The shaved chord is in the central family above. Dividing by the connector lower bound at the two original marked points gives the bound

$$
\Pr\{\text{represented path with central event }E\}
 \le C_\varepsilon R^{-11/4} S_R(E).
\tag{7}
$$

For an event of repeated peaks as in (4), trimming prefixes and suffixes of diameter at most $\eta R$ retains peaks of prominence $rR/2$ if $\eta$ is small relative to $r$. The maxima themselves remain: an endpoint portion of diameter less than $rR/2$ cannot contain a peak and the preceding or following low point. Replace any discarded low endpoint of a peak interval by the corresponding prefix or suffix junction. The height change is $O(\eta R)$. The same holds for valleys. Combining (4), (6), and (7) for fixed $\eta,\varepsilon$, then taking the two small-parameter limits, proves that under the original chord law

$$
\lim_{\xi\downarrow0}\limsup_{R\to\infty}\Pr(E(r,\xi))=0
\tag{8}
$$

for each $r>0$ and separately in two nonparallel lattice-normal projections.

## Recovering the traversal

On a coupling of the Hausdorff convergence to $S$, write $g:[0,1]\to S$ for an injective continuous parametrization, oriented from $a$ to $b$. Almost surely every nontrivial subarc has dimension $4/3$. Indeed for half-plane capacity time the dimension of the initial segment has the same distribution at all positive times by scaling. Monotonicity and Beffara's theorem for the whole trace give the assertion for these initial segments. The domain Markov property at positive rational times gives it for all rational time intervals, since conformal coordinate changes preserve Hausdorff dimension locally away from the tip. Intervals at the endpoints contain such intervals. Any nontrivial subarc must therefore have a nonmonotone projection in at least one of the two chosen directions. Otherwise the two bounded variations would make the subarc rectifiable.

Here is a deterministic check of convergence. Extend $g^{-1}$ to a continuous function $\pi:\bar D\to[0,1]$, or to a larger compact box, by the Tietze extension theorem. Let $g_R$ parametrize the polygonal chord and put $f_R=\pi\circ g_R$. Hausdorff convergence gives $\|g_R-g\circ f_R\|_\infty\to0$ and the endpoints of $f_R$ approach 0 and 1. If all downward deviations $\sup_{s<t}(f_R(s)-f_R(t))$ vanish, the nondecreasing running maximum differs uniformly by $o(1)$. Normalize its two endpoints and interpolate with a vanishing positive multiple of the identity to obtain an increasing homeomorphism. The curve distance then tends to zero.

If the distance fails to go to zero along a subsequence, pass to a further subsequence where a fixed positive downward deviation gives three complete traversals, forward, backward and forward, of a common nondegenerate interval $[u,v]\subset(0,1)$ by $f_R$. For each traversal take the portion from the last visit to its starting level before the first hit of the other endpoint. This portion stays in $[u,v]$ and takes every value there. Choose the projection in which the limiting subarc is nonmonotone. On some smaller interval $[w,z]\subset[u,v]$ it has a maximum strictly above both endpoints, or a minimum strictly below. This is the elementary three-point test for monotonicity of a real continuous function. Restrict two traversals anew to this smaller interval. Their maxima in the first case, or minima in the second, approach the same limiting extremal height and have prominence bounded below by a common positive number. Thus (8) excludes a persistent positive probability of such a failure.

For the last probabilistic implication one can argue without requiring almost sure convergence in (8). Fix a distance tolerance $e>0$. For each simple limiting arc $S$ as above there are $u_0>0,\rho>0$ depending on $S,e$ such that whenever the Hausdorff distance to $S$ is small and the curve distance is greater than $e$, a downward deviation of size at least $u_0$ occurs. Choose a finite grid of intervals such that every interval of length $u_0$ contains a grid interval of positive length. For each grid interval choose its nonmonotone projection and an extremum as above. The minimum of the finitely many prominences is positive, say $2\rho$. Then for every $\xi>0$ all sufficiently close Hausdorff approximants of curve distance greater than $e$ belong to the union of the two $E(\rho,\xi)$ events. Along the coupled sequence this assertion can be used via countable limits. In detail let $B_R$ denote distance greater than $e$, and $F_R(m,j)$ the union for $r=1/m,\xi=1/j$. Almost surely some integer $m$ satisfies $B_R\subset F_R(m,j)$ pointwise eventually for every $j$. The measurable sets on which this holds increase in $m$ to probability one. At fixed $m,j$ apply bounded convergence to the exceptions on such a set. Take $\limsup_R$, then $j\to\infty$ using (8), and finally $m\to\infty$. The result is $\Pr(B_R)\to0$. This gives convergence in the required curve topology.

A measurable parametrization $g$ for this coupling can be obtained directly by taking the usual capacity parametrization of the SLE path before coupling the indicators, with a deterministic compactification of the time interval. No measurable extension $\pi$ is needed in the countable-limits argument. All peak events are measurable, for instance by compactness of the admissible time-interval choices on a continuous path.
