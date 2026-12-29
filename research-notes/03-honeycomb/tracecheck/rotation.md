# Continuous rotation symmetry of the unrooted polygon measure

Candidate proof conditional on polygon.md, exposed.md, the cited earlier estimates and preprints, and the gate estimates of ../deformation/{gates,width,wall}.md. We include the finite local verification separately (corner.py). This claim is weaker than scale or conformal invariance.

**Claim.** Every subsequential critical honeycomb polygon measure $\mu$ of polygon.md in the plane is invariant under every rotation. We do not assume uniqueness of the subsequential measure or of boundary amplitudes.

We use the triangular mesh $1/R$ and its honeycomb dual, with $\rho=1/\sqrt{2+\sqrt 2}$ per visited honeycomb vertex. Put $Jv=iv$, $s=\sqrt3/2$, and write $n_1,\ldots,n_6$ for the unit normals of a regular hexagon with pure lattice sides.

## 1. Tests and regularized domains

Take distinct points $z_1,\ldots,z_k$ in a compact configuration set off all diagonals, prescribing at least two of them inside and at least one outside the simple polygon. The target function $G$ is the $\mu$-mass of this event. It is finite and continuous by polygon.md. Take a small positive parameter $\epsilon$ and a large outer scale $M$. Delete disjoint hexagons about $z_i$ and restrict to the inside of a much larger hexagon centered at 0. Each hexagon is the intersection of

$$
n_j\cdot(x-z_i)\le t_{ij},\qquad 1\le j\le6 ,
$$

using $i=0,z_0=0$ for the large one. Use the independent offsets $t_{ij}\in(\epsilon,1.05\epsilon)$ on the holes and $t_{0j}\in(M,1.05 M)$ outside. All sides are present with uniform length and corner geometry relative to their scales. The independent small variations in the offsets avoid any simultaneous-derivative convention at adjacent sides. We retain the inside tests even after deletion of the holes.

For the lattice calculation take $z_i$ on the scaled triangular lattice and $t_{ij}$ on $s\mathbb Z/R$; then all the facets follow actual lattice rows. Use the triangles of the intervening region with the honeycomb edges between their centers. Write $Z_R(z,t)$ for the unrooted loop mass with the given inside tests and these restrictions. Let $Z(z,t)$ denote its continuum counterpart in $\mu$. Averages in $z,t$ below use normalized Riemann sums with their usual cell volumes against smooth compactly supported test functions. All estimates up to §5 take $\epsilon,M$ and the compact sets fixed. Every loop under consideration lies in a fixed bounded shell away from zero diameter.

These Riemann sums with $Z_R$ converge to the integrals with $Z$. In fact couple the finite enlarged shell measures as in polygon.md, using continuous outer cutoffs that equal one on the relevant configurations. The positioning parameters can be coupled independently by lattice rounding. Contact without strict penetration is exceptional in the product limit. For the holes this follows by common outward displacement of all offsets, making any contact strictly interior. Use inward displacement for confinement by the external hexagon. For given positions and other parameters there is at most one such critical displacement for each test. Inside indicators are continuous off incidence, and the regularized domain excludes all incidences. These arguments apply also to bounded smooth test multipliers.

## 2. Finite balance and flat-wall force

For each internal edge $e$ of the triangular tiling replace the two incident triangles, for purposes of a local insertion, by a rhombus. Define $T_e$ as the following weighted sum over configurations with a single macroscopic loop obeying the inside constraints. Ordinary loop weights have the additional multiplier

$$
\begin{array}{c|c}
\text{two honeycomb vertices dual to the triangles}&\text{multiplier}\\ \hline
\text{neither used}&0\\
\text{exactly one used}&-\sqrt2\\
\text{successive turns using their shared bond, same signs}&2\\
\text{successive turns using it, opposite signs}&1\\
\text{both used without that bond}&-1-2\sqrt2 .
\end{array}
$$

Add also the alternative $F$ tangle: all four outer edges of those two triangles are used, with the **other** noncrossing pairing of these four ports, weight $\sqrt2\,\rho^2$ inside the rhombus and the ordinary weights elsewhere. Count it only if the resulting system is a single loop with the prescribed inside indicators. This is the derivative insertion of the dilute model, but its local verification below avoids differentiating any vacuum state or any change in loop weight.

For a triangular vertex $v$, in **scaled** coordinates, let

$$
F_v=\sum_{e=[v,w]\text{ internal}} R(w-v)\,T_e.
$$

At each full six-star $F_v=0$. To verify this fix the entire exterior and the linkage of occupied radial ports in the star. The inside indicators are the same in all terms of a fixed linkage, since the containing star misses every marked point. No isolated loop can be incidentally created. A loop inside the star alone is too small to qualify. Thus it suffices to check a local two-coordinate sum separately at all 50 nonempty noncrossing linkages. The exact check in corner.py uses lattice basis rays $1,e^{i\pi/3}$. Label the six cyclic honeycomb bonds $b_j\in\{0,1\}$ and put $l=b_{j-1},r=b_{j+1}$ at $b_j$. The occupied triangle count is $\sum_i\max(b_{i-1},b_i)$. The ordinary multiplier at $j$ is $1+\mathbf1_{l=r}$ if $b_j=1$, otherwise $-\sqrt2(l+r)-lr$. For $l=r=1,b_j=0$ the extra tangle joins the two radial ports to each other and the two other ports to each other. The file groups these terms by linkage and checks zero in both coordinates, discarding configurations with an isolated local cycle. Consequently

$$
\sum_{v\text{ boundary}} F_v=0,\qquad
             \sum_{v\text{ boundary}} Jv\cdot F_v=0 .                   \tag{1}
$$

These follow by antisymmetry of the edge contributions, and in the second identity by $Je\cdot e=0$.

At an open side vertex with three incident triangles in the region, order the triangles from left to right with the region above. Their first and third outer horizontal stubs are vacant. Write $P_{10},P_{01},P_{11}$ for the ordinary polygon sums according to use of the two bonds between successive triangles. There is no $F$ choice. Let $u$ be the unit inward normal of the **allowed region** and $\tau$ the rightward tangent in these coordinates. If $H_v$ is the partition function of one ordinary excursion joining the two vacant boundary ports, with the inside conditions read by closing just outside the wall, then

$$
\begin{split}
  u\cdot F_v &=s\big((2-\sqrt2)(P_{10}+P_{01})+2P_{11}\big)
                         =2s\rho H_v,\\
  \tau\cdot F_v &=(2+\sqrt2)(P_{01}-P_{10})/2.                           \tag{2}
  \end{split}
$$

Indeed an excursion using neither of its inner bonds to the middle triangle is closed locally via this triangle, adding one site. If it uses just one, remove the corresponding end triangle and connect from the middle to the other end triangle, removing a site. Using both gives only a microscopic excursion. Thus $H_v=\rho(P_{10}+P_{01})+\rho^{-1}P_{11}$. All rewiring preserves the macroscopic indicators, and $2\rho^2=2-\sqrt2$. The tangential term telescopes because $P_{01}-P_{10}$ is the difference of the two wall-triangle occupation masses. This works also after taking the scalar product with $Jv$, since $Jv\cdot\tau$ is constant on a straight side.

If we enlarge the allowed region by one band along this side, keeping other supports fixed, then away from its terminal lattice spacings

$$
\rho^3 H_v =
           \text{mass of new loops using precisely the elementary interval at }v.  \tag{3}
$$

That interval consists of the two downward triangles under the ports and the upward triangle between them, exactly three new vertices. No other vertex in the new band may be occupied. Its deletion recovers the open excursion. For a fixed distance of more than a sufficiently large number of spacings from corners the interval is always available, and these events are disjoint in $v$. In particular the **sum** of normal forces on a side is controlled by a constant times one full layer difference, with only boundedly many corner terms still to handle.

## 3. Corners and concentration of layer contacts

Write $A_{ij,R}$ for the mass of loops newly allowed by enlargement of the region by one band at side $j$ of component $i$. With $\sigma_0=1,\ \sigma_i=-1$ for $i>0$,

$$
A_{ij,R}=Z_R(t+\sigma_i s e_{ij}/R)-Z_R(t)\ge0.          \tag{4}
$$

Here and below the dependence on $z$ can be suppressed. The measures $R A_{ij,R}$ have bounded mass against the specified compact parameter sets. This follows by telescoping in the single offset, or by charging each loop of the enlarged shell at most once in that coordinate. The same applies if a bounded number of lattice spacings is used for the enlargement.

We need two more facts about averaged masses. Their proofs use the unrectifiability conclusion of polygon.md.

1. For a specified corner, the integral, multiplied by $R$, of the mass of ordinary loops passing within $C/R$ of the corner and staying out of the forbidden region there to within $C/R$, is $o(1)$. More precisely we require avoidance of the fixed local forbidden wedge except for a $C/R$-thickening of its boundary. No restrictions on contacts with the other sides are needed.
2. In (4), the integral of $R A_{ij,R}$ restricted to a new-layer visit within distance $\delta$ of either side endpoint tends to zero as $R\to\infty$ followed by $\delta\downarrow0$.

For 1, use the two independent adjacent side offsets as coordinates of the corner $q$. In lattice units the grid has bounded local multiplicity, since this is an invertible linear change with fixed coefficients. At an inner-hole corner the forbidden cone has aperture $120^\circ$. At the outer boundary choose a fixed smaller positive cone pointing into the forbidden region. In a fixed small positioning box use coordinates along its bisector and perpendicular to it. For **one fixed curve** any two candidate corner positions in that box obey, in scaled units,

$$
|q_\parallel-q'_\parallel|
                  \le C |q_\perp-q'_\perp|+C/R.                           \tag{5}
$$

Otherwise a point of the path within $C/R$ of the more advanced position would be strictly in the forbidden cone of the other, farther than its permitted thickness. Use a smaller uniform cone for this test if necessary. Thus each transverse bin of width $1/R$ admits only boundedly many candidates. Under a uniform curve convergence coupling, all limits of candidates belong to the cone-exposed set, possibly with a slightly smaller fixed cone. Its transverse projection is compact and null by polygon.md. The number of occupied bins is $o(R)$. There are finitely many positioning boxes and the unconditional bound $O(R)$ by (5); dominated convergence proves 1 in the product of the other parameters. In particular this also works with lattice-rounding errors at any other walls.

For 2, for each fixed other adjacent offset there is at most one position of the moving wall counted by (4) per loop, by monotonicity. In the successive limit of the claim the corner of any such record lies at a cone-exposed point of the limiting loop. Project that compact null-length set onto the other adjacent offset, a linear coordinate of the corner. The fraction of possible other offsets tends to zero. This argument can be applied along any diagonal sequence $\delta\to0$ in the same compact coupling, giving the indicated iterated limit.

At an actual corner all terms of $F_v$ satisfy the bound in 1. This is immediate for ordinary terms. For the $F$ tangle at an inner corner with four successive available triangles, there is only one possible insertion, on the middle bond between the second and third triangles. The two outside bonds must be used. The alternative pairing connects the radial legs of the second and third to each other, and runs a second strand from the first to the fourth. It can be represented by an ordinary path system using the middle bond and detouring from the first to the fourth through the two missing triangles at this corner. Those two triangles are absent from the domain. This is a bounded-cost, bounded-multiplicity operation giving exactly one simple loop with the same macroscopic topology, with at most bounded lattice incursions into the hole. The outer corner has only two triangles and no such term. The same ordinary estimate deals with the end terms of the tangential telescopes and the boundedly many sites not covered by (3). Thus after averaging and multiplying (1) by $R$, these exceptional terms vanish. By positivity and (3), the normal force within distance $\delta$ from a corner also vanishes in the iterated limit of 2.

There is one useful further compactness property of (4). In its $R$-weighted averaged measure, away from corners, the set of contacts with the new band has scaled diameter tending to zero in probability, in the unnormalized sense. Every limiting contact is at a local extremum of the same height in the normal direction, since the path avoids the side locally on its forbidden side. Two distinct such points contradict polygon.md. To justify this use the at-most-one offset count, keeping a contact at distance bounded below from both corners and first excluding the records with any near-corner contacts by 2. The normalized measure of the discrete trajectories and the other parameters is dominated by a fixed constant times the unrestricted finite shell measure and their product grid. Hence every limit has the good curve properties of polygon.md. The same domination and simplicity imply that the contacts occur in a short connected time arc: in the limiting loop all contact times are the same modulo constant parts.

## 4. A single-band ratio

We prove that on either kind of wall the elementary-interval event in (3) has asymptotically a common positive probability among the events (4). The ratio can depend on $R$; exact evaluation is unnecessary. The comparison uses the synchronization argument in wall.md §3. We give the changes for a loop in a region with holes and only **local** support. For a smooth multiplier $f=f(z,t,p)$, evaluated at any new-band contact $p$ on (4), we will show

$$
R\int
 \bigg[\sum_{v\text{ on this side}}\rho^3 H_v f(z,t,v)
                  -c_R A_{ij,R}(f)\bigg]=o(1),\qquad 0<c\le c_R\le1 .    \tag{6}
$$

Here the integral is over the positioning parameters. A contact can be chosen by the leftmost convention below. The sum may omit a bounded number of endpoint vertices.

### Recoding the leftmost interval

Align the new outer edge of the added band horizontally with the region above. Number the upward triangles on this new edge by horizontal positions $j$ in lattice units; denote them by $U_j$. Write $D_{j+1/2}$ for the adjacent downward triangle with its horizontal edge at the old wall. An occupied row interval is a sequence between two D's joined through intervening U's. Away from the ends every visit is in such an interval, since there are no exits below. Translate the leftmost occupied U to index 1. Its neighbors $D_{1/2},D_{3/2}$ are occupied and $U_0$ is vacant. Cut $D_{1/2}$ from $U_1$ and connect it instead to $U_0$; put the two adjacent exterior stubs at 0 and 1. The result is a single simple arc. The weight increases by a factor $\rho$ from the extra site. The initial local condition $C_0$ on this arc is

$$
U_0\to D_{1/2}\to\text{vertically inward},\qquad
  U_1\to D_{3/2},\qquad \text{no other }U_j\text{ of the band with }j<0.
$$

There are no restrictions on distant portions of the arc in another part of the same horizontal line outside this side chart. The inverse operation deletes $U_0$ and reconnects $D_{1/2}$ to $U_1$. With this recoding the event in (3) is the condition $E_0$ of no other occupied U in the band.

For the reference measure take $\mu_T$ of wall.md §3 in the same orientation: two disjoint strict bridges from the same adjacent starts through a whole strip to a common terminal height $h$ summed over $[R,2R]$, with terminal gap as extra weight. Restrict it by $C_0$ on its entire first band. Set

$$
c_R=\mu_T(E_0,C_0)/\mu_T(C_0).
$$

The unrestricted mass is $\sum_h B_h\asymp R^\alpha$ by the adjacent identity used there. Requiring $U_0,U_1$ both to go up-right and then vertically inward and following them by arbitrary strict disjoint bridges from the next adjacent ports gives mass $\rho^4\sum_h B_{h-1}\gtrsim R^\alpha$ in $E_0,C_0$. Thus the bounds in (6) on $c_R$ hold, and all gate probability estimates of wall.md §3 for $\mu_T$ survive the restriction by $C_0$ up to constants. These statements are independent of side direction, by the exact lattice symmetries.

### Isolating the launches

In the averaged $R A_{ij,R}$ measure, after removing contact within a fixed small side margin at both ends, impose the following restrictions at arbitrarily small further loss. Choose a fixed flat chart around the contact within that margin. From both launches require a first hit of depth $bR$ into the domain before leaving this chart. Require the remaining part of the arc between the two first hits to stay outside radius $aR$ about the launches; require every occupied part of the new band to be within this radius. Here $b>0$ can be chosen small and then $0<a\ll b$ sufficiently small.

Indeed, in any compact-limit coupling of §3 each limiting curve has a single contact on this trimmed side. Each adjacent arc makes positive inward progress before leaving the chart: otherwise there would be another contact of the same extremal height. By simplicity the closed remainder after those initial arcs has positive clearance from the contact. This argument permits slack by using depths $2b$ for the exit criterion and $b/2$ for the clearance criterion on limiting curves. All band visits collapse to the point of contact. The domination at the end of §3 proves the asserted small loss by first taking $b$ and then $a$ to zero. The bounded recoding has no effect on these conclusions. The restrictions can be imposed as stated on the discrete recoded path. They are unchanged by any valid rearrangement confined to an $o(R)$ neighborhood of the launches, preserving the initial directions, first hits and outside portions, with all inserted portions staying strictly below depth $bR$.

### Good gates for an opened loop

We need the following pointwise upper bound for a prescribed adjacent launch pair in the preceding compact restrictions. On the two launch portions through their first hits of depth $bR$, call a lower cut clean if crossed exactly once by each portion. Use the same bounded-position gate as in wall.md and ../deformation/gates.md, including the prescribed gap interval. Our goal in the averaged layer measure is that outside arbitrarily small mass, for fixed $\theta,\epsilon_1>0$, at least $\epsilon_1\log_2 R$ dyadic scales between $R^\theta$ and $R^{1-\theta}$ contain such gates. The prefixes through these gates are within horizontal distance $R^{1-\theta/2}$ of the launches. The fixed constants may depend on $b,M$ and the position cutoff. The pointwise estimate will be used up to a smaller initial depth; subsequent returns are controlled in the averaged measure.

Here are the changes in the proof of wall.md §§1–2. The recoded arc runs between two adjacent starts with the same horizontal support at both ends up through the first hits of $bR$. It need not stay globally on that side. Use the forward and backward peeling of exposed.md §2. Both starting supports hold to depth $bR$, so the entire list has spans between $c_b R$ and $C_M R$, with at most two monotone chains and two remaining pieces. There are at least two pieces since the endpoints have the same height. Keep the adjacent turn between the starts and all other ordinary turns. This is a cyclic estimate with one vector closure equation, including the fixed horizontal displacement of the launches. Refine one piece by the fixed outer tree with many interior triples, far from the starts. The atom argument of polygon.md §1 pays $C R^{-2}$ here with **no** translation sum; for the two monotone chains the close-pair argument of direct.md §3a gives a summable factor in their lengths. In the refinement we reserve the two outer ends and the turn between the starts, so all incident first-hit tests near that turn can be retained. As before all noncompact parameters can first be excluded up to an arbitrarily small multiple of $R^{-2}$.

On compact choices the two first leaf spans are at least $c'R$. We can make the gate transfers on the first-hit portions to a fixed depth $T=c'' R$ smaller than these spans and than $bR$. The stopped-law estimate (3) of wall.md applies with the $R^{-13/4}$ normalization there replaced by $R^{-2}$. In detail, the first two stopped strings through the test depth have their iid laws. Their event probability replaces the $R^{-\alpha}$ cost of the adjacent turn. On each first leaf an M-type remainder costs $O(R^\alpha)$ as usual if its remote probe shares no jump with this stop. In case of a common jump apply the same dyadic-birth estimate as in the two paragraphs after (3) of wall.md at the remote turn: the giant is already paid, the remote prefix and opposite worker cost at most $C(1+\log R)^2$ accounting for the missing piece and turn powers. If the two launch leaves would share the remote turn, the interior refinement between them already separates those tests. The one deletion used for closure was strictly inside the refinement and is never in the two initial strings. This gives

$$
C(1+\log R)^C R^{\alpha-2}\,
                 \mathbb P_{\rm iid}(\text{stopped event})             \tag{7}
$$

as the pointwise upper bound. Use the power saving beyond $R^{-\alpha}$ in wall.md §1 for missing bounded gates, with the necessary survival to $T$. The horizontal prefix bound follows there from the ordinary width moments.

Summing the pointwise exceptional bounds over the $O_M(R)$ possible launches and multiplying by $R$ gives the desired small exception in the averaged measure through $T$. To retain these clean levels on the entire first-hit portions to depth $bR$, it suffices to exclude a return to depth $2R^{1-\theta}$ after first reaching $T$ on either portion. In this application use the averaged compactness domination of §3 again. Such a return stays in the chart, hence gives another limiting local extremum at the same height as the contact, with an intervening arc of positive vertical range. This contradicts uniqueness and simplicity. Choose the chart closure strictly inside the open side margin for this argument. Thus these returns have negligible averaged mass. This proves the claimed supply of gates; we need no pointwise estimate for returns in a nonsupporting geometry.

### Comparing the two samples

Use the product of the recoded averaged layer measure just described and an independent normalized reference measure restricted to $C_0$. Translate the common launches together. Exactly as in wall.md §3, take windows of $l$ dyadic scales, blocks of $W$ windows, and count a window jointly occupied if it has a bounded-position gate in each sample. Use **the same position cutoff** in the joint selection, enlarged for both if necessary. There are a positive fraction of blocks with two nonadjacent such windows outside arbitrarily small product mass. Indeed $W$ can be taken large relative to the fraction of good scales of the actual sample, and then $l$ and a position cutoff taken sufficiently large that the reference misses either of any two specified windows with arbitrarily small probability by wall.md (4) and the gate estimate cited there. Condition on the actual sample for this assertion and use Markov's inequality. Both samples have the required prefix width control through the selected gates.

Use the first and last jointly occupied windows of each such block, the first qualifying level in the lower one and last qualifying level in the higher one for each sample. Require all prefixes through the last chosen upper levels to stay inside horizontal distance $R^{1-\theta/3}$, an additional event of negligible lost mass. Delete the two connecting strict bridges between the lower and upper cuts in both samples. With the names fixed above the last block and unordered pairs of records between consecutive blocks, either assignment at each block is possible. In fact each insertion takes place in the common flat chart within $o(R)$ of the launches. In the actual sample both launch portions are clean there. All of the arc beyond their first hits of depth $bR$ is outside the disk of radius $aR$ and cannot interfere. The reference has clean levels for the whole arms. Reconnecting to either assignment uses the same left-to-right order, and the imposed horizontal window can be retained since the cuts have $O(R^{1-\theta})$ locations and the lower corridors fit. Removing or inserting under the band coding preserves $C_0$ and the position of the leftmost occupied U. The modified actual loop still has the same inside indicators, since the changed portions are all in a simply connected neighborhood disjoint from the tested points. The exterior restrictions of §4, the parameter grid, and the value of $f$ at this canonical position stay fixed. Only these intrinsic restrictions are imposed in the switching argument, not the auxiliary decomposition or its compact record bounds.

The selection is invariant by the first- and last-window rule of wall.md. Earlier and later gate statuses outside deleted windows are kept or exchanged together, including the clean-level test since insertions remain between their cuts. The lower and upper chosen levels themselves retain their first and last status. The two-bridge weights for each choice are comparable to the block scale to power $-5/2$, uniformly with the fixed window lengths and position cutoffs, by ordinary atoms and disjoint prescribed-end corridors. Thus conditional on the retained data, the assignments have product weights with probabilities bounded away from 0 and 1. This remains true for different total heights since the reference weight at the far endpoints stays fixed. The difference of the two $E_0$ indicators changes sign with the assignment parity. Its conditional expectation times any invariant bounded test is bounded by an exponentially small factor in the number of selected blocks. As usual one may add independent continuous labels if records coincide. First let $R\to\infty$, then remove the arbitrary mass losses of this comparison. With (3), the prescribed $c_R$ gives (6) away from corners. By §3 it holds up to the ends as well. This completes the single-band comparison.

## 5. Distributional rotation

Take any smooth compact test $g(z)$ off the diagonals. Use smooth product probability densities in the offsets $t$, each supported on the indicated interval, by rescaling fixed smooth densities. Let $\mathbb E_t$ denote these averages, using grid weights in discrete expressions. Put $u_{ij}=-\sigma_i n_j$ for the inward normal of the allowed region. Multiply the torque identity (1) by $R$, average against $g(z)$, and use (2), (3), (6), and the corner bounds. The tangential terms have already telescoped. All walls have the same normalizing factor $2s\rho\,c_R/\rho^3$, bounded away from zero. It follows that

$$
\lim_{R\to\infty}
              \int g(z)\,\mathbb E_t\sum_{i,j}
                           R A_{ij,R}(Jp\cdot u_{ij})\,dz =0 ,          \tag{8}
$$

where $p$ denotes the leftmost contact on the moving side. The notation means the integral against the grid measure in $z$. The error in replacing $Jp$ by $Jz_i$ is controlled by $|p-z_i|\le C b_i$, with $b_i=\epsilon$ for holes and $b_0=M$. For each $i,j$, monotonicity of the one-layer events and the $O(1/b_i)$ density on that offset give

$$
\left| \int g\,\mathbb E_t R A_{ij,R}\big((Jp-Jz_i)\cdot u_{ij}\big)\right|
 \le C\int |g|\,\mathbb E_{t_{\ne ij}}
             \sum_{\gamma\text{ eligible}} \rho^{|\gamma|} .             \tag{9}
$$

Eligible loops are those for which a contact record occurs at some offset in the test range, hence still in the prescribed shell and with the inside indicators. In the discrete bound one uses the volume $s/R$ per offset grid point. A hole contribution in limsup is bounded by the mass of loops with the given diameter lower bound and outer cutoff meeting a ball of radius $C\epsilon$ about $z_i$, by slightly enlarging the ball and box. This tends to zero as $\epsilon\downarrow0$ at fixed $M$, by zero incidence. For the outer contribution, the diameter must be at least $c M$, since a bounded marked point is inside and the curve reaches distance of order $M$. The diameter is also at most $CM$. The curve intersects the segment between an inside and an outside point, in a fixed bounded set. Its mass tends to zero as $M\to\infty$, uniformly in the compact marked configurations, by polygon.md §4. The estimates use the lattice limit before changing $M$.

In the remaining terms of (8) the scalar factor is $Jz_i\cdot u_{ij}=-\sigma_i Jz_i\cdot n_j$, zero for $i=0$. Sum by parts in the independent offsets in (4), passing to the limit by §1. The resulting expression is, in distributional notation,

$$
-s\ \int g(z)\,\mathbb E_t
                         \sum_{i>0,j} (Jz_i\cdot n_j)
                                        \partial_{t_{ij}}Z(z,t)\,dz .
$$

On these domains $Z$ depends on $z_i,t_{ij}$ for each hole only through the six actual supports $t_{ij}+n_j\cdot z_i$. Moving a point inside its excluded hole without moving the walls cannot change its inside indicator. Hence the displayed expression equals

$$
s\int \mathbb E_t Z(z,t)
                        \sum_{i>0} Jz_i\cdot \nabla_{z_i} g(z)\,dz ,
$$

using $\operatorname{div}(Jz_i)=0$. This equality holds distributionally by an affine change of coordinates, without any smoothness of the contact density. Let $\epsilon\downarrow0$ then $M\to\infty$. Point incidence is null, finite configuration tests have the summable outer tail of polygon.md, and (9) vanishes. We conclude

$$
\int G(z)\sum_{i=1}^k
                           Jz_i\cdot \nabla_{z_i}g(z)\,dz=0 .            \tag{10}
$$

Testing with rotated $g$ and integrating the angle proves simultaneous rotation invariance of $G$, first almost everywhere and then everywhere by continuity.

Finally the tests used here determine $\mu$. For all points of a countable dense set record the indicator of lying in the bounded component. Every simple loop has at least two such points inside and at least one outside. Their prescribed finite events cover the space countably by finite-mass sets. On each, every cylinder event of the indicator sequence is determined by the tests above, hence so is the restricted measure. The indicators determine the loop because the closure of the inside points is the closed Jordan region and its boundary is exactly the loop. The reconstruction on compact sets is measurable, for instance by taking the closure of the selected points via distances and taking the boundary using the analogous closure of the complement points. Incidence with the countable set can be discarded. The joint indicator laws for $\mu$ and any rotated copy therefore coincide, proving the claim.
