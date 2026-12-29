# Intrinsic clean-level measures and recovery of marked arches

Candidate proof conditional on polygon.md and its inputs, plus the homogeneous $B_h$ asymptotic in ../deformation/angular.md for the absolute normalization statement. The purpose is to transfer exact microscopic renewals through subsequential convergence of simple polygon measures. A count of levels crossed exactly once is not a continuous function of curves. We will not assume that every continuum single crossing is a limit of microscopic renewals.

Use $s=\sqrt3/2$ for the lattice band height before space is divided by $R$, and $\alpha=3/4$. An upward bridge has a sequence of strict renewal cuts, including both ends in the port convention. A walk from the global minimum of a loop to its global maximum can be treated as a weak bridge with the bounded recodings of polygon.md. A clean level in the original arc is a pure full row cut crossed exactly once by the arc. On the interior heights, these are exactly the renewals of the recoded bridge. Multiplicities at the two extrema will not be used. Heights within arguments about the discrete renewal process are in band counts; in limit measures use physical coordinates.

## 1. Statement

Take a convergent subsequence of the unrooted polygon measures as in polygon.md, with limit $\mu$, and fix one pure vertical. Split each loop at global vertical extrema into two arcs, both viewed upwards. An arbitrary tie rule suffices on the lattice. Neither label is preferred below. On each arc put the height measure

$$
m_R=R^{-\alpha}\sum_{h\text{ clean interior}}
                                      \delta_{s h/R}.
$$

Initially work on compact diameter and position ranges and on height intervals strictly inside the vertical range of the polygon. These height measures converge jointly with the loops to measures $m$ which are intrinsic measurable functions of the limit loop, independent of any subsequence beyond its limiting loop law. They have no atoms. At almost every height in each such measure, the arc meets the line in a single point, and the same convergence holds if these points are marked. The normalization is homogeneously geometric: under a similarity taking one such system of projections to another it transforms with the length factor to the power $\alpha$, when the corresponding loop measures are related by that transformation. Rotation.md therefore gives consistent intrinsic disintegrations at any chosen angle. This statement does not assert dilation invariance of the polygon measure itself.

Two independent marks, one on each arc, recover a product of chord laws at the equal-height diagonal. The statement in §6 uses spatial averaging near two points with common height and takes this averaging width to zero **after** the lattice limit. In particular every $\mu$ here is nonzero.

## 2. A small-retreat estimator

For a path whose endpoint heights are its minimum and maximum, at any intervening height $h$ let

$$
D(h)=\max_{[u_h,v_h]} y-\min_{[u_h,v_h]} y ,
$$

where $u_h,v_h$ are the first and last times at that height and $y$ is the vertical coordinate along the path. Set $D=0$ at a single crossing. Fix a continuous $\phi:[0,\infty)\to[0,1]$ equal to one on $[0,1/2]$ and zero on $[1,\infty)$. In a strict bridge this reward is additive over its irreducibles: each level strictly between two successive renewals has all its visits on that one jump, and a renewal contributes one. Assign each cut to the jump ending there. On a jump $I$ of height $J$, measured from its base, put

$$
Y_d(I)=\sum_{h=1}^J\phi(D(h)/d),\qquad W_d=\mathbb E_\nu Y_d
$$

where $\nu$ is the probability law of one irreducible. Then

$$
W_d\asymp d^{1-\alpha},\qquad
 \mathbb E_\nu[Y_d;\ J> M d]\le C d^{1-\alpha} M^{-c},\quad d\ge1,\ M\ge2.    \tag{1}
$$

The lower bound follows from $Y_d=J$ at $J\le d/2$, the two-sided order $\mathbb P(J\ge t)\asymp t^{-\alpha}$ (or the precise tail below), and the terminal contribution for bounded $d$. The upper bound from $J\le C d$ follows by the same tail.

For the other dyads $r\le J<2r,\ r\gg d$, pad each end of the marked jump by an ordinary strict bridge of height in $[r,2r]$. This multiplies its weight by a factor comparable to $r^{2\alpha}$. In the output each such jump is selected in only boundedly many ways. The charge 1 from its terminal level already costs at most $C r^{-\alpha}$ on this jump dyad. At each **interior** level $h$ of the jump with reward nonzero, its distance to at least one of the preceding and following true renewals is at least $r/2$. Both endpoints of the padded bridge are distant. Since the level is not clean, perform the MC split at $h$: the last minimum after the first visit, and the maximum up to that minimum. Both extrema lie between the first and last visits of $h$; the retreat has height at most $d+O(1)$.

At retreat scale $D=1+\text{span}$ in dyadic notation the three-piece count from direct.md (2), keeping all turns but summing $h$ as well, costs

$$
C r^{2\alpha}D^{1-\alpha}.                   \tag{2}
$$

Indeed the two outer pieces have scale $r$, both turns scale $D$, and there are at most $CD$ possible levels for each placement, including the integer-height and half-edge conventions. For the long gap to the next true renewal, the outer upward bridge starting at the minimum has no renewal from a sufficiently large multiple of $D$ to depth $c_0r$. Any such level is above the preceding maximum and is a single crossing on the full bridge. For a long gap on the other side use the reverse outer bridge starting at the maximum. Recode the end away from the turn as the original free terminal.

The absence of renewals gives a gain $C(D/r)^c$ in (2). Here are details because the first launch carries a tested turn. The relevant outer bridge has only one tested end; use probes at a small fixed fraction of $D$, with bounded-depth conventions. There must be a jump of height $\gtrsim r$ born at depth at most $C D$, crossing the interval without a renewal. If this jump is in the stopped probe it is the bad jump. In the mixed-scale B calculation of CS §1 and ordered.md, an unshared B jump of dyad $\asymp r$ at turn size $D$ costs $C r^{-\alpha}(1+\log(r/D))^C$ in place of $C D^{-\alpha}$. This statement applies whether it is the designated or worker jump. It cannot be shared since the other end is free. If it is later than the stop, the residual occurrence kernel is free. A birth summed through $CD$ costs at most $CD^\alpha$, this jump costs $Cr^{-\alpha}$, and the rest of the occurrence measure costs at most $Cr^\alpha$, already present as baseline. These two alternatives give the required power. The stops at the marked turn can use the original lists of the two first-hit tests; all long-gap restrictions here concern only this leaf or its residual.

Sum (2) times the gain over $D\le C d$, then divide by the padding factor. Including the terminal contribution yields $C d^{1-\alpha}(d/r)^c$ per dyad (decreasing $c$ as needed). Summing proves (1).

## 3. Convergence of the estimator

For a string of iid jumps let $d=\delta R/s$, with $0<\delta<1$ fixed before the lattice limit. On ordinary occurrence strings of height at most $C R$, weighted by $R^{-\alpha}\mathcal R$, we have the following error tending to zero in measure as $R\to\infty$ followed by $\delta\downarrow0$:

$$
R^{-\alpha}\sup_{a\le b}
 \left| W_d^{-1} \sum_{a<h\le b}\phi(D(h)/d)
                   - \#\{h\in(a,b]\text{ clean}\}\right| .             \tag{3}
$$

Here sums are over row levels within the string. The mass of strings of length in jumps greater than $L R^\alpha$ is at most $Ce^{-cL}$, by the chance of a jump above $CR$. On the first $L R^\alpha$ iid jumps, remove $J>M d$ in the reward; their entire scaled cost in expectation, including centering, is $O(L M^{-c})$ by (1). For the rest the variance per jump is at most $M d W_d$, so the squared maximal centered sum, divided by $R^{2\alpha}W_d^2$, has expectation $O(L M(d/R)^\alpha)$ by the martingale maximal inequality. A partial jump costs at most $M d/(R^\alpha W_d)$ or its already charged long-jump contribution. These estimates apply to the simultaneous errors on all earlier strings and include at most two partial jumps for each interval. For the occurrence upper bound one sums these probabilities over at most $L R^\alpha$ choices of length before normalization. Taking $L$ large, then $M$ large, then $\delta$ small proves (3).

## 4. Transfer of the estimator to polygons

Use the shell and box restrictions of polygon.md. Work at vertical range between $cR$ and $C R$, and trim $\kappa R$ levels at either end of each arc, for fixed $\kappa>0$. Up to bounded recodings the clean and reward counts in the trimmed window agree exactly with those of the recoded bridge (shifting their height origins together). For the arc under consideration, refine only the **other** arc to pay closure. By polygon.md §1 we can discard all but compact ranges for its success parameters and scales, at arbitrarily small cost in mass. The retained arc needs no subdivision. Choose its two incident turn tests with good-stop cutoff and any first-hit thresholds smaller than $\kappa R/100$, as well as suitably small for their own turn scale. Against the successful deletion on the other arc the count is now by direct.md (2), with boundedly many pieces and positive, compact relative scales. Here and below the limiting constants on such ranges may depend on the ranges.

On the retained arc the relevant levels belong to at most one free residual of mass bounded by a constant times $R^{-\alpha}\mathcal R$ in the normalized product, and at most two B jumps of height comparable to $R$. In the shared Z case there is one such jump and no residual. The prefixes before B jumps and all G stops lie within the discarded levels. The residual is covered by (3), regardless of the shift of its height. Boundary counts of at most a fixed number of junctions are negligible, as is the direct clean count of the B jumps.

Here are details on the reward on a B jump. Let its dyad be $r\asymp R$. For each tested end, include only levels at least $\kappa R/2$ above the corresponding birth, in inward coordinates; all needed levels satisfy this on the tested side. More precisely impose this trimming on each end whose probe uses this jump as its final B jump, including when a particular counting test is dropped. An untested end needs no trimming. For $a>0$ the tag is that this trimmed reward exceeds $aR^\alpha W_d$. For the fresh-jump measure its mass is $o_\delta(1)r^{-\alpha}$ in the order of limits of (3), by (1). For each of the single and paired tests $F,F_{12}$ on this jump, the bound is still $o_\delta(1)r^{-\alpha}$.

To see this last assertion, use the tag argument of exponential-row.md (5), checking what is preserved in MC Lemma 6.3. In the hairpin output every internal level of the original giant is crossed more than once, so a single irreducible of height between $r$ and $C r$ contains the giant. At a tested end the new pieces protrude by at most the test height plus $O(1)$ into the giant's height interval. We take all such tests smaller than $\kappa R/10$, also for all smaller tests used in induction. At an untested end the exterior continuation simply starts at the end of the giant. Thus at every tagged interior level the first and last visits are unchanged. The enclosing irreducible has total reward at least $a R^\alpha W_d-O(1)$. By (1) the mass of its outputs is $o_\delta(1) r^\alpha$, allowing two ordinary exterior strings of mass $O(r^\alpha)$ each. Untagged second moments in MC give a vanishing relative factor on the one- or two-hairpin first moment by Cauchy–Schwarz. The induction passing to $F,F_{12}$ uses the same fixed trimmed tag on the original giant throughout, even if a side is peeled off or the test height is made smaller. The earlier or other jumps in that proof need no tag. This proves the assertion, including cases with a dropped test. A simultaneous return factor used in ordered.md is combined with this gain by taking the geometric mean of the two bounds within the single bounded test. The return dyad sums are still bounded.

This proves (3) on the trimmed polygon arcs in shell mass, by first fixing the compact ranges above and then removing the discarded mass. Moreover every fixed moment of the clean count divided by $R^\alpha$ on this window is bounded **without** compact parameter restrictions. Indeed mark $k$ distinct clean interior levels in increasing order and cut at them. Relative to the undecomposed arc there are $k$ extra free pieces, no extra turns, and the two pieces still incident to the old turns have spans at least $\kappa R-O(1)$. The intervening free bridges have summed mass at most $C R^\alpha$ each. The two exterior pieces each carry one old turn probe, hence together have the original powers with one additional factor $C_\kappa R^\alpha$. This allows $C_{\kappa,k} R^{k\alpha}$ times the unmarked bound. Closure is again paid by the other arc with the two exterior pieces and all free displacements held in the translation record. In the all-failure term discard a turn if needed and use the same sufficiently large number of triples as in polygon.md. The summable deletion bounds apply unchanged. This proves the factorial moment bound, hence the asserted moment bound. Products on the two arcs are uniformly integrable by Hölder.


## 5. Intrinsic normalization and joint convergence

The renewal tail has an absolute asymptotic. Write $B_j\sim B j^{\alpha-1}$, using ../deformation/angular.md. From the renewal generating function $1/(1-\mathbb E_\nu z^J)$ and the monotone Tauberian theorem,

$$
\mathbb P(J>u)\sim c_\nu u^{-\alpha},\qquad
                  c_\nu=[B\Gamma(\alpha)\Gamma(1-\alpha)]^{-1}.
$$

In the ordinary occupancy measures of §3, the process of partial sums of $sJ/R$, at rate $R^\alpha$ jumps per unit time, converges to a stable subordinator $\sigma_t$ whose Lévy tail at $x$ is $c_\nu s^\alpha x^{-\alpha}$. In this statement choose a terminal time by integrating $dT$ over $T\ge0$, retaining $\sigma_T\le sC$. In fact on any bounded time interval convergence follows by ordinary Poisson convergence of the jumps above fixed size and the expectation bound $O(\eta^{1-\alpha})$ for the discarded heights below $\eta$. For the occupation measure one chooses the number of jumps $\lfloor T R^\alpha\rfloor$, so integrating $dT$ gives the correct weight per string. The terminal height cutoff is a continuity event by strict increase, and the discarded time tail is exponentially small.

Consequently the limiting clean-level measure for such a bridge is the pushforward of $dt$ on $[0,T]$ under $\sigma$, by the preceding approximation or by a.e. convergence in time. It is nonatomic, and has the following pathwise property. Write $S=\operatorname{supp} m$ in an open interval of heights. Then locally in the interval

$$
\lim_{\eta\downarrow0}\eta^\alpha
       \sum_{\substack{G\text{ gap of }S\\ |G|>\eta}}\delta_{\inf G}
                     = c_\nu s^\alpha m .                         \tag{4}
$$

Here gaps are connected components of the complement relative to the interval. Up to boundary components, which make no difference, they are exactly the jumps of the subordinator. The count of jumps above $\eta$ multiplied by $\eta^\alpha$ converges a.s. uniformly in the upper time on bounded time intervals to $c_\nu s^\alpha$ times time. This follows by the Poisson maximal inequality along $\eta=n^{-2/\alpha}$ and interpolation by monotonicity. Push forward by the increasing map of time to height, using the left limits for the gap markers; its countably many discontinuities are negligible for the limiting time measure. This proves (4), simultaneously valid after translating and restricting to any open height interval.

Return to the trimmed polygon measures. Take any subsequential joint limit of the two clean measures and the loop, first on compact height windows away from extrema, using the moment bounds of §4 and a diagonal selection. One may use coordinates relative to the minimum to take these windows, and symmetric random labels to compare the two arcs. Every such limit satisfies nonatomicity and (4) locally. Indeed on the retained compact ranges of §4, up to $O(R^{-\alpha})$ total mass the clean measure of one arc inside this window is the restriction of one shifted residual measure, or zero. The unshifted residual is dominated in marginal, at a fixed constant cost on these ranges, by the scaled ordinary occurrence measure. This domination passes to subsequential limits; include the bounded shift as a separate variable which may depend arbitrarily on the residual. On open subintervals of the retained window the translated measure agrees with the joint limiting measure there, using compactly supported tests and convergence of the shifts. Thus (4) and nonatomicity hold. Discarding an arbitrarily small mass in this argument is harmless: pass separately to the limits of retained and discarded measures, and exhaust the interior by countably many windows. This also handles windows depending continuously on the extrema.

To prove intrinsicness, note that the global extrema and hence the two selected arcs are continuous at the typical limiting curve in polygon.md. Label for example by counterclockwise order of traversal from the minimum. At every height other than a local extremum value or an endpoint value, first and last visits vary continuously under uniform convergence of arcs and convergence of the level. This follows by the strict absence of the level on the earlier compact interval and a crossing to the other side arbitrarily soon after the first visit, with the reverse argument at the last. The exceptional set is countable by taking extrema on rational intervals. Thus at fixed $\delta>0$ the scaled integrals of the continuous proxy below, with the vertical coordinate now in physical units, are limits of the corresponding Riemann sums under curve convergence:

$$
Q_\delta(\gamma,dh)=s^{-\alpha}\delta^{\alpha-1}
                          \phi(D_\gamma(h)/\delta)\,dh .
$$

This assertion uses a.e. convergence with respect to Lebesgue measure, with the level rounded to the nearest row; it does not require the path functional to be continuous at the clean levels. If $w_\delta$ is a subsequential limit of $W_{\delta R/s}/(\delta R/s)^{1-\alpha}$, the normalized estimator in (3) therefore has limit $Q_\delta/w_\delta$.

For any sequence $\delta_k\downarrow0$ take the constants $w_{\delta_k}$ on a further common subsequence. By (1) they are bounded above and bounded away from zero. By (3) and §4, in the chosen joint limit $Q_{\delta_k}/w_{\delta_k}$ approximates $m$ in probability as $k\to\infty$, locally weakly in the interior. This uses first continuous piecewise linear tests, by the interval discrepancy bound and summation by parts, then a countable determining family of such tests. Standard bounded cutoffs in the curve variable and in the height margins suffice for localization. It follows already that $m$ is measurable in the limiting curve. For two limits having the same loop law, couple them by the curve and use the same $\delta_k$. Pass to a subsequence on which the ratios of the two deterministic normalizers have a limit in $(0,\infty)$. The two measured limits are proportional, hence have the same support, and (4) gives equality. This proves joint convergence without the further choices.

The same argument compares limits related by a similarity, when the chosen direction is transformed along with the loops. Using $\lambda\delta_k$ for the transformed loop of spatial scale factor $\lambda$, the proxies transform with factor $\lambda^\alpha$ and pushforward in height. Proportionality and (4) force the same exact rule for $m$; reversing height uses right instead of left gap ends, with the same limit. This comparison also holds on mutually absolutely continuous parts of two laws, by convergence in measure there. Finally a limit of clean levels along converging arcs has some time before which the height is at most that level and after which the height is at least that level. A second visit forces the level to be a local extremum value. Nonatomicity thus implies a single visit for $m$-almost every height. Including the spatial point or time along the arc at those levels in the joint convergence follows by compactness, since every limit of the marked measures projects to $m$ and its mark must lie on the arc at that level.


## 6. The diagonal seam formula

Take $a,b$ distinct on the line $y=0$, and continuous nonnegative unit-mass bumps $g_\epsilon^a,g_\epsilon^b$ supported in their respective radius-$\epsilon$ balls. For example take translates and rescalings of a fixed compactly supported planar bump. Smooth horizontal rectangles $D^\pm$ of large extent, reflected in the baseline, give reference domains. Round the corners well away from a smaller working box and keep a flat bottom (top) through the entire box. Let $P_R^\pm$ denote the critical chord measures with marks approximating $a,b$ on this flat line, multiplied by $R^{5/4}$. Heights are now spatial unless noted. Work along any subsequence with $P_R^\pm\to P^\pm$ and polygon limit $\mu$, which is possible by direct.md and polygon.md. The mass factors in $P_R^\pm$ are included.

For bounded continuous tests $F^\pm$ of paths directed from their first mark to their second, assume they vanish unless the paths stay in the working box and reach respectively $y>r$ and $y<-r$, for some fixed $r>0$. On the limit polygons, integrate a mark $p$ on one of the upward arcs and a mark $q$ on the other, summing over the two assignments. Use the marked spatial clean measures of §5, take $\gamma^+$ to be the subpath from $p$ to $q$ through the global maximum, and $\gamma^-$ the subpath from $p$ to $q$ through the global minimum. Then

$$
\lim_{\epsilon\downarrow0}\int d\mu(\gamma)
  \sum_{\text{assignments}}\iint g_\epsilon^a(p)g_\epsilon^b(q)
  F^+(\gamma^+) F^-(\gamma^-)\,dm_1(p)dm_2(q)
   =s^{-2}P^+(F^+)P^-(F^-).                                      \tag{5}
$$

The marks need no height trimming in this display for $\epsilon<r/4$. The tests localize to a bounded shell and enforce the required margins automatically. For fixed such $\epsilon$ the left integral is a limit of the same expression on the lattice, by §§4–5, including uniform integrability. To evaluate its diagonal, we prove the needed comparison for arbitrary sequences of two ports $p_R\to a,q_R\to b$, whose heights may differ.

### A free arch estimate

An upper free arch from these ports has a highest point, such that each of its two arms from the marks to that point lies strictly above its own mark on centers. It stays in the working box and reaches height $r$. A lower arch is the reflection of this definition. The critical mass of upper arches is $O(R^{-5/4})$, since fixing any witness peak gives two weak bridges joined at a turn, each of height comparable to $R$. Refine one of them for the prescribed displacement as in direct.md §4, costing $R^{-2}$ relative to the $R^\alpha$ alternating-list estimate. Count records for an arbitrary witnessing choice, without any extra factor for the number of occurrences of the peak. The same applies with the specified ordered path direction reversed.

Here are two exceptions of mass $o(R^{-5/4})$. Write $e_R\downarrow0$ for any height tolerance at least the absolute heights of the two marks.

1. An arm rises above fixed $t\in(0,r/4)$ then returns to height $\le 2e_R$ before the selected peak. On this arm split at the last minimum after the first hit of $t$ and the maximum up to that minimum. This creates three weak bridges all of macroscopic height. Refine the **other** arm for the displacement atom, keeping the three new pieces. After compact truncation as in direct.md §4, the difference of the first two spans is constrained to an interval of width $O(e_R R+1)$ by the minimum. At the turn between those two use a probe threshold $c\sqrt{\xi}\,R$ for small fixed $\xi$, keeping others fixed. As in direct.md (8), either both are Z and BB saves $O(\xi^{\alpha/2})$, or a residual gives an interval gain $O(\xi^\alpha)$ when $e_R<\xi$ and $R$ is large, paying at worst $O(\xi^{-\alpha/2})$ for GG. The displacement atom was taken elsewhere, so this is a genuine extra gain. First send $\xi$ down after the lattice limit, then remove the compact truncation.
2. An arm visits height $\le 2e_R$ outside a fixed positive-radius neighborhood of its own mark. Besides case 1 this requires a horizontally macroscopic subarc of vertical span at most $2t$. Apply exponential-row.md (4)–(6) to that arm with closure paid on the other one, after compact truncation.    The arm is untested at its lower end, and tested only at the peak with all G stops and pre-B prefixes far above $t$. Hence its part from the mark before first hitting $t$ is contained in the free residual, possibly followed by a portion of one macroscopic B jump. A horizontal gap bounded below forces such a gap in one of these two parts, with at most a factor of three loss. The normalized $R^{-\alpha}\mathcal R$ residual admits the ordinary free-height thin-subarc estimate, and for a B jump exponential-row.md (4)–(5) gives the same vanishing cost. As in §4 retain half of any simultaneous return gain within a test. Here choose the compact truncation independently of $t$, and send $t$ down after the lattice limit.

The same arguments apply if the definition permits several witnessing peaks and we require that some witnessing choice has an exceptional arm: choose one such record deterministically before the upper bound. In particular apart from these exceptions all arms have their own mark neighborhoods for their visits near the baseline, and any change between highest points cannot pass back near the baseline. This last assertion also follows from case 1 with an arm read from the other end.

### Gluing and taking the limits

For the ports $p_R,q_R$ shift the baseline of $D^+$ and $D^-$ to a common graph constant at the respective port heights on fixed disjoint patches, taking values between them elsewhere. This can be done by smooth interpolation tending uniformly to zero with uniformly bounded slopes. In the box use complementary sets of lattice centers strictly on their own side, assigning any off-patch equality consistently; near each port use the usual full patches. Outside the box take ordinary approximations converging to the respective reference domains. Call these the padded domains. By continuity.md the scaled masses on the tests $F^\pm$ in the two padded domains converge along the chosen subsequence to $P^\pm(F^\pm)$.

Each marked polygon contributing at these ports splits uniquely into upper and lower free arches at its marks. Outside the exceptions just bounded, each belongs to its corresponding padded domain, since an arm can come near the baseline only inside its own patch. The total discarded mass for products is $o(R^{-5/2})$ by the free arch bound. Conversely two ordinary chords in these padded domains, restricted by the tests, join into a simple polygon at the ports. The domains have disjoint center sets in the box. They cannot use any common edge except the designated joining halves, and weights multiply exactly. Apart from $o(R^{-5/4})$ mass in each factor, the upper chord has all visits within $2e_R$ of the baseline before its maximum in the initial patch and after its maximum in the terminal patch; the lower chord has the reverse vertical version. Indeed otherwise take a subsequential uniformly parametrized limit: both marks are distinct, the extremal height is separated from the baseline, and a limiting near-baseline visit on the wrong side of such an extremum contradicts simplicity and boundary avoidance of simple-upgrade.md. Choose $e_R$ here also larger than $1/R$ times a fixed lattice constant. Both marks are therefore clean on their upward arcs, for any choice of global extremum ties. The two marked ports determine just one assignment in the marked polygon sum, with no orientation or rooting multiplier. This proves that the weighted sum for each ordered pair of ports is

$$
R^{-5/2}\big(P^+(F^+)P^-(F^-)+o(1)\big)
$$

in the sequential diagonal limit. The comparison works for signed tests by bounding the absolute errors with the vanishing exceptional masses and supremum norms.

Each port lattice has area per site $s/R^2$. The error bound just proved along **any** sequence tending to the marks implies a uniform error tending to zero as $R\to\infty$ followed by $\epsilon\downarrow0$ on the two bump supports, by the sequential criterion. Thus multiplying by the bump weights and by $R^{-2\alpha}$ from the two clean counts gives (5) since $4-2\alpha-5/2=0$.

In particular $\mu\ne0$. For example take nonnegative continuous tests equal to one on a narrow corridor over a fixed high route and its reflection, with support inside the working box and the height restrictions above. The corridor lower bound in trace.md gives a positive lower bound in each scaled chord sum. More generally use reflection of reference domains and matched lattice approximations (or continuity.md) to identify $P^-$ with the reflection of $P^+$. Against any such nonzero test, (5) then determines $P^+$ itself from the unrooted polygon measure; the positive square root fixes its normalization. Enlarging the working boxes and removing $r\downarrow0$ determines the measures on arbitrary bounded subdomains in the upper half-plane with the two given flat patches and exterior cones, by the boundary-avoidance argument of simple-upgrade.md. In particular any rotation or dilation covariance proved for $\mu$ transfers to these laws with the exact two-mark scaling exponent $5/4$ for the lattice mass. For dilation by $\lambda$, the two normalized bump densities have product scaling $\lambda^{-4}$, and the two intrinsic measures give $\lambda^{2\alpha}$; taking the square root gives $\lambda^{-5/4}$.
