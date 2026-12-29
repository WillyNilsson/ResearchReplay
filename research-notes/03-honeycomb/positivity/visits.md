# A near-boundary visit estimate and one complex row

Working draft, 29 December 2026. All deductions here use the cited finite-bridge inputs as hypotheses, including unverified preprint estimates. In particular this is not a scaling-limit assertion. The aim is a volume-independent estimate for a single row at a fixed multiple of $n^{-3/4}$ from $B=1$.

Write $\alpha=3/4,\ p=1-\alpha=1/4,\ \rho=(2\cos(\pi/8))^{-1}$, and $\eta=2\cos(3\pi/8)$. The strip, ports and heights follow MC (*Mass and covering exponents for fixed-length honeycomb walks*, sa3). PC denotes *Critical honeycomb chords with prescribed boundary endpoints* (sa1), and RT denotes *Radial transfer estimates and polygon length laws for honeycomb walks* (sa0). I use PC Propositions 2.1, 2.2, 3.1 and the straight-corridor version of its proof, RT §12 including (12.6) and Theorem 12.2, and the sharp ordered tests of MC §6 together with the turning and tagging deductions of ../continuum/ordered.md, ../continuum/simple.md, ../tracecheck/direct.md and ../tracecheck/simple-upgrade.md. Costs denoted $C,c$ are independent of scale. All estimates tolerate bounded changes of the height and port conventions.

In the half-plane above a straight pure wall take a random rightward arch $\gamma$ from a fixed port, with probability $\eta\rho^{|\gamma|}$ on each. For $t\ge1$ let $N_t$ count the intervals of a fixed grid of spacing $t$ on the base whose vertical columns meet $\gamma$ below height $t$. Height in band units or in Euclidean units changes only constants. The main auxiliary claim is

$$
\Pr\{N_t\ge m\}\le Ct^{-p}\exp(-c\sqrt m),\qquad m\ge C. \tag{1}
$$

Local choices of tie conventions and uniform horizontal grid shifts are immaterial.

## 1. Turning bounds used here

For chronological alternating weak bridges with one endpoint fixed, let $r_i$ be dyadic scales of their spans plus one. At each turn $e$ between two pieces of scales $r_i,r_{i+1}$ choose $1\le s_e\le\min(r_i,r_{i+1})$ and $q_e\le c_1 s_e$. Use MC recoding into adjacent ports and first-hit disjointness up to $c_3s_e$. Rounded zero depths are handled by omitting the probe if needed. A probe stops at the first renewal at depth at least $q_e$, is good (G) if below $c_2 s_e$, bad (B) otherwise, with $c_1\ll c_2\ll c_3$. On a piece, the two end probes have disjoint strings (M, possibly with common terminal cut), or share exactly one irreducible jump (Z). Both ends of Z are B. At a free endpoint no probe is made. Apart from $C^l$ for $l$ pieces, the bound is

$$
\prod_i r_i^\alpha
 \prod_e s_e^{-\alpha}(s_e/q_e)^{\alpha(1_{GG}-1_{BB})}. \tag{2}
$$

Each M leaves its middle as a normalized renewal kernel $r_i^{-\alpha}\mathcal R$ up to height $C r_i$ for joint constraints, with $\mathcal R(j,x)=b_j(x)$ the bridge displacement mass and $b_0(0)=1$. These restrictions are integrated uniformly in the remaining data. In particular a height interval of width $w\ge1$ in any location gains $C(w/r_i)^\alpha$, since $B_j=\sum_x b_j(x)\le C(1+j)^{-p}$.

Here we will use a slight strengthening of (2). For every Z piece incident to a given turn of scale $s_e$, keep the factor

$$
(s_e/r_i)^{\alpha-\epsilon} \tag{3}
$$

for any fixed $\epsilon>0$. One may keep such a factor at both ends. To check this, in the mixed-scale proof use exactly $s_e$ as disjointness and probe scale, even if it is smaller than the minimum of the two piece scales. At a B end with jump dyad $j\gtrsim s_e$, the budget for the jump is $j^{-\alpha}$ instead of $s_e^{-\alpha}$. In Z, $j\asymp r_i$, and the piece baseline $r_i^\alpha$ times two such budgets accounts for the single common jump exactly to within a constant. For B ends of M the different jumps use separate budgets. The sums over birth scales in the proof of (1) of ordered.md cost at most $C(1+\log(j/s_e))^C$ per B end since its $K_{Cj}$ is bounded. Indeed the only ratio entering the return tag is $j/s_e$. The worker prefix sum at BB gives $C q_e^\alpha$ as there. This yields the basic turn factor with extra $(s_e/j)^\alpha$ up to that logarithm at each B end. Sum the geometric scales in M and retain (3) in Z.

For later use the following tagging rule holds for a single comparable-scale turn $s_e\asymp R$. If its B jump is required to contain an arbitrary prescribed translation-invariant subarc event, one that survives including the full jump in a larger bridge, and free-height bridge mass on scales comparable to $R$ satisfies $C R^\alpha u$ for that event, with $0<u\le1$, one may gain $C u^{c_0}$ in (2) for some absolute $c_0>0$. In fact for the jump measure append two independent ordinary bridges of heights in $[R,2R]$, total mass $\gtrsim R^{2\alpha}$, so there are at most $C$ choices for the marked irreducible of height comparable to $R$ in the result. For F tests repeat the tag argument of (3) in ordered.md, with no restriction on the extra outer renewals. The hairpin output includes the entire marked giant (the arms are exterior attachments), so its free-height bridge mass has the same gain $u$. Cauchy–Schwarz against the unchanged second moment gives $u^{1/2}$ in the tagged hairpin estimate. The induction retaining the same tagged giant at smaller test heights, or fresh tagged jump integral, carries this through to F just as for area tags in §3 of simple-upgrade.md. At a birth dyad also needing a return tag take the geometric mean of the two estimates. This loses a fixed power in each but retains geometric summability over return depths at comparable scale. We only need one B jump in one turn, so no additional dependency with other tests is used.

## 2. Deep valleys

Let $A$ be an absolute large constant. Intersect the time interval of $\gamma$ with the region of heights below $A t$, and keep those components reaching heights at most $t$. There is an initial and a final one, possibly coincident. Denote their number by $k+1$. I claim

$$
\Pr\{k\ge h\}\le C t^{-p}e^{-c h}\qquad(h\ge1). \tag{4}
$$

Take a minimum in each component, with initial and final endpoints used, and a maximum between each consecutive pair of such minima. These form a chronological alternating chain of actual weak bridges. Indeed interstitial terrain outside the retained components is above $t$, and each selected maximum is at height at least $A t$, outside their interiors.

At peak $i$ let $R_i\ge A t/2$ be its dyadic scale, so both incident arms are comparable to $R_i$. Take peak turns at scale $c R_i$, valley turns at scale $t$, with all probe thresholds small fixed fractions. Formula (2), before residual and Z gains, costs

$$
C^k t^\alpha\prod_{i=1}^k(R_i/t)^\alpha .
$$

Bounded recoding changes can be fixed in the finite records. The difference of the two bridge heights at each peak belongs to a length $Ct$ interval and the sum of those signed differences is prescribed exactly by the endpoint constraint and those records. At any peak with both arms M the gain is $Ct/R_i$, since the two normalized kernels have cross-correlation bounded by $C/R_i$ uniformly in the required height difference. This follows by Cauchy–Schwarz and $\sum_{j\le CR}(1+j)^{-2p}\le C R^{1-2p}$. At a peak with only one M, gain $C(t/R_i)^\alpha$ by that middle, and at every Z gain $C(t/R_i)^{\alpha-\epsilon}$ by (3) at its valley end. Take $\epsilon=1/8$. The first and last arms are necessarily M, including the case of one peak.

Gain a further factor $C/t$ by imposing the exact global height difference. If there is a peak with two M pieces, sum it last with height difference fixed, replacing $Ct/R_i$ by $C/R_i$. Otherwise the first and last peaks each have just one M. Sum these two remaining heights together. Their shifted windows have size $Ct$, and the sum or difference is prescribed. Cauchy–Schwarz on the windows costs

$$
C (R_1 R_k)^{-\alpha} t^{1-2p}
 = (C/t) (t/R_1)^\alpha(t/R_k)^\alpha .
$$

Thus at fixed scales the mass is at most $C^k t^{-p}\prod(t/R_i)^p$, using $2\alpha-2\epsilon\ge1$. Taking $A$ large makes the geometric sum over peak scales exponentially summable in $k$. This proves (4).


## 3. Exponentially thin subarcs of bridges

Use a pure normal $N$ at angle $\pi/3$ to the vertical. An oblique bridge is one with that choice of height. Let $\mathcal E(T,W)$, $T\ge1,\ W\ge C$, be the event of containing a subarc with vertical range at most $T$ but horizontal range at least $WT$. It survives concatenation. For oblique bridges rooted at the origin and terminal summed over heights $[R,2R]$, I claim the mass bound

$$
C R^\alpha (1+R/T)^C e^{-cW}. \tag{5}
$$

The exponents in the polynomial factor need not be small. The proof uses a single descent through scales, and then the confinement of one entire weak bridge. All scales below are in oblique height units except the original $T$.

A witnessing subarc has oblique range at least $c W T$. Between times attaining its two extrema choose one marked time at the midpoint height. A weak bridge containing that time and of span less than $c W T/3$ is wholly contained in the subarc, since it cannot reach either extremum. We may choose one witness and one such time deterministically without counting them in any representation.

**One descent.** Start with the original bridge. For a current span $S>c WT/4$, if the largest reverse swing is at least $S/100$, split there into three weak bridges as in §4 of trace.md. More explicitly, on an up piece choose a largest drop from an earlier peak to a later valley, taking the successive pieces up, down and up, and reverse signs on a down piece. Every child has span at least $S/100$. Otherwise average a cut uniformly over the levels between $S/3$ and $2S/3$, omitting those within $S/20$ of the marked height. Use the cut rule of MC Lemma 7.2. The resulting retreat has span at most $S/100$, and cannot contain the marked time because its entire height interval is within $S/100+O(1)$ of the trial level. Its dyad $d$ costs $C d/S$ in trial weight, including when empty. The outer pieces have spans between $S/4$ and $3S/4$. Retain only the child containing the marked time for the next step. Ties at turns can be resolved deterministically. All unused siblings remain leaves. Stop at or below $cWT/4$. The selected final piece has span comparable to $WT$, by the factor-100 bound. This procedure terminates since a proper split removes at least one edge from the selected piece. Thresholds here and below are assumed above fixed rounding constants, taking $W$ large.

For clarity, the following is a detailed cost bound for the descent, to be used with the final piece subsequently subdivided. At step $j$, let $S_j$ be the current span. Write $a,d',b$ for the actual three child spans in order. Then $S_j=a-d'+b$ and $d'\le a,b\le S_j$. If the selected child has span at least $(1-\delta)S_j$, the two unused sibling spans differ by at most $\delta S_j$, including when the middle child continues. Here $\delta>0$ is a small **fixed** constant. All but $O_\delta(1+\log(R/T))$ steps satisfy this condition because the selected span never increases and is at least a constant multiple of $WT$. Call these the regular steps. Each regular step contributes two comparable leaves with the stated difference restriction.

The baselines in (2), exclusive of probe multipliers, cost at most $C^l R^\alpha$ for $l$ leaves, multiplied by one $(S_j/d)^\alpha$ for each trial retreat of small dyad $d$. Indeed replacing a single parent of scale $S$ by children with outer scales comparable to $S$ changes each of its two external minimum scales by at most a fixed factor. The product of its child baselines and its two internal turn factors differs from its original baseline by $O((S/d)^\alpha)$ for a middle child of scale $d$, with $d\asymp S$ at a regular split. This local calculation can be performed on the formal product of scales, and (2) is applied just once to the final leaf chain. Small retreat dyads thus have factor $C(d/S)^{1-\alpha}$ after their placement cost, geometrically summable. The dyadic parent and non-small child choices cost $C$ per step. The actual level intervals used for a trial are determined by the reconstructed pieces. For any one representation and any prescribed split tree, averaging the random choices costs at most the product of those placement factors. The existence of the initial marked time does not require summing its location.

The descent leaves excluding the selected final piece form at most two contiguous blocks. Use $q_e=c_1\delta^{1/16}s_e$ at turns between regular-step leaves in these blocks, and default $q_e=c_1s_e$ elsewhere, with $s_e$ the minimum incident scale. We can assume the regular scales large enough for the variable probes. Let there be $j$ regular steps and $b$ other steps. If at least $j/2$ of the $2j$ regular leaves are M, at least $j/4$ disjoint close sibling pairs contain an M. In each such pair fix the other height and use an M residual to impose the translated interval of width $C\delta S_i$, costing $C\delta^\alpha$. For all possible GG losses the multiplier is at most $\delta^{-2j\alpha/16}$. Otherwise among consecutive regular leaves the excess of BB over GG is at least $j-O(1+b)$. This follows by assigning $+1/2$ to each B end and $-1/2$ to each G end on these turns. Every Z contributes two B ends except for missing turns at block boundaries. Hence in either case there is a factor $\delta^{c_0 j-C(1+b)}$ with absolute $c_0>0$. All recording choices cost only $C^{1+j+b}$ before this gain, with $C$ independent of $\delta$. Choose $\delta$ so small that the regular-step count is summable. Since $b\le C_\delta(1+\log(R/T))$, this leaves a polynomial in $1+R/T$. Only interior turns of the two outer blocks and their own residuals were used.

**Confinement of the selected piece.** It remains to pay an exponential factor using this weak bridge, of span $\asymp WT$ and vertical range at most $T$. Set $L=K T$ with a large fixed $K$, and first assume $W$ much larger than $K$. Split at every largest reverse swing of size at least $L$, recursively, until no leaf has such a swing. All resulting leaves have span at least $L$. For each remaining leaf longer in span than $8L$, average cuts on successive height intervals
$[3L,4L],[7L,8L],\ldots$, stopping when the upper end would be closer than $2L$ to the final height, with signs reversed on downward leaves. At each cut use MC Lemma 7.2. The retreat lies within $L$ of its cut level and is of span at most $L$. Cut in chronological order on the remaining forward piece. Subsequent cuts are in that piece since the previous maximum cannot have reached their levels. Thus the final chronological chain has ordinary pieces of scale comparable to $L$, from $L$ up to $C L$, with isolated retreats of dyad $d\le C L$ at the trial cuts and placement factor $Cd/L$. Empty retreats use the bounded-size convention. There are at least $c W/K$ ordinary pieces by total span.

For this final block one needs only its leaf list and designations of the trial retreats, not the shape or spans of internal large-swing nodes. Its two exterior turns have default probes. The change to either outside minimum scale caused by shrinking the incident final piece to comparable with $L$ costs at most $C(1+R/T)^\alpha$. The product of all internal baselines and turn factors costs $C^l L^\alpha$ for $l$ pieces, apart from $(L/d)^\alpha$ per trial retreat. Comparing with the original selected piece therefore costs no additional powers of the lattice resolution. The probability of the trial cuts contributes the stated factors, since for fixed pieces each such cut lies in its own retreat interval and the cut window had length $L$. Thus each trial retreat has net $(d/L)^{1-\alpha}$ up to constants. The large-swing split tree is at worst an ordered ternary tree, with $C^l$ choices. The sequential trials require only a record of the cuts and the dyads of the leaves.

Each M residual at scale $D$ in this block costs at most $C\min(1,(T/D)^\alpha)$. Indeed its vertical displacement must be $O(T)$, which at each oblique height $h$ permits $O(T)$ lateral offsets. The mass up to height $T$ is $O(T^\alpha)$, and above it the bound $b_h(x)\le C h^{-5/4}$ gives $\sum_{h>T} CT h^{-5/4}\le C T^\alpha$. These estimates are uniform in all end data.

Call a retreat tiny if $d<K^{-1/4}L$. Use $q_e=c_1 K^{-1/1000}s_e$ at all internal turns not incident to a tiny retreat and default probes elsewhere. If at least $l/10$ pieces are tiny, their summed dyadic factors each cost $C K^{-(1-\alpha)/4}$. Otherwise if at least $l/10$ pieces are non-tiny M, the residual gains just shown give $C K^{-3\alpha/4}$ apiece. In either case these gains more than compensate the possible $K^{l\alpha/1000}$ from GG turns. In the remaining case at least $4l/5$ pieces are Z, giving an excess of at least $l/3-O(1)$ BB turns over GG on the variable turns after deleting the at most $l/5$ turns touching tiny retreats. This gives another fixed-power gain per piece. The summation over the other retreat dyads is bounded by an absolute constant per retreat, and all record costs are $C^l$ independently of $K$. Taking $K$ large proves an upper bound $C\exp(-c W)$ after summing the final block. Increasing the constant covers the bounded range of smaller $W$. Combined with the descent this proves (5).


## 4. Changing direction and returning to arches

The same bound (5) holds for a vertical bridge ensemble, including $R<T$. To see this, restrict diameter to a dyadic bin of scale $U\gtrsim R$ and enlarge $U$ by a fixed safety factor. At the lower and upper endpoints attach two outward paths to oblique cuts, in directions $-N,N$ respectively, each at a distance in $[10U,12U]$ from its own endpoint. Sum over those distances. PC Proposition 2.1(iii), with tolerance small, gives a cost bounded above and below by constants times $U^\alpha$ for each cutter. The lower connector is below the horizontal starting line and the upper connector above the horizontal terminal line. Both stay strictly inside the oblique supports except at the prescribed oblique exits. Thus the concatenation is simple and a strict oblique bridge of height comparable to $U$. Translate it to one fixed starting port. The subarc event survives.

Each representation of the output is specified by the pair of original vertical levels: they are singly crossed, and the original starting slot fixes the translation. Two representations have at most four ordered vertical levels, each a singly crossed seam of the output. Between consecutive seams the differences are strict vertical bridges with free heights up to $C U$. Exterior to the first and last seams are ordinary allowed connectors from the representations using these seams, of total free-height cost $O(U^\alpha)$ each. One can anchor any one of the relative shapes and concatenate without a translation factor. Dropping all other constraints, the second moment of the multiplicity is therefore at most $C U^{5\alpha}$, including coincident seams. The first moment is at least $cU^{2\alpha}$ times the vertical input mass. By (5) and Cauchy–Schwarz the latter mass with the tag is at most

$$
C U^\alpha (1+U/T)^C e^{-cW}.
$$

It is also at most $CR^\alpha(U/R)^{-p}$ by the diameter estimate in PC Proposition 2.1(i). Taking a small fixed power of the former bound and the complementary power of the latter one makes the sum over $U\gtrsim R$ geometrically convergent. This proves (5) for vertical free-height bridges, with changed constants, and hence up to height $C R$ by summing dyadic heights.

For a half-plane arch let $\mathcal E_0(T,W)$ mean that some subarc stays at heights at most $T$ and has horizontal range at least $W T$. I claim

$$
\Pr\{\mathcal E_0(T,W)\}\le C T^{-p}e^{-cW}. \tag{6}
$$

First consider maximum height at most $C_0T$ for any sufficiently large fixed $C_0$. Use MC Lemma 4.1's localization argument in a strip of height $\lceil C_0 T\rceil+O(1)$. Truncate to a parallelogram with oblique sides separated by a small fixed multiple $M\asymp WT$ in the $N$ projection. Average over central bottom sources, numbering $\asymp M$. The event necessarily loses a portion of the path in this cut, so its mass is bounded by a constant times the averaged pair of side exit masses. Reverse from a side exit. To reach the central bottom portion this path must reach every oblique depth in $[c_1M,c_2 M]$ from its side, for some fixed $0<c_1<c_2$. By the same convex cut comparison, at each such depth its mass is bounded by a constant times the oblique bridge mass reaching that depth within the vertical strip. Average over $\asymp M$ such depths. These bridges have vertical range $O(T)$ and horizontal range $\gtrsim WT$. Bound their free-height measure by (5) to obtain at most $C M^{-p}(1+W)^C e^{-c W}$ per side port. There are $O(T)$ side ports and $\asymp M$ bottom sources in the average, proving the desired contribution. Constants absorb bounded $W$.

Now take the maximum height in a dyadic scale $R\ge C_0 T/2$. Split there into two weak bridges, recoded with neighboring launches from their common maximum, and terminal cuts on the bottom side. Use the single peak turn at scale $c R$ with default probe thresholds. Before requiring the equal heights their joint mass is $C R^\alpha$ by (2). Both arms are M, having free ends at the lower wall. The two residual normalized height kernels supply the factor $C/R$ for exact matching as in §2. The tag must lie on one arm. It cannot meet either its G probe or its prefix before a B jump, since those portions lie above $T$. The bounded peak recodings do not change the low subarc. Thus either a B jump or the residual middle contains a thin subarc with at least half the required horizontal range.

For the B jump use the tagging rule of §1 with $u=\min(1,C(1+R/T)^C e^{-cW})$ by (5) in the vertical direction. For a tagged M middle the normalized height kernel $k(j)$ has $\ell^1$ mass at most $C u$ by (5), and $\ell^3$ norm at most $C R^{-2/3}$ by the ordinary bound $C R^{-\alpha}(1+j)^{-p}$. Interpolation gives $\ell^2$ norm at most $C R^{-1/2}u^{1/4}$. Against the other middle this keeps the $C/R$ factor while saving $u^{1/4}$. The tagged bridge mass in this height scale is consequently

$$
C R^{-p}\min(1,C(1+R/T)^C e^{-cW})^{c_0}.
$$

Decrease $c_0>0$ enough that the dyadic sum in $R/T$ converges. This proves (6).

Finally, on $k+1<\sqrt m/4$ and failure of $\mathcal E_0(At,\sqrt m/(4A))$, each retained component in §2 has projection width at most $t\sqrt m/4$. It therefore meets at most $2+\sqrt m/4$ grid intervals. For $m$ sufficiently large this precludes $N_t\ge m$. Bounds (4) and (6) prove (1).


## 5. Exponential moments of potential collisions

Fix $n$ wall sites $1,\ldots,n$. For a rightward arch $\gamma$ starting at $i$ and finishing at $j\le n$, let

$$
V(\gamma)=\sum_{x\ne i,\,1\le x\le n}
 \Pr\{\xi_x\text{ intersects }\gamma,\ \text{the two base intervals have disjoint interiors}\},
$$

where the independent arch $\xi_x$ has the normalized half-plane law. Set $V=0$ when $j>n$. Shared endpoints may count as collisions. For each fixed $\lambda>0$ the crucial bound is

$$
\sup_i\mathbb E[\exp(\lambda n^{-\alpha}V)-1]\le C_\lambda n^{-p}. \tag{7}
$$

First $\mathbb EV\le C n^{1-2p}$ by RT (12.6). For each endpoint gap $j-i$ the simultaneous unnormalized mass with intervals strictly to the right costs $C(j-i)^{-2p}$, and likewise to the left by reflection and reversal. Sum over gaps $\le n$; the shared-endpoint terms have bounded total cost.

For any arch, possibly with an endpoint outside the interval under consideration, the mass of hitting it from $x$ is at most $C(1+\operatorname{dist}(x,\gamma))^{-p}$ by the diameter bound. Here the last sum may ignore the disjoint-interval condition. Group $x$ by dyadic distances $t\le n$, treating larger distances by $C n^\alpha$ for the sum, and using $t=1$ for bounded distances. At a given dyad the number of such sites is bounded by $Ct N_{Ct}$, with a fixed enlargement of the grid and its neighbor intervals. Thus

$$
V\le C_0 n^\alpha + C\sum_{t\le n} t^\alpha M_t,\qquad
 M_t=\min\{n/t,(N_{Ct}-C_1)_+\}
$$

for a sufficiently large fixed $C_1$ and dyadic $t$, increasing constants to account for the cap and neighbors. By (1),
$\Pr(M_t\ge j)\le C t^{-p}e^{-c\sqrt j}$ for $j\ge1$, and $\Pr(M_t>0)\le Ct^{-p}$.

Write $X=C\sum_{t\le n}(t/n)^\alpha M_t$. In Jensen's inequality take probabilities proportional to $(t/n)^{1/8}$, whose sum before normalization is comparable to one. For $a=\alpha-1/8=5/8$ and $M_t\le n/t$ we have $(t/n)^a M_t\le M_t^{1-a}$, with $1-a<1/2$. Hence for every fixed $\mu>0$

$$
\mathbb E[\exp(\mu(t/n)^a M_t)-1]
 \le C_\mu(t/n)^a t^{-p}.
$$

Indeed use $e^x-1\le x e^x$ and the tail above. Jensen's inequality yields $\mathbb E(e^{\lambda X}-1)\le C_\lambda n^{-p}$ since $\alpha>p$. Apply this to $n^{-\alpha}V\le\min(C_0,n^{-\alpha}V)+X$. The expectation for the bounded first term uses $\mathbb EV$, and the excess costs at most $e^{\lambda C_0}\mathbb E(e^{\lambda X}-1)$. This proves (7). For the less restrictive sum of hitting probabilities, with no endpoint or base-interval condition, the same argument gives the uniform bound $C_\lambda$ without the gain $n^{-p}$.

## 6. The row estimate

Let $D$ be a domain inside the upper half-plane with the straight segment of $n$ exterior ports on its base. Assume that the unnormalized exit costs

$$
w_i=\Pr\{\xi_i\not\subset D\}
$$

for independently sampled rightward half-plane arches (in the normalized probability convention) satisfy
$\sum_i w_i\le C_D n^\alpha$. For example this holds with a uniform constant for a domain containing the portions of the half-plane within distance $c\min(i,n+1-i)$ of the $i$-th port for every $i$, by the diameter estimate. We may instead impose the required endpoint bound $j\le n$ separately, with the same conclusion.

Attach to this segment a single row of rhombi with vacant outer wall and a chord from one side entrance of the row to the other. Write $Z(B)$ for its critical partition function with sa10 (6) row weights, $B=(a-c)/(a+C)$ in the notation of sa10. In the base-only honeycomb portion of the domain all vertices have the regular weight $\rho$. Arches in the base must occupy ordered strictly disjoint closed intervals of the ports, by the consecutive-pairing argument of sa10 after (34). An unused site contributes $B$. An arch using sites $i$ through $j$ in place of straight traversal contributes $AU=\eta(1-B)B$ for the two row turns, with no weight at intervening empty boxes. Therefore the following multiaffine version of $Z$ specializes to the row partition function: assign $1-\delta_i$ at each unused site, $\eta\delta_i$ at each arch start $i$, and $1-\delta_j$ at its endpoint $j$. There is no factor at a strict interior site of a covered interval. Require the arches to be mutually vertex-disjoint. Take $\delta_i=1-B$ for the physical row.

For every fixed $\lambda$, I claim the sum of absolute monomial terms in this expansion, evaluated at $|\delta_i|\le \lambda n^{-\alpha}$, is at most a constant $C_{\lambda,C_D}$ independent of $n$ and $D$. The version putting the factor $1-\delta_i$ at the next unused site instead, namely a recursion with whole jump weight $\eta\delta_i$ consuming sites $i$ through $j$, has the same bound. In that version the endpoint must precede the next active index strictly.

For a monomial on $S=\{i_1<\cdots<i_m\}$, take independent normalized rightward arches from these sites. Call each allowed if it remains in $D$ and ends no later than the next marked index (no later than $n$ for the last). Form the conflict graph on allowed indices by putting an edge for an intersection, including shared endpoints. The coefficient is

$$
(-1)^m\mathbb E\sum_{J\ \mathrm{independent}}(-1)^{|J|}.
$$

Indeed each index in $J$ supplies a positive start factor. Every other index must be unoccupied or an arch endpoint to supply its negative factor, exactly the allowed-interval rule. In the recursion version use strict inequality and the same proof. The sum vanishes if there is any isolated allowed vertex, by canceling the two choices at that vertex. Its absolute value is at most $2^m$.

Thus it suffices to sum with activity $z=2\lambda n^{-\alpha}$ over graphs in which every vertex either is forbidden or belongs to a nontrivial conflict component. Choose an inclusion-minimal edge cover of the allowed graph. Its components are stars with at least one leaf, since an edge between vertices both of degree at least two could be deleted. Include either possible choice of center in a pair. This is a covering bound, so we may count every such partition into stars and forbidden singletons. A forbidden singleton can be charged either $w_i$ for the failure in $D$, or $C d^{-p}$ if the next marked index lies $d$ steps away and the arch is too long. For the last singleton use the sentinel $n+1$, increasing constants. All these probabilities concern different sampled arches.

Fix the $k$ sites belonging to stars or charged to $w_i$. Sum the remaining gap-charged sites in each interval of length $l$ ending at one of these sites or at the sentinel. Their contribution is at most

$$
\sum_{m\ge0}(C z)^m
 \sum_{d_1,\ldots,d_m\ge1,\;\sum d_i\le l}\prod d_i^{-p}
 \le \sum_{m\ge0}\frac{(C z\Gamma(\alpha)l^\alpha)^m}{\Gamma(1+m\alpha)}
 \le \exp(C_\lambda(l/n)^\alpha).
$$

The middle step integrates on consecutive unit boxes under the simplex, and the last uses convergence for bounded argument and value one at zero. The product over the $k+1$ intervals is at most $\exp(C_\lambda(1+k)^{1-\alpha})\le C'_\lambda 2^k$.

Now drop all constraints between distinct stars and $w_i$-sites, keeping endpoint eligibility $j\le n$ at a center and disjoint interiors of the base intervals on each star edge. Conditional on the center, different leaves are independent after this dropping. Summing unordered distinct leaves is bounded by the exponential series without a constant term, with argument $2z V$. Finally summing unordered stars and marked $w_i$-sites gives at most

$$
C'_\lambda \exp\left(2z\sum_i w_i+
  2z\sum_i\mathbb E\left[e^{2z V(\xi_i)}-1\right]\right).
$$

By (7) this is bounded uniformly in $n$, proving the claim. With an additional independent random obstacle that is a single half-plane arch, one may charge its hit probabilities in $w_i$ too and then average, using the last observation in §5. No assertion here provides a bound for arbitrary interior rapidity insertions or for fixed $|1-B|$ on a complex angular sector.
