# Three disjoint first hits from neighboring launches

Working proof. Inputs are conditional.md, the preprint estimates and turn and trial arguments cited there, tracecheck/exponential-row.md §1 (abbreviated EW), tracecheck/direct.md (D), gates.md §1 and the strip triple identity. No claim is made of conformal invariance.

Use $\alpha=3/4$. Start three independent upward infinite renewal walks at the three consecutive ports $0,1,2$. Write $S_3(R)$ for the probability that their portions through their respective first hits of level $R$ are pairwise disjoint. We claim

$$
S_3(R)\asymp R^{-3\alpha}.                    \tag{1}
$$

The lower bound follows at the end. In the upper bound we prove, with an arbitrarily small $\epsilon>0$,

$$
S_3(R)\le\epsilon S_3(b)+C_\epsilon R^{-3\alpha},
                    \qquad b=\lfloor R/100\rfloor                         \tag{2}
$$

at all sufficiently large $R$. This implies (1) by fixed-ratio iteration.

## 1. Conditional regularity away from the initial segment

Condition one walk on **any** of its first-hit histories to $b$ of positive probability. Equivalently take a normalized history weight $f$ as in conditional.md. Write $X_j$ for the horizontal coordinate at the first hit of height $j$. Two conclusions, uniform in this conditioning, are needed.

1. The curve from first $R/4$ to first $R$, translated by its initial point and divided by $R$, is tight up to reparametrization.
2. Uniformly for $R/3\le j\le R/2$, the probability of $X_j$ in any prescribed interval of length $dR$ tends to zero as $R\to\infty$ followed by $d\downarrow0$.

All fractional levels are rounded to lattice cuts. By conditional.md §4, discard $U_R>MR$ at arbitrarily small cost by taking $M$ large. Append a free ordinary bridge of height in $[R,2R]$ after this stop.


Its mass is at least $c R^\alpha$ and the stop is intrinsic, so upper bounds may count ordinary bridges ending at heights between $2R$ and $(M+2)R$, with weight $f$, and divide by $c R^\alpha$.

### Initial peeling

Fix levels $l_0<l_1<L$, all of order $R$, with their differences of order $R$, $l_0\ge R/10$, $L\le 3R/4$. Starting at the initial bridge, make a trial uniform in $[l_0,l_1]$. Use the last minimum $y$ after first reaching the trial level and a maximum $z$ before $y$, allowing the empty retreat at a single crossing, as in MC Lemma 7.2. If $z\ge L$, peel off the retreat and the final upward piece and repeat on the retained first piece with the **same window** and fresh independent trial. Otherwise stop, retaining all pieces of the final split. At each nonterminal step both peeled spans are at least $L-l_1-O(1)$. Their difference is the drop in the current terminal height, so those differences sum to $O_M(R)$. All splits are on the actual weak bridges, with bounded local recodings made only on the frontier. The procedure stops since the path being split gets shorter. The final marked first piece ends at a height in $[l_0,L)$, before the first hit of $L$, and every subsequent large piece has span comparable to $R$. In the final split the piece going **up** from $y$ has span at least $L-l_1-O(1)$.

The conditional total is bounded by the usual close-pair argument, with the following details. For each given frontier and cut data, the probability of the trials is at most 1 with the additional factor $C D_0/R$ for the final retreat of dyadic scale $D_0$, since that trial lies in the prescribed retreat interval or at its single-crossing cut. This gives summable $C(D_0/R)^{1-\alpha}$ after the two extra turns of a small retreat. The scale of the marked first piece beyond $b$ is always comparable to $R$.

This convention includes the empty retreat, in this and every later trial. If the level is crossed only once, cut at that port, retain an empty intervening bridge with $B_0=1$, and retain no test at the two new turns. The level is fixed by the cut, so its placement probability is $O(1/R)$, also when the trial is inside an ordinary retained piece of fixed macroscopic scale. Treat the two incident subpieces as freely ended there. This extra macroscopic piece costs at most $C R^\alpha$, so the total relative cost is $O(R^{\alpha-1})$, included in the $D_0=1$ bin. Bounded nonempty retreats need only bounded extra constants and no test there either.


For the tail stop peeling at $k$ nonterminal steps, with $k$ fixed before sending $R$ to infinity. Thus no bound on the width of the whole path is needed. The $2k$ peeled pieces are paired and all but $O_M(\sqrt k)$ pairs agree in height within $C_M R/\sqrt k+O(1)$. Use thresholds $q$ equal to a small fraction of the turn scale times $(k+1)^{-1/100}$. By conditional.md all the counting in D §3a applies. If a positive fraction, say a quarter, are M, use at least $k/10$ close pairs with an M and the gain $C_M(k+1)^{-\alpha/2}$ in each of their residual height kernels, paying at worst $(k+1)^{\alpha/100}$ per turn. Otherwise the excess of BB over GG turns is at least $k/2-O(1)$. Including all scales and records costs $C_M^{k+1}$ apart from these gains, the common $R^\alpha$ having been divided out. Thus the tail at $k$ is at most $C_M^{k+1}(k+1)^{-c k}$ in limsup. After bounding $k$, discard very small final retreats by the trial gain just proved. The remaining records are of bounded size and have all scales in fixed macroscopic ranges. In this part take fixed-fraction thresholds. These estimates hold as well for a fixed number of nested such peeling procedures, charging the first excessive count before continuing, with the other already bounded records fixed.

### Tightness of the noninitial pieces

Apply the peeling with $l_0=R/8,l_1=R/7,L=R/5$. The portion of interest is in the pieces following the marked one. We give details on transferring ordinary tightness to those pieces under the conditional bound. Position them by translation, so the absolute location of the end of the marked piece is irrelevant.

Use the stopped strings, separately integrated bad jumps, and possible occurrence middles of the turn estimate. For these bounded records all probe heights are at most $C R$. For any one of the resulting strings of an **unmarked** piece the following use of EW §1 is convenient.


* Jumps of heights at most $\xi R$ have vanishing total diameter divided by $R$, in the sense that the exceptional upper bound at every fixed tolerance tends to zero with $\xi$.
* At a fixed $\xi>0$, the finitely many larger jumps have tight laws as scaled curves in the same upper-bound sense.

To see the first assertion, use the single marked-jump estimates of EW (7)–(8), retaining a single factor $W/J$ for the marked jump instead of its exponential. For a jump dyad $a\le \xi R$, the sum of its marked occurrences at this dyad, relative to the natural mass of the block, is bounded by

$$
C (R/a)^\alpha(1+\log_+(R/a)).
$$

Here and below constants may depend on the compact ranges. In an ordinary $E$ block this uses the actual test height $h$ and its factor $h^{-\alpha}$, so even if $a>h$ the relative bound $C(h/a)^\alpha$ is allowed. In an ordinary occurrence middle or untested continuation it follows from the birth sum and fresh-jump bound. The only modified case is the **worker** of an $F_f$ block, since the special giant charged under $\mu_r$ belongs to the marked piece, whose shape is not being estimated. For this worker the three birth regimes in EW after (7) are unchanged except that the designated factor $r^{-\alpha}$ is replaced everywhere by 1. Indeed, if the designated birth is earlier retain the smaller $F_f$ test of conditional.md §1. If the worker jump is earlier retain the smaller ordinary test with its width insertion, charging $\mu_r$ fresh. For comparable births retain the earlier $E$, both subsequent birth counts and the fresh charges. The count order and ratios of (8) are unchanged. Multiplying by $a/R$ for the diameter and summing gives a vanishing bound. This applies also to vertical diameter. Markov's inequality at any fixed tolerance gives the first assertion.


For the second assertion mark a jump of height in $[\xi R,C R]$ with an event that it has at least $K$ successive disjoint moves of size $\sigma R$. For any fixed $\sigma>0$ this is hereditary up to translation and reversal. Ordinary bridges of comparable scales have small normalized mass of this event as $K\to\infty$, by their known tightness (D and the diameter tail, or continuum/trace.md). Therefore the fresh tagged-jump charge and the tagged single and paired giant tests have the same gain tending to zero by EW (5). In the marked-jump calculation just given, use those tags on the charged jump. Only boundedly many dyads above $\xi R$ occur, so the gain persists. This proves the second assertion. In both assertions if return tags are also imposed take the geometric mean of the exceptional and the original tagged bounds at the block level. The return-dyad sums in the turn proof still converge. One may first impose the diameter event on one of the boundedly many strings separately and only then take this geometric mean. The birth dyads which sum via a positive power still have their original factor, since the bounds were relative to the same block before the return multiplier.

At most $C/\xi$ large jumps occur. If the total diameter of the remaining ones is below $\sigma R/4$, the number of disjoint moves of size $\sigma R$ is controlled by the large jumps' move counts at tolerance $\sigma R/4$ and a bounded number of junctions. This is the tightness criterion of D §6 after translation. It passes to the concatenated noninitial pieces and any subarc. The $O(1)$ recodings at boundedly many turns affect none of the conclusions.

### Anti-concentration of a first hit

Use the same peeling at $L=R/5$. Just after the final retreat the next upward piece starts at $y\le R/7+O(1)$ and has span at least $R/5-R/7-O(1)$. If shorter than $R/8$, it lies wholly before the first hit of $j\ge R/3$.


Otherwise peel inside that upward piece by the same procedure with window $[R/32,R/24]$ and cap $R/16$ relative to $y$. This uses only ordinary pieces and the same summable record bounds. Its initial upward piece lies wholly before the first hit of $j$. In either case we have an ordinary interior macroscopic weak bridge before the tested hit, with all scales in fixed macroscopic ranges at arbitrarily small exception cost.

Use one MC trial split inside that bridge. Discard its small-retreat range as before. At one interior turn use a threshold reduced by a factor $\sqrt{\zeta}$, leaving the other thresholds at their fixed fractions. Two Z-type incident pieces give the BB saving $C\zeta^{\alpha/2}$. Otherwise an M residual of height below $\zeta R$ gives the same net saving after a possible GG loss. Thus except for arbitrarily small cost there is an M residual of height at least $\zeta R$ before the hit. Given all other data and that residual height, the horizontal displacement required for $X_j$ to lie in the prescribed interval belongs to an interval of the same length up to $O(1)$. Indeed the remaining subpath to the hit is translated horizontally and is unchanged. The residual is known to end before the hit, so enforcing that original necessary condition after dropping other restrictions is legitimate. Keep only the stopped-string tests at its two incident turns as in D §4. By the ordinary atom $b_n(x)\le C n^{-5/4}$, summing over $O(R)$ possible heights gives the gain $C_\zeta(d+1/R)$ relative to the $R^\alpha$ middle mass. This proves assertion 2 after successively sending $d$ and the earlier exceptions to zero.


## 2. Three separated jobs near a random level

Condition on the three histories through their first hits of $b$. Even under the event tested there, futures from separate histories remain conditionally independent. Take one common random lattice level $j$ uniform in $[R/3,R/2]$, independent of the walks. With arbitrarily small absolute exception probability under each such triple of histories the following hold for fixed $d>0,\ \eta>0$, chosen in that order.

* The three $X_j$'s differ pairwise by at least $10dR$. This follows by the anti-concentration just proved.
* For each arm the portion between **first** $j-2\eta R$ and **first** $j+2\eta R$ has horizontal diameter less than $dR$. Indeed, by tightness there are boundedly many disjoint moves of that size on each upper portion at arbitrarily small exception cost. Intervals in height which are disjoint give disjoint first-hit time intervals. Thus the proportion of failing $j$'s is at most $C(\eta+R^{-1})$ times that bounded number, by greedy interval selection.

Hereafter use constants small enough for $j-2\eta R>R/4$. For each arm use the stopped-to-ordinary comparison at $U_R$ of §1, and perform the initial peeling with window $[j,j+\eta R/4]$ and cap $L=j+\eta R/2$. The estimates of §1 apply to these fixed compact ratios, regardless of the choice of $j$. Remove the exceptional sets with a large number of pieces or tiny final retreat. The resulting first piece $A$ is upward to a peak $z\in[j,j+\eta R/2]$ up to bounded changes, and the next piece $B$ is downward of span at least $\lambda R$ for a fixed $\lambda>0$. All spans are in compact macroscopic ranges. The two pieces incident to that peak are disjoint from their adjacent recoded launches to a fixed small fraction of $\lambda R$. Also they are disjoint as needed near the tip, by the local construction of MC Lemma 7.2.


Choose $a>0$ much smaller than $\lambda,\eta,d$, such that the near probes of height at most $aR$ stay before a common assured first-hit depth, say $10aR$. All parts of $A$ and $B$ at heights at least $j-\eta R$ lie within $dR+O(1)$ of the abscissa $X_j$, by their occurrence before first $j+2\eta R$. In particular all later constructions confined to the region above $j-\eta R$ and within $2dR$ of each peak avoid the other two retained prefixes. For this use we impose on the original curves the required three-way disjointness through first $R$. The exceptions above were estimated without that last imposition.

## 3. A renewal or a qualified worker at the first turn

The following selection costs arbitrarily little in the normalized conditional mass of §1 at fixed earlier compact parameters. Read $A$ and $B$ from their peak down. Call a stopped string good at a threshold $p$ if its first renewal to depth at least $p$ occurs by depth $aR$. This is the G/B convention of the turn proof with fixed small ratios adjusted to the compact scales. Use $p\ll m\ll aR$ each a fixed multiple of $R$. The alternatives are as follows.

1. $A$ is good at $p$.
2. The worker $B$ has at least $c m^\alpha$ distinct renewals at depths in $[em,2m/5]$ qualified in the sense of MC §6.2 against the whole $A$ near the tip, with fixed $e,\sigma,D$. For the orientation with $B$ to the right, the relative abscissas obey

$$
|x|\le Dm\quad\text{on the worker prefix},\qquad
 x\le Dm\text{ on }A\text{ at depths up to }u+\sigma m,\qquad
 x\le x_B-\sigma m\text{ on }A\text{ at depths }[u,u+\sigma m],
$$

where $u,x_B$ describe the worker endpoint. Take the reflected conditions for the other orientation.


Here is the proof. If $A$ is bad at $p$ it is bad also at $m$. Discard a bad worker at $m$, at relative cost $C(m/R)^\alpha$ by the BB factor of conditional.md. On the remaining BG turn, the bad jump of $A$ starts before $p$, has height at least $aR-p$ and ends beyond depth $aR$. Discard the case it returns within depth $m$ of the peak after reaching relative depth $aR/3$ from its birth. Its cost is $o_{m/R}(1)$ by the tagged BG bound. More explicitly, in the least-return dyads in continuum/ordered.md use the usual tag bound and the bound with this new tag, whose test height is at most $m$, taking the geometric mean. The dyads still sum and the extra factor is $O((m/R)^{\delta/4})$. In the shared case use conditional.md §1 with the same tag. Heights and marked headrooms in these tests lie in fixed macroscopic dyads. The worker's good stop at $m$ ensures all its visits to depths below $m$ precede the common first hits by the disjoint arms. The discard ensures the same fact for $A$, as after that jump all its later points lie deeper. Thus the original crosscuts give the ordered test $E(m)$.

Keep now only $E(p)$ for an integration upper bound. The worker has an independent string through the stop $Q_m$ before the good-stop restriction. This string shares no jump with its other turn, by the size of $a$. Integrate its remainder and the subsequent pieces with their usual turns first, at total cost $C R^\alpha$, canceled by the terminal collar denominator. Indeed the remaining worker piece has macroscopic height, and only its far turn remains.


The remaining envelope integrates $A$ and a worker up to $Q_p$ with mass $O(1)$ independent of $p,m$. For the unshared jump case, the part of $A$ preceding the jump in upward order costs $O(R^\alpha)$ by its initial $U_b$ stop with weight $f$ followed by an occurrence measure. The jump charge $O(R^{-\alpha})$ cancels this factor. With an early birth at the peak end before $p/L$, charge the jump together with its test via $F(p,r,0)$, and in the shared case use $F_f(p,r)$ instead, with no preceding-cost factor. For later births before $p$, use an ordinary $E$ test at $p/(2L)$, then a remaining occurrence prefix of height at most $p$ on the designated side and the fresh jump charge, replacing the latter by $\mu_r$ of mass at most 1 in the shared case. The headroom or jump dyad $r$ is always comparable to $R$.

Within this envelope a worker history through $Q_p$ with sum of $J+W$ at least $m/16$ costs $C(p/m)^\alpha$. Indeed the single marked-jump bounds in §1 for worker jumps of dyad $s$ give the relative charge

$$
C(p/s)^\alpha (1+\log_+(p/s))
$$

with a factor $1+W/J$ inserted. This includes the last possibly overshooting jump. In the later-birth case use the ordinary bound through the smaller test and then the independent charge bound for the untested continuation. For $s\le m$ multiply by $s/m$, and for $s>m$ sum directly.


After exposing this regular worker history and the whole opposite path $A$, the continuation to $Q_m$ is fresh, dropping the good-stop restriction for an upper bound. MC Lemma 6.4 makes the failure of alternative 2 together with $E(m)$ cost at most an arbitrarily small $\delta_2$ before conditioning on $E(m)$. This yields the selection. Choose $\delta_2$ first using the uniform envelope, hence the qualification constants. Choose $p/m$ small enough, then $m/R$ small enough, observing also all geometric margins below. Exceptional bounds are absolute conditional probabilities or, after the collar insertion, normalized conditional masses uniformly in each triple of histories.

## 4. Retained prefixes

Use the preceding exceptional estimates on histories surviving to $b$, giving the first term of (2) by choosing all tolerances sufficiently small. In making the collar comparisons jointly, restrict to $U_R\le MR$ for each walk and append three independent ordinary collars of total mass at least $c R^{3\alpha}$. Count the resulting elementary records with this denominator. A bound for an exceptional arm may retain the first-hit history through $b$ on each other arm and integrate those arms with their collar costs, independently. The separation and short-motion exceptions were already estimated at the probability level. Thus the loss in their combined use is at most an absolute constant factor. In the remaining terms forget the conditioning and count by original weights without $f$.

For a good $A$ in alternative 1, keep its upward prefix to the backward stop at $p$. More precisely, remove the downward-read string from its launch at the peak to its first renewal to depth at least $p$. What remains from the bottom launch is a strict upward bridge ending in $[j-aR-O(1),j+\eta R/2+O(1)]$. For any fixed such retained prefix the deleted parts have total weight $O(1)$.


Indeed append a free downward strict bridge of height in $[R,2R]$ after that removed string. This produces a macroscopic first piece read from its new deep end to the peak, followed by $B$ and the remaining alternating pieces. The first turn still has disjoint arms to depth $p$, a fixed fraction at the new scales. Its appended cut is intrinsically recovered at that stop from the peak. With relative shapes known, translations are fixed by the retained prefix. The ordinary chain bound gives $C R^\alpha$, divided by the appended mass $c R^\alpha$. All original trial weights can be bounded by 1 for the fixed record, with bounded multiplicities because the number of splits is bounded.

In alternative 2 average over the qualified renewals of $B$, bounding the averaging weight by $C m^{-\alpha}$. Retain $A$ and the worker prefix through this selected renewal, disjoint with the qualifications of §3. They are separate strict bridges at neighboring ports at the peak. In fact the worker prefix stays within depths $2m/5$ by strict renewal, where the disjointness and order were established. The discarded suffix of $B$ is again macroscopic. Its integral together with the remaining alternating pieces is bounded by $C R^\alpha$, since all turns thereafter retain their tests. This cancels the averaging weight up to a constant.

We have thus reduced the remaining mass in (2), given $j$, to at most

$$
C R^{-3\alpha} Z ,
$$

where $Z$ is the unnormalized critical mass of the retained triples. Original collars and stops are intrinsic when the deleted parts are specified. We only need an upper bound, so define $Z$ by the following relaxed data, after fixing the three alternatives, orientations and bounded local records, or taking a bounded sum over these possibilities.


Use a grid of horizontal centers of spacing $dR/8$, assigning one center to each arm, pairwise separated by at least $9dR$. Require a retained arm to lie within $3dR/2$ of its own center at every height above $j-\eta R$, including the top ports. The original arms satisfy this by rounding the $X_j$'s. Require the retained arms to be disjoint across the three labels. They were disjoint in the original paths to first $R$, and the only relevant changes are in the separated peak windows. Also retain the individual height and qualification constraints stated above. For each qualified arm put the peak height in a bin of width at most $em/100$, a bounded number of bins. No further inter-arm restrictions are imposed. In particular these data can be combined one arm at a time from different representations of the same disjoint completed triple with the same labels.

## 5. Completing to one common height

Write $g$ for the number of good arms and $l=3-g$ for the number qualified. Complete each arm to a strict bridge ending at common height $T=2R$, using only heights above $j-\eta R$ and windows within $3dR$ of its own center for all additions. Endpoints on the top line are free. The resulting three bridges are disjoint.

For a good arm append a vertical narrow strict bridge of mass at least $c R^{-1/4}$ to the top, by the ordinary corridor bound. For a qualified arm make the MC §6.2 hairpin, described here in the orientation with worker to the right.

* Join the two launches at the peak by the short fixed arch one band above the peak, so the path coming up $A$ goes down the worker.
* At worker depth $u$ append a long arch in the next $\sigma m$ bands below it and to the right of $x_B-\sigma m$, ending at the same depth beyond $D'm$ from the peak for a large fixed $D'>D+10$.


  Use MC Corollary 4.12, whose arch family is contained in a box of diameter $C m$ and has mass between $c m^{-1/4}$ and $C m^{-1/4}$. Increase the displacement constant there by $D$ to get the stated endpoint location. Qualification clears this arch from $A$. The worker lies strictly above its endpoint until that point.
* From the far endpoint append a strict vertical bridge to $T$, in the corridor of horizontal radius $m$ about that endpoint, requiring at least one renewal of this bridge in the interval of depths $[em/5,em/3]$ from the peak. Qualification and height clear this bridge from all preceding portions. Its mass is at least $c R^{-1/4}$. Indeed the first moment of such renewals is at least $c R^{1/2}$, by the order-$R$ possible levels with a narrower corridor for the first part and another for the second, each of mass at least $c R^{-1/4}$. The second moment is at most $C R^{1/2}\sum_{h\le C R} B_h\le C R^{5/4}$, using the two exterior factors and the intervening unrestricted bridge. Apply Cauchy–Schwarz. This is an existence restriction, with **no** renewal marked in the resulting representation.

Reflect as needed. Choose $m/R$ small after the arch family constants, to ensure the prescribed windows. All constants are allowed to depend on these fixed ratios.


For each completed triple let $N$ count representations and write $V$ for the total critical mass of all disjoint triples to $T$. The exact strip triple identity and the disjoint pair estimate (sa7 Proposition 8.1) give $V\le C R^{-3}$. With integrals under this unnormalized measure, the above construction gives

$$
\int N\ \ge\ c Z R^{-g/4-l/2}.
$$

Weights before and after bounded local changes are comparable. We claim

$$
\int N^2\ \le\ C Z R^{g/2}.
$$


Indeed we may count only pairs with the same labels and bins. Each output admits boundedly many labels, even for the unbounded horizontal grid, since the free final endpoint is in its assigned enlarged window. Apply Cauchy–Schwarz over its possible labels. In a pair with the same labels and bins proceed arm by arm.

* For a good arm retain the lower of the two indicated prefixes. The portion between its endpoint and the higher cut is a strict bridge, since both cuts are singly crossed. Its height summed freely up to $C R$ costs $C R^\alpha$. The final extension from the higher cut costs $C R^{-1/4}$. Equal heights force equal cuts. Thus the cost beyond the retained prefix is $O(R^{1/2})$.
* For a qualified arm, read from $T$ down. Use a single absolute level lying at depths in $[em/2,2em/3]$ for every peak in the prescribed bin. Its first visit is on the narrow final bridge, after an earlier renewal there at depth at most $em/3$. Consequently the highest part of the path **after this visit** is the fixed short arch joining the near launches. In fact before hitting that arch the rest of the narrow bridge stays below the indicated renewal, the long arch below the worker height, and the worker below the peak. After the short arch all of $A$ lies below the peak.


  Thus as in MC (20) the two short turns coincide, with bounded local records, giving the same peak and two bounding visits. Retain the input with lesser worker depth $u$. Each candidate depth is met exactly twice on the subpath from the peak to $T$, bounding the corresponding long arch. The two gaps between these depths, one on the worker side and one on the final-bridge side, are strict bridges of the same height. Their summed cost is at most $\sum_{k\le C R} B_k^2\le C R^{1/2}$. The long arch at the greater depth costs $C R^{-1/4}$, and the bridge upward from the lesser depth to $T$ costs $C R^{-1/4}$ again. Equal depths use $B_0=1$. This gives $O(1)$ beyond this arm's retained input.

The three retained inputs form one triple counted by $Z$, by their individual conditions and common disjoint output. Which member of the pair supplied each arm costs a bounded factor. Once the extra relative shapes are given, their positions are fixed by concatenation and the prescribed roots, proving the claimed second moment. Therefore

$$
c Z^2 R^{-g/2-l}\ \le\ V\int N^2\ \le\ C R^{-3} Z R^{g/2}.
$$

Since $g+l=3$, we have $Z\le C$ as required. This completes (2).


## 6. Matching lower bound

The exact strip triple identity in either triple/three-id.md or triple/three-bridges.md gives

$$
V_h:=\sum_{x<y<z}T_h[0,1,2;x,y,z]=D_h[1,1]
$$

in the gap notation of gates.md. To complement the upper bound we have $D_h[1,1]\gtrsim h^{-3}$. Mark an intermediate common renewal level $j\in[h/3,2h/3]$ at gap $u\in[h,2h]$ in a pair from gap 1 to gap 1. By reversal and gates.md (2), its first moment is

$$
\sum_{j,u} D_j[1,u]D_{h-j}[1,u]\asymp h^{-5/2}.
$$

Order two marks and use the same upper bounds for the outer pieces, then sum the intervening disjoint pair mass from any fixed gap to any gap over height increments $k\le h$, bounded by $\sum B_k^2\le C\sqrt h$. This gives second moment at most $C h^{-2}$, proving the claim by Cauchy–Schwarz.

Now sum $V_h$ over $R\le h\le2R$. This counts disjoint triple prefixes to common renewals in that interval under the original three independent renewal laws, with expected count $\gtrsim R^{-2}$. At the first such disjoint mark, the three continuations restart independently. Indeed its occurrence at a specified height is decided on the three prefixes ending there, and each required prefix has exactly its ordinary product weight. The expected number counting that first mark and all further marks is at most $\sum_{k\le R}B_k^3\le C R^{1/4}$ conditionally. Every counted triple satisfies $S_3(R)$, giving its lower bound $c R^{-9/4}$. This completes (1).


## 7. A comparison for any fixed number of arms

For $k\ge1$ and arbitrary fixed launch ports $\mathbf x=(x_1,\ldots,x_k)$ on one line, define $S_k(\mathbf x,R)$ by the same first-hit rule, and $G_k(\mathbf x,H)$ by the free-terminal strict-bridge rule at the common height $H$. There is $c_*>0$ such that uniformly in the launch positions

$$
\begin{aligned}
 G_k(\mathbf x,H)
 &\le C_k H^{-k/4} S_k(\mathbf x,\lfloor c_* H\rfloor),\\
 S_k(\mathbf x,R)
 &\le \epsilon S_k(\mathbf x,\lfloor R/100\rfloor)
             + C_{k,\epsilon} R^{k/4}G_k(\mathbf x,2R).
\end{aligned}
$$

The second inequality holds at all sufficiently large $R$ given $k,\epsilon$. In particular if $G_k(\mathbf x,H)\asymp H^{-\gamma}$ for fixed starts, then $S_k(\mathbf x,R)\asymp R^{-\gamma+k/4}$. No such input for $k>3$ is asserted here. This generalizes the lower comparison even where $\sum_{j\le R}B_j^k$ has borderline or bounded order.

For the first inequality use a single-arm atom argument. Give an ordinary bridge the same normalized first-hit history weight $f$ as in conditional.md at $b=\lfloor c_* H\rfloor$. Its weight at height $H$ summed over endpoints is bounded by $C H^{-1/4}$, and at prescribed displacement by $C H^{-5/4}$. In fact the first bound with free endpoint has a matching lower bound $c H^{-1/4}$ for sufficiently small $c_*$, uniformly over all such marks.


For the upper bounds use the fixed-depth MC Lemma 7.2 trial tree of the whole bridge. Choose depth to give more than 100 disjoint interior triples as in D §4, then choose $c_*$ less than a quarter of the minimal outer leaf scale fraction. The first leaf carries exactly the mark $f$, and conditional.md gives the original turn estimates since its effective scale is comparable to $H$. Use D's first successful parameter $\zeta$ and its selected M residual, retaining the failed-triple tests at the preceding parameter and summing retreat placement factors. A prescribed height of the chosen M residual costs $C_d H^{-1}\zeta^{-2}$, including the possible GG cost. Indeed replace the atom of D (3) by $B_n\le C(\zeta H)^{-1/4}$ at $n\ge\zeta H$, divide by the baseline at scale $\gtrsim_d\zeta^{1/4}H$ and include at worst $\zeta^{-\alpha/4}$. A prescribed vector uses D's original $C_d H^{-2}\zeta^{-2}$ estimate. The convergence of D (7) and the negligible total failure at the final parameter are unchanged, with the original free scale $C_d H^\alpha$. For the free-end lower bound stop at $U_b$. The weighted probability of $U_b>H/2$ is at most $1/2$ for $c_*$ sufficiently small by $U_b\le U_{4b}$ and conditional.md §4. On the complement the remaining occurrence mass $B_{H-U_b}$ is at least $cH^{-1/4}$.

Apply the single-arm upper bound to each prescribed first-hit history through $b$, then sum over surviving histories, proving the first comparison. This same argument gives the additional factor $H^{-1}$ for each terminal whose exact position is specified.


For the second comparison repeat §§1–5 with $k$ arms. All estimates before surgery are single-arm conditional bounds, using only a finite union bound for separation of pairs and bad records. Their normalization is now $R^{-k\alpha}$ and the exception term is as displayed. The same disjoint-window constructions work. The last Cauchy–Schwarz calculation gives $Z\le C R^{g+l}G_k(\mathbf x,2R)$, now with $g+l=k$, proving the claim.
