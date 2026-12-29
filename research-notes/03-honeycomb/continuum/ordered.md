# Ordered turns with a scale-independent bound

Working draft. This is a deduction from *Mass and covering exponents for fixed-length honeycomb walks*, September 26, 2026 (hereafter MC), with the specific unverified import listed below. Statements concern unparametrized, critically weighted paths, with no length constraint.

## Input and target

Use the notation of MC §§6 and 8.3. Put $\alpha=3/4$, let $\nu$ be the irreducible bridge probability, $J$ its height, $B_j$ the bridge mass from a fixed starting port to a free port at height $j$, and $\mathcal R$ the renewal occurrence measure. We need $B_j\asymp(1+j)^{\alpha-1}$, $\nu(J\ge r)\le Cr^{-\alpha}$ and the spatial diameter bounds and corridor estimates in MC used for its §6 proof. We use its Theorem 6.2 and specifically the hairpin moment estimates in the proof of MC Lemma 6.3, the conditional worker estimate of Lemma 6.4 and the dyadic decompositions in §6.4. No height atom or derivative estimate is needed.

An alternating chain is a chronological list of weak vertical bridges with alternating orientations. A weak bridge is confined between the heights of its two endpoints. The chain is anchored at the first port, with all heights and all horizontal displacements summed. Adjacent bridges meet at their common turning vertex and are otherwise disjoint in the first portions up to a common line at a small fixed fraction of the smaller span from this vertex. This includes chains cut from a single simple path. Keep fixed the bounded-cost local recoding records of MC §8.3 to convert to strict bridges based at adjacent ports at a turn. In particular, after recoding, the two initial portions up to their first hits of a common line are still disjoint. We use the records in either direction and absorb a constant factor per turn. The same geometry can be seen directly. At a top turn the triangle center has both downward neighbors in the chain, and the upward edge unused locally. Launch one arm at the central port, the other at the adjacent port over its other downward neighbor. If that adjacent top triangle already occurs in the relevant part it must use this very neighbor, and the initial arc is shortened instead. Rotate by $\pi$ for a bottom turn. On scales larger than a fixed constant the two recodings at opposite ends of one piece are separated in height.

For every fixed $c_0>0$, the total critical mass of all such chains of $m$ bridges with spans between $c_0 R$ and $C_0 R$ will be bounded by $C^m R^\alpha$. More precisely, for a choice of one probe threshold $q_e\le c_1R$ at each turn $e$, we establish the following bounds. Probe each incident end to its first renewal at depth at least $q_e$. Call an end good (G) if this stop lies below depth $c_2R$, bad (B) otherwise, where $c_1\ll c_2\ll c_0$. A piece is M if its probes do not overlap in an irreducible, and Z if they share one. At a free end the probe is empty, so an incident piece there is M. A Z piece has two B ends. The estimate has the following factors, apart from $C^m$.

* Each piece contributes $R^\alpha$. An M piece leaves its residual middle bridge kernel $R^{-\alpha} B_j {\bf 1}_{0\le j\le C R}$ in addition to that factor.
* Each turn contributes $R^{-\alpha}$ and a multiplier

$$
\mathrm{GG}:\ (R/q_e)^\alpha,\qquad
  \mathrm{BG}\text{ or }\mathrm{GB}:\ 1,\qquad
  \mathrm{BB}:\ (q_e/R)^\alpha .
\tag{1}
$$

* The residual kernels are available for interval or joint height restrictions, imposed with all nonmiddle data fixed. The resulting bounds must be uniform in those data. In particular one middle height in an arbitrary translated interval of width $w\ge1$ gives the multiplier $C(w/R)^\alpha$.

The argument first allows a loss depending on an unknown return constant. It then bounds that constant by a logarithm of itself at slightly larger scales.

## The return constant and a tagged test

Use integer depths. Rounding them, or the real heights of the finitely many recoding records, only changes the constants. Fix $\delta=1/32$ and an exponent $A>0$ to be chosen large. Define

$$
K_N=1+\sup_{1\le t\le s\le r\le N}
    r^\alpha(r/t)^\delta(s/r)^A
    \nu\{r\le J\le 2r,\ I\text{ returns to depth }\le t
                   \text{ after reaching depth }s\}.
\tag{2}
$$

Include either orientation of the irreducible $I$ in this supremum. The crude bound $K_N\le C N^\delta$ is automatic.

Consider the $F(h,r,0)$ or $F_{12}(h_1,h_2,r)$ test in (17)–(19) of MC, with a distinguished one of the two ends of the giant $I$, including an end without a worker. Put on $I$ the extra condition that from this end it returns to depth at most $c_3 t$ after reaching depth $s$, where $1\le t\le s\le r$ and the test height at this end, if any, is at most $t$. The constant $c_3$ is fixed. With constants of the tests chosen as in MC, the resulting bounds are

$$
F_{\rm tag},\ F_{12,{\rm tag}}
 \ \le C r^{-\alpha}\Theta,\qquad
 \Theta=\min\{1,[K_{C r}(r/s)^A(Ct/r)^\delta]^{1/2}\}.
\tag{3}
$$

The constants here can depend on $A$. At the other end the test height can be any allowed height up to $r$. The same estimate holds for $\nu$ alone by (2).

To prove (3), first repeat MC Lemma 6.3 with the tag imposed on $X_0$ or $X_{12}$. Write $h$ for the test height at the distinguished end if it is tested. The hairpin on this side has a short turn at level $\tau$, a prefix of height at most $h/8$ between this turn and the giant, and an exterior bridge of free height in $[2r,4r]$ beginning at level $\tau+z$ and running outward, $0<z\le h$. Restrict that exterior bridge to have a renewal at a depth from its inner starting port in $[z+2,C_4h]$, with an enlargement of $C_4$ for bounded $h$. This can be done without changing the order of its mass $r^\alpha$.

Here are the details of this restriction. In the independent renewal law the first renewal at or above $z+2$ exceeds $C_4 h$ with probability at most $C C_4^{-\alpha}$ by MC Lemma 6.1 (or the height tail and a sum over births below $z+2$). The number $N_r$ of renewals in $[2r,4r]$ has expectation at least $c r^\alpha$ and second moment at most $Cr^{2\alpha}$. Hence removing the exception costs at most $C C_4^{-\alpha/2}r^\alpha$. The same reasoning is already used for the width restriction in the hairpin construction. Every retained terminal renewal reaches depth $z+2$ for large $r$, so the extra renewal is part of the actual exterior bridge. The level of this cut is strictly below the short turn, including its one-band local modification. Everything later lies above it, including the opposite hairpin if present. It is consequently a singly crossed level of the constructed full bridge. When the tagged end is untested, the exterior continuation there abuts the giant directly at a renewal of the full bridge, so no change is necessary.

The full output bridge contains a single irreducible covering the whole original giant, since no level strictly internal to the giant can be crossed once in the full bridge. The new irreducible starts, from the distinguished side, at depth at most $C_5t$ before the giant. Its height lies between $r$ and $C_6r$. It reaches depth $s$ and subsequently returns to depth at most $C_7t$. Thus (2), a bounded number of height dyads and the ordinary height tail show that the total mass of such output bridges is at most $C r^\alpha\Theta^2$. Indeed, cut at a marked such irreducible. The two exterior strings each have total mass at most $C r^\alpha$, and the marked jump has mass at most $C r^{-\alpha}\Theta^2$. If $C_7t>s$, the trivial bound is sufficient by taking the constant in $\Theta$ large.

The first representation moment in MC Lemma 6.3 retains its lower bound for the restricted input with the same powers, by the preceding positive-fraction argument. For its second moment simply drop the tag and the extra exterior condition and use the untagged second moment bound from that proof. More explicitly the one- and two-hairpin first moments are at least

$$
c X_{\rm tag}\, r^{2\alpha} \prod_i h_i^{1/2}.
$$

The untagged second moments are bounded by $C r^{2\alpha}\prod_i h_i^{1/2+5/4}$ times the untagged $X$ bound $C r^{-\alpha}\prod_i h_i^\alpha$. In the two-hairpin calculation this also uses the bound at $r/2$, with a fixed factor. For one hairpin use the proved estimate for the reduced smaller-scale $X_0$'s in the distant-pair sum of MC Lemma 6.3. Cauchy–Schwarz against the restricted output mass proves

$$
X_{\rm tag}\le C r^{-\alpha}\Theta\prod_i h_i^\alpha.
$$

Only the original giant has been tagged. No tag needs to survive the reconstruction of two competing representations.

For precision about transferring this estimate from $X$ to $F$, repeat the induction in MC §6.4 with $r,s,t$ and the tag fixed. In the one-giant calculation (24), the terms in which the main giant is already born retain a smaller $F_{\rm tag}$ test and no extra factor. The other terms use an untagged $E$ or a test of the worker jump, followed by the **fresh** marked giant weight, now at most $C r^{-\alpha}\Theta$. The regular-history failure estimate uses the same smaller-test envelope with these replacements. The success term uses the tagged $X$ bound above. After division by $r^{-\alpha}\Theta$, the only coefficient of the unknown tagged bound is at most $C L^{-\alpha}+\varepsilon C_L$ in the notation of MC §6.4. The untagged $E,F$ constants are already known. Choose $L$ large and $\varepsilon$ small as there. This closes the one-giant estimate. In the paired induction on $h_1+h_2$, the only terms requiring another paired bound retain a smaller paired test of the very same giant. The alternatives use a fresh tagged jump or a single tagged test on the remaining side, possibly with the distinguished end untested. The jump and tag are each used once. The coefficient of the unknown paired majorant is $C L_2^{-\alpha}+\varepsilon C_{L_2}$ as in the paired recursion of MC. Bounded heights use the tagged jump tail or the tagged single test. This proves (3). Neither induction enlarges the test height on the tagged side.

## Turn costs before closing the bound

Temporarily allow spans in $[c s, C R]$, $1\le s\le R$, $D=R/s$, with the first-hit portion disjoint to a fixed small multiple of $s$. Use $q_e\le c_1 s$, good stops below $c_2 s$, $c_1\ll c_2$, and take $c_2$ sufficiently small relative to the available first-hit depth. We will obtain (1) with a per-piece loss at most

$$
C_A D^{C_*}\,[1+\log K_{C R}]^{C_*},
\tag{4}
$$

where the power $C_*$ is independent of $A$. An increase in the constant $C$ in $K_{CR}$ is harmless and always absolute here.

Fix M/Z and G/B types. In every M piece the unexposed middle costs $R^\alpha$ with the kernel indicated above. A B end has a prefix ending below $q_e$, followed by an irreducible of height comparable to or larger than $s$, at most $CR$. A Z piece therefore uses one and the same jump at both ends. For bookkeeping assign a factor $R^{-\alpha}$ to each B end and $R^\alpha$ to each Z piece. Their product with the M baselines is exactly one $R^{-\alpha}$ per **distinct** bad jump and one $R^\alpha$ per M middle. Each jump can be binned in $O(1+\log D)$ height dyads with natural mass scale at most $CD^\alpha R^{-\alpha}$. The test assignments below take place inside these jump integrals, not as independent estimates on a shared jump.

At GG use MC Theorem 6.2 at a fixed fraction of $q=q_e$, giving $Cq^{-\alpha}$. Indeed both stopped strings lie strictly before the first common hit, and their renewals prevent any later return into the tested region. The two first-hit crosscuts have the required order. Constants cover bounded $q$.

At BG designate the B end. At BB designate the B end with smaller birth depth (up to a dyadic tie), writing $b\le Cq$ for the dyad of one plus the other birth depth. The other end is the worker. Put $u=q$ for a G worker, $u=b$ for a B worker. The worker can supply an ordered test up to a small fixed fraction of $u$. In case B its test ends by its specified birth, because that birth is a renewal. Afterwards its untested prefix to the birth costs at most $C b^\alpha$ by the renewal occurrence bound, uniformly in the worker's stop. In case G the untested continuation costs at most one.

Let $f$ be one plus the birth depth of the designated jump. If necessary use a bounded dyadic tie factor, so $f\le C u$. Fix a depth $s_0=c_4s$ smaller than the available common first-hit depth and smaller than the minimum height of a bad jump. In the designated jump let $M$ be the smallest **absolute** depth from the launch of the designated arm attained after this jump first reaches depth $s_0$ from its birth. Include the endpoint of the jump. Then $M\ge f-1$. Before this first reach the arm has not attained the common first-hit depth, since $q\ll s_0$. Sort $\min(u,1+M)$ in dyads $d$. There is a bounded number of top dyads $d\asymp u$. At all other dyads the jump is tagged by return to relative depth $O(d)$ after reaching $s_0$ in its own coordinates.

Test at height $h=\lfloor c_5d\rfloor$ with $c_5$ small. If the designated birth is at least $h/L_2$, since $f\le C d$ it has only a bounded number of dyads at that $d$. Use an ordinary $E$ test at a sufficiently small fixed fraction of $d$ preceding both births or good stops. The cost $Cd^{-\alpha}$ cancels the $Cd^\alpha$ remaining birth factor of the designated side. Its jump retains its tag for the later integration. Bounded $d$ is covered by the same estimate with the empty test. If the birth is earlier than $h/L_2$, use $F(h,r',0)$ with the designated jump, or $F_{12}$ if that jump is designated at both ends. Here $r'$ is its height dyad. The entire designated prefix is left in this test, so there is no separate sum over its birth depth. The necessary $E(h)$ event holds because all visits to depths below $h$ within this jump are before the common first hit, by the lower bound on $M$. Any later part of the arm stays beyond the terminal renewal of the jump. The worker stop is before its birth or at its good stop. The order follows from the same first-hit crosscut argument. The test height and $O(d)$ tag depth obey (3), enlarging the constant in $t$ if needed. If the other end is not designated, a tag there is still allowed by (3) for a single test.

For clarity, the geometric order used here is the following. In a slab, two disjoint first-hit crosscuts from adjacent ports, with the left/right roles set by the ports, keep both their leftmost and their rightmost abscissas in weak order at each intervening depth. For instance a point of the left arc beyond the rightmost right-arc point would be connected to the right exterior of the right arc by a horizontal ray. Separation forbids this. Retained tested strings agree with the first-hit arcs on all the depths tested, including any visits made during an overshooting irreducible.

A tag at depth dyad $d$ supplies a factor bounded by

$$
\Theta_d=\min\{1,[C_A K_{C R} D^{A+C}(d/R)^\delta]^{1/2}\}.
$$

If one shared jump has tags at both ends, use the smaller of the two gains, which is at most their geometric mean. Thus one may assign $\Theta_d^{1/2}$ to every tagged end even in a paired test. Its sum over dyads $1\le d\le CR$ is bounded by $C_A(1+\log K_{CR}+\log D)$, by splitting at the point where the bound becomes one. There is no logarithm of the lattice resolution. The untagged top dyads cost a bounded factor. At BB the additional worker factor $b^\alpha$ sums to $C q^\alpha$ over its dyads.

These estimates give $C R^{-\alpha}$ at BG and $C R^{-2\alpha}q^\alpha$ at BB after the bookkeeping allocation, up to (4). The turn factors are simultaneous. Indeed first integrate any residual bridges with uniform shifted restrictions. Then integrate the free parts of the worker and ordinary-test strings after their test stops, using the uniform occurrence or probability bounds. Keep each designated early-birth prefix intact in its assigned single or paired test. Every distinct bad jump is now either an untested jump integral, the jump in one $F$ test, or the single jump in one $F_{12}$ test. Worker test strings do not contain their own B jump. Ordinary tests are on disjoint strings. The relative launches are prescribed at each turn, so shifts depending on other shapes do not change the estimates. This is the simultaneous integration of MC §8.3 with the new tag assignment. All powers of $D$ outside the logarithmic summation arise from a bounded number of natural jump mass scales and dyad counts per piece, and do not depend on $A$. In particular (4) holds.

## Closing the return estimate

Consider an irreducible in (2) with $r=R$. It suffices to treat $t\ll s$, taking $A\ge\delta$. Split as in MC Lemma 8.2 at the last minimum $y$ after the first hit of $s$, and a maximum $z$ before this minimum. This gives three weak bridges $A_1,T,A_2$ of heights $z,z-y,J-y$, all between $c s$ and $2R$. Code the turns. Write $aR,bR$ for dyadic scales of $1+y,1+J-z$. Then $aR\le C t$ and, with bounded recoding offsets included,

$$
|m_1-m_T|\le C aR,\qquad |m_2-m_T|\le C bR.
\tag{5}
$$

The first irreducible of $A_1$ has height at least $c aR$ and the last of $A_2$ at least $c bR$. Indeed a renewal below $y-O(1)$, or above $z+O(1)$, would be a renewal of the original irreducible. These two outermost jumps are separated out in counting.

Choose independent turn thresholds

$$
q_1\asymp s a^\beta,\qquad q_2\asymp s b^\beta,\qquad
 \beta=1/12 ,
$$

using a sufficiently small leading constant and rounding to at least 1. Thus $q_i/R$ is at least $c D^{-1}a_i^\beta$ and at most $C a_i^\beta$, with $a_1=a,a_2=b$, $D=R/s$. Bounded $s$ follows directly from (2) with $A\ge\delta$. Use (4) for the three pieces, taking M on an outer piece to mean that the first mandatory outer jump is separate from the turn probe. If the mandatory jump is also the bad turn jump, denote the type by Z. The cost before the height restrictions, turn multipliers and the loss (4) is

$$
R^{3\alpha}(aR)^{-\alpha}(bR)^{-\alpha}R^{-2\alpha}
 =R^{-\alpha}(ab)^{-\alpha}.
\tag{6}
$$

An outer Z piece gains an additional $a_i^\alpha$ up to a power of $D$. Indeed its one jump contributes $R^{-\alpha}$ in place of $R^\alpha(a_iR)^{-\alpha}R^{-\alpha}$. The same gain is available for an outer M piece if its mandatory jump already exceeds a small fixed multiple of $s$. A middle T of type Z has two B ends. These rules follow by the same distinct-jump allocation as above; no jump is charged twice.

We detail the gains from (5), since even a single unsummed dyadic index here would reintroduce a logarithm. A normalized residual kernel $K(j)=R^{-\alpha}B_j{\bf 1}_{0\le j\le CR}$ has mass $O(w^\alpha/R^\alpha)$ in any interval of width $w\ge1$. At $j\ge c s$ it has pointwise bound $CD^{1-\alpha}/R$. For any translates, the sums of products of two, respectively three, such kernels in one height variable are $O(R^{-1})$, respectively $O(R^{-2})$, by Hölder since $3(1-\alpha)<1$. The following case bounds are relative to (6), and omit powers of $D$.

* If T and both outer pieces are M, summing the two allowed differences gives $ab$ from the three kernels.
* If T and $A_1$ are M, $A_2$ is Z, the two kernels give the better of $Ca$ and $Ca^\alpha b^\alpha$. The first bound uses the pair convolution and the second uses the two separate interval restrictions, summing $A_1$ first. Use their geometric mean, and include the Z improvement $b^\alpha$. The other case is symmetric.
* If T is M and both outer pieces are Z, its kernel supplies $\min(a,b)^\alpha\le(ab)^{\alpha/2}$, in addition to both Z improvements.

In these cases with T of type M each turn costs at worst $C D^\alpha a_i^{-\alpha\beta}$. Multiplying by $(ab)^{-\alpha}$ in (6), every exponent of $a,b$ remaining is at least $1/16$. For instance, in the mixed case the smaller exponent is $(1-\alpha)/2-\alpha\beta=1/16$.

If T is Z, fix its height with the nonmiddle data. At each end separately there are four possibilities.

* An outer Z has the $a_i^\alpha$ improvement and a BB turn gives $C a_i^{\alpha\beta}$.
* An outer M with B turn probe gets $C a_i^\alpha$ from its kernel and $C a_i^{\alpha\beta}$ from BB.
* An outer M with G probe and a large mandatory jump gets $C a_i^{2\alpha}$ by combining the jump improvement with its kernel.
* An outer M with G probe and small mandatory jump has residual height at least $c s$, by the span lower bound. Its kernel supplies $C D^{1-\alpha}a_i$.

There is no GG cost. After the $a_i^{-\alpha}$ from (6), each exponent is again at least $1/16=\alpha\beta$.

Summing both dyads now gives the bound

$$
C_A R^{-\alpha}(t/R)^{1/16}
     D^{C_*'}(1+\log K_{C R})^{C_*'}.
$$

Here $C_*'$ is fixed independently of $A$. In obtaining the return gain we have only used (3) through the dyad sum, so the $D^A$ in (3) has contributed $C_A(1+\log D)$, absorbed in the stated bound. Choose $A>C_*'+1$. Equation (2) then yields

$$
K_N\le C_A(1+\log K_{C N})^{C_*'}.
$$

This implies $K_N$ is bounded independently of $N$. Otherwise for some $N$ it exceeds a fixed threshold beyond which this inequality forces $K_{C N}\ge K_N^2$. Iteration contradicts $K_{C^j N}\le C(C^j N)^\delta$. This proves the claimed turn bounds (1) for comparable macroscopic spans, and the scale-uniform return estimate (2).
