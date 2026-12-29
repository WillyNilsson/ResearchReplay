# Arbitrary initial history and ordered turns at the remote end

Working notes, conditional on continuum/ordered.md, continuum/simple.md and the inputs there. This is a preparatory step toward a three-arm bound. Let $\alpha=3/4$. Take an infinite upward renewal walk, with law $\mathbf P$, and a nonnegative function $f$ of its trajectory through the **first hit** of height $b\ge1$. Normalize $\mathbf E f=1$. Write $U_b$ for the first renewal height at or above $b$. The first-hit path is determined before or by that renewal. The bounds below are uniform in $b,f$, including conditioning on an individual first-hit history of positive probability. No spatial constraint is placed on that history.

**Claim.** The first term of an alternating list as in continuum/simple.md §1 may carry this weight $f$. If its prescribed height is in $b+[r,2r]$, take its effective scale to be $r$, not the full height. Keep the usual requirement of disjointness to a first-hit depth at the turn equal to a fixed small fraction of the smaller effective scale. Then the estimate (1) of that note holds with absolute constants. Every ordinary piece retains the original M/Z accounting, including residual-kernel restrictions. On the first piece analogous counting holds by stopping from its initial end at $U_b$ and testing from its opposite end by the usual turn probe. An overlap is possible only if that first piece is B at the turn.

## 1. Modified giant measure and test

For a dyad $r$, use the measure $d\mu_r$ of all stopped renewal walks, weighted by $f$, for which $U_b-b\in[r,2r)$. Its mass is at most 1. Read each backward, from its top. Its **first** irreducible has height at least $r$, since the preceding renewal in upward order is strictly below $b$. The measure includes the rest of the walk down to launch. There is only one distinguished end, the top, and any tests on it are made in the orientation down from there.


In the one-giant $F(h,r,0)$ and $X_0(h,r)$ of MC §6 replace the integration in the giant law by this measure, retaining the usual short prefix at the test end and the independent worker. Denote the results by $F_f(h,r),X_f(h,r)$. Require $1\le h\le r$. Introduce the provisional constant

$$
K_N=1+\sup_{b,f,\ 1\le t\le s\le r\le N}
    (r/t)^\delta(s/r)^A
    \mu_r\{\text{after going down }s\text{ from the top, the walk
                   returns within }t\text{ of the top}\},
 \qquad \delta=1/32 .
$$

Here $A>1$ will be chosen later. Certainly $K_N\le1+N^\delta$. We claim

$$
X_f(h,r)\le C h^\alpha,\qquad F_f(h,r)\le C .
$$

Moreover if from that top of the main giant we require such a return with tolerance $C_0 t$, $h\le t\le s\le r$, both bounds admit the multiplier

$$
\Theta=\min\{1,[C_A K_{C r}(r/s)^A(t/r)^\delta]^{1/2}\}.
$$

The coefficient $C_0$ can be any fixed constant.

Apply MC Lemma 6.3, the one-sided hairpin construction, without its final exterior continuation on the far side of the main giant. The far side is already complete with its original launch. Use the same near exterior of height $2r$ to $4r$ with the extra renewal of continuum/ordered.md (3) for the tagged variant. All near modifications stop within $(2/5+\sigma)h$ of the short turn, leaving the first-hit history through $b$ unchanged. Reading from the fixed launch, this constructs ordinary bridges of height between $b+r$ and $b+C r$ with the same $f$. The transverse translation is fixed by that launch. In the following moment estimates weight each output once by $f$, regardless of the number of its representations.


The output mass is $O(r^\alpha)$ by cutting at $U_b$, then summing the remaining occurrence measure to $Cr$. For the tag it is $O(r^\alpha\Theta^2)$. Indeed the original last giant has no internal seams and its birth below $b$ remains a renewal, since all added portions lie above $b$. Thus the output $U_b$ lies no earlier than the old one. The extra exterior renewal in the tagged construction, strictly beyond the short turn and within $C h$ of it, puts the output $U_b$ within $C h$ of the old one. The return transfers to the new stopped path with tolerance $C t$. Sum the boundedly many output overshoot dyads using $K_{Cr}$, followed by an occurrence measure costing $Cr^\alpha$. When $C t\ge s$ the trivial bound suffices.

The first representation moment is at least $cX_f r^\alpha h^{1/2}$, replacing $X_f$ by its tagged version when appropriate. For the untagged second moment use

$$
C X_f r^\alpha h^{1/2+5/4}.
$$

Here are the changes in the proof of MC (20) and its distant-pair sum. In their orientation starting at the new exterior the turn lines still lie within $C r$, so use their $r/50$ bins. On nearby turns the retained construction with smaller worker end includes the entire far portion carrying $f$. The division inside this portion between the main giant and its far prefix is intrinsic by taking $U_b$ from the fixed launch, without any extra cut count. Thus the four gap and arch factors in (20) are unchanged while there is just one exterior factor $r^\alpha$. For distant turn lines, the first visit to the second exterior cut in the common bin is still inside the first giant since that giant spans at least $r$. As in MC the reduced first construction uses an ordinary irreducible of scale $a\in[N_0 h/C,r)$, $N_0$ a fixed sufficiently large number. The second construction includes the entire main giant and all the way to the fixed launch. It alone carries $f$.


After reassembly, given the first short turn, the main-giant junction at its near end is intrinsic as the last renewal from the fixed launch on that subpath at depth at most $h/8$ from the turn **with a preceding gap of at least $r$**. Equivalently read in MC's direction and take the birth of the first jump of size at least $r$ on the portion starting at the short turn. The other end of the giant is its next renewal in this orientation. Hence no unrecorded cut is needed. The bound is

$$
C r^\alpha X_f h^{1/2} h^{\alpha+1/2}
    \sum_{a\ge N_0 h/C}X_0(h,a),
$$

at most the stated second moment by the already established ordinary bound $X_0(h,a)\le C h^\alpha a^{-\alpha}$. In this argument one may always retain any of the bounded local endpoint records of the original construction. For Cauchy–Schwarz all summands have the same single factor $f$ in the underlying output measure.

These moments prove the two $X_f$ bounds, using the untagged result first for the tagged second-moment bound. For $F_f$ repeat (24) of MC §6.4 exactly as for (3) of continuum/ordered.md. The new giant is an arbitrary independent obstacle of mass at most 1, with no width requirement in the conditional worker lemma. It has height at least $r$. Where the giant is retained in a smaller test the same $F_f$ estimate is used. Where it is charged as a fresh obstacle this is a product integral against $\mu_r$, of mass at most 1 or $C\Theta$ for the tag. Smaller ordinary $E$ or reversed worker-jump tests still use their original laws because they end before that birth. Thus after division by 1 or $\Theta$ the only coefficient of the unknown bound is $CL^{-\alpha}+\varepsilon C_L$ as in the one-giant induction there. This proves the claimed $F_f$ estimates.


## 2. Accounting at the remote turn

First allow an extra factor

$$
C_A(1+\log K_{C r})
$$

for the marked initial piece of effective scale $r$. At the remote turn against a neighbor of scale $r'$, use the ordinary probes at scale $u=\min(r,r')$. If its remote probe does not share a jump with the initial $U_b$ stop, that initial stop has mass at most one with the weight $f$, and the free occurrence string between the probes has height at most $2r$. Thus ordinary M accounting works with its normalized $r^{-\alpha}\mathcal R$ middle.

In the shared case, the last jump of the remote probe starts within $q\ll u$ from the tip and covers $b$ from above. Its lower renewal is below $b$. Thus it is B at the remote end. The whole portion up to the remote birth is $\mu_{r''}$ in reversed orientation for one of boundedly many $r''\asymp r$. This is one charged obstacle with natural bound 1, replacing the usual bad jump of scale $r''$. This cost is within the piece-and-B-end budget $C r^\alpha u^{-\alpha}$.

Apply the ordinary tests of continuum/ordered.md at the turn. If the marked obstacle is the designated bad jump, the worker is an ordinary independent string through the needed test, even when it has its own later bad jump. The early-birth test is precisely $F_f$, since the extra remote prefix now lies on the test side of the main giant. A later birth uses the ordinary earlier $E$ test followed by the birth sum and fresh obstacle. If the opposite jump is designated, its worker is only a prefix ending before the marked obstacle, so the latter is charged fresh. These disjoint integrations have exactly the old GG, BG and BB multipliers. The proof with the least return depth uses only visits within the main giant, since the rest of $\mu_{r''}$ lies below $b$. The sum of the return multipliers on this marked end costs

$$
C_A(1+\log K_{Cr}+\log(r/u)).
$$


After absorbing $1+\log(r/u)$ into $(r/u)^\alpha$ this gives the stated preliminary estimate. All other pieces have the variable-scale proof of continuum/simple.md §1 with the already closed **ordinary** return constant. No shared giant needs a paired marked test, since its far part is inside $\mu_{r''}$ and is adjacent to no other turn.

## 3. Closing the uniform bound

For a path in $\mu_r$ with the tagged return, read from its upper endpoint. We may assume $s$ large and $t\ll s$, since the defining expression in $K_N$ is bounded otherwise. Cut at the last minimum depth $y\le t$ after first attaining depth $s$ and a maximum depth $z$ before that minimum. This produces three weak bridges

$$
A_1,\quad T,\quad A_2
$$

of heights $z,\ z-y,\ U_b-y$. Here depths are measured from above so the signs of the bridges alternate. In particular $z\ge s$ and the first two spans are comparable. The **whole** third piece, read upwards, is charged by the marked estimate of §2. Its effective scale is comparable to $r$, and it carries exactly the old first-hit history through $b$. There is no need to specify a cut at the birth of the giant on that arm, since on the original entire path the birth is determined by the renewal decomposition. The first jump of $A_1$ from above has height at least $y-O(1)$. A strictly interior singly crossed line below depth $y-O(1)$ would still be singly crossed on the original whole path, contrary to its initial giant from above. Bounded recodings leave these requirements unchanged up to constants.

Write $Z$ for the dyad of $z$, and $aZ$ for the dyad of $1+y$, with $aZ\lesssim t$. Allow $Z\gg r$, as a path may make a deep downward excursion when $b$ is large. Use $q_1\asymp Z a^{1/12}$ and $q_2\asymp\min(Z,r)$ at the two turns, with small leading constants.


At bounded $aZ$ the mandatory jump charge is bounded, so one can either keep that jump or use a free initial end. The baseline, prior to the closeness constraint $|\operatorname{ht} A_1-\operatorname{ht} T|\le C a Z$, is at most

$$
C_A (1+\log K_{C r})\,Z^{2\alpha} r^\alpha Z^{-\alpha}
       \min(Z,r)^{-\alpha}(a Z)^{-\alpha}
 \lesssim C_A(1+\log K_{C r})\,(r/s)^\alpha a^{-\alpha}.
$$

The remaining bookkeeping is the one-sided version of continuum/ordered.md (5)–(6). On $A_1$ call the piece Z-type when the mandatory jump itself is the remote B jump. Then gain $a^\alpha$ since the two charges were for one jump. The same gain holds for a separate mandatory jump whose own height exceeds a sufficiently small fixed multiple of $Z$.

* If $T,A_1$ are M, their two residual height kernels give $C a$ by the pair convolution $\ell^2$ estimate. The GG loss is at worst $C a^{-\alpha/12}$.
* If $T$ is M and $A_1$ is Z-type, use a single residual interval gain $C a^\alpha$ and the $A_1$ gain. There is no GG loss.
* If $T$ is Z-type it has B at the first turn. For a Z-type $A_1$ combine its own gain and the BB saving $C a^{\alpha/12}$. For an M with B use its interval gain $C a^\alpha$ and that BB saving. For an M with G and a large mandatory jump combine its interval and large-jump gains. For an M with G and small mandatory jump its residual has height at least $c Z$ and thus the interval gain is $C a$.


After including $a^{-\alpha}$, the saving is at least $a^{1/16}$ in each case. The dyads $aZ\le Ct$ therefore sum to $C(t/Z)^{1/16}$, and then all $Z\gtrsim s$ sum to $C(t/s)^{1/16}$, **without an upper bound on $b$**. In particular

$$
K_N\le C_A(1+\log K_{C N})
$$

for fixed $A\ge2$, since $(r/s)^{\alpha-A}(r/t)^\delta(t/s)^{1/16}$ is bounded. Iteration against the a priori polynomial bound gives $\sup_N K_N<\infty$, as in continuum/ordered.md. This proves the claim of the note.

## 4. Overshoot after conditioning

We will also use the following uniformly in the initial history:

$$
\mathbf E[f\,\mathbf 1\{U_H\ge M H\}]\le C M^{-\delta},\qquad H\ge 4b,\ M\ge 1 .
$$

It suffices to treat the dyad $U_H\in[r,2r)$ with $r\ge100 H$. Append an ordinary independent bridge of height in $[r,2r]$, of total mass at least $c r^\alpha$. The stop $U_H$ is intrinsic. All output spans are between $2r$ and $4r$, and there is no renewal in $[H,r)$.

Use a uniform level trial inside $[2H,3H]$, keeping the usual last minimum $y$ after first crossing the line and maximum $z$ before $y$, allowing the empty retreat for a single crossing. This splits the path into the marked initial bridge to height $z$, a retreat of dyadic scale $D$ with span $z-y$, then an ordinary upward bridge to the terminal height. Write $Z$ for the dyad of $z$. If $Z\ll r$, the last bridge contains a jump of size $\gtrsim r$ born within $C Z$ of its own start. Indeed every renewal of that piece above $z+O(1)$ persists in the whole bridge.


This saves $C (Z/r)^{\alpha/2}$ relative to ordinary last-piece accounting, also trivially valid for $Z\asymp r$. If the jump is after its end probe, its birth sum is at most $C Z^\alpha$ after that stop, its tail $Cr^{-\alpha}$, and the rest costs $Cr^\alpha$. If it belongs to the probe it is the B jump itself. Use its $r^{-\alpha}$ cost in place of $D^{-\alpha}$ with the usual multiplier $C(1+\log(r/D))$, since the neighboring turn is at scale $D$ up to constants. This also supplies the saving. Bounded-scale turns need no test.

The baseline from §2 divided by the collar cost is $C (Z/D)^\alpha$, in addition to the saving. For $Z\asymp H$ each small retreat has trial cost $C D/H$, so use fixed-fraction probes and sum these dyads. If $Z\gg H$ then $D\asymp Z$. Use $q_1\asymp \sqrt{HZ}$ at the first turn and a fixed-fraction second probe. For BB the first turn saves $C(H/Z)^{\alpha/2}$. Otherwise an M at that turn must have residual height restricted to an interval of length $C H$, because the first two spans differ by at most $3H+O(1)$. This yields the same gain after a possible GG loss. The marked initial M uses the residual kernel between its two disjoint stopped strings. Thus the bound at $Z$ is at most $C (Z/r)^{\alpha/2}(H/Z)^{\alpha/2}$, and summing $Z,r$ gives the claim.

The appended collar does not require the terminal scale to be known from the original history. It is appended only after sorting by the dyad of the intrinsic stop.


## 5. Conventions at the marked end

For the unmodified strict bridge in the claim a bounded effective scale presents no problem. For other applications, when recoding a weak bridge at its far extremum, use only instances with enough headroom to leave the first-hit history through $b$ unchanged, in particular whenever the headroom tends to infinity. In the proof of §3 bounded $s$ is excluded trivially and the recoded $A_2$ has headroom at least $r-t-O(1)$. In §4 bounded $H$ can be handled by the same trial with a fixed sufficiently large multiple of $H$ in place of its $2H,3H$ thresholds and enlarged fixed constants.

On a marked M, write the resulting **recoded strict bridge** as successive irreducibles. Take the intrinsic first stop $U_b$ in upward order and the intrinsic first stop to the chosen threshold from the opposite end. If disjoint in jumps, the weight factors on these two strings and an intervening occurrence string, possibly empty. Each stopped string has the unrestricted stopped law before the total-height and avoidance requirements. In an upper bound one retains the end tests but may drop all other constraints except the specified residual height or displacement tests. In the shared case, writing the lengths in bands measured from top, the far prefix before the common jump has height less than the turn threshold and the remaining portion has law $\mu_{r''}$ after grouping the headroom into dyads. The only possible change to the original marks by recoding is at the far end, outside the protected first-hit history.
