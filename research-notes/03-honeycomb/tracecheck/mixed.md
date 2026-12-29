# Positive mixed second differences on a supporting wall

Working proof. This is a finite identity for the critical honeycomb model, with the half-plane version justified using the path estimates cited below. Unlike a same-start second derivative its main configurations are two nested arches with adjacent pairs of starts and ends, and a nonnegative exterior capacity. No scaling limit is asserted here.

## 1. Statement

Let $D$ be a convex triangular domain with horizontal supporting bottom side, indexed counterclockwise. Use the critical honeycomb port weights $\rho^{|\gamma|}$ per occupied vertex. Write $h(a,b)$ for the chord mass and $Z(ab;cd;\dots)$ for the sum of products on pairwise disjoint chords with the indicated endpoints. Take $x<i<j<y$ on this side with $x,i$ consecutive and $j,y$ consecutive. The index cut of the boundary order is the gap right before $x$. Write $c>y$ for the entire rest of the boundary up to that cut.

Use

$$
\lambda=\pi/8,\quad p=e^{i\lambda},\quad z=p^3,\quad q=p^2,\quad
                       \eta=2\cos(3\lambda).
$$

For a complex number $u$ write $u=zL(u)+\bar z R(u)$ with real $L,R$. Thus $L(u)=\Re(u)/(2\cos3\lambda)+\Im(u)/(2\sin3\lambda)$, with a minus for $R$. For a port $c$, let $w_c=p^{\theta_c}$ where $\theta_c$ is the lifted counterclockwise angle of its outward normal relative to the bottom normal, in units $\pi/3$, starting with zero. Put

$$
l_c=L(\bar z w_c),\qquad r_c=R(\bar z w_c).
$$

In this convex geometry both are nonnegative and $l_c/r_c$ is nondecreasing (also allowing infinity). All ports from $x$ to $y$ have $r=1,l=0$.


For a path $\delta:x\to y$ let $D_\delta$ be its exterior, meaning the side adjoining the boundary arc from $y$ around to $x$. Put $h_\delta(c,d)$ equal to the chord mass on that side avoiding $\delta$, extended by zero to any endpoint in $[x,y]$, and write

$$
\Delta_\delta(c,d)=h(c,d)-h_\delta(c,d)\ge0 .
$$

We use the exterior capacity

$$
\begin{split}
 C(\delta)={}&\sqrt2\sum_{c>y,\ d\in[x,y]}r_c h(c,d)\\
 &+\sum_{y<d<c}
    [(\sqrt2-1)r_c r_d+\sqrt2 r_d l_c-r_c l_d]\Delta_\delta(c,d)\ge0.       \tag{1}
 \end{split}
$$

Here is the identity:

$$
\begin{split}
 h(i,j)-h(x,j)-h(i,y)+h(x,y)
  ={}&\eta\sum_{\delta:x\to y,\ \gamma:i\to j}^{\rm disjoint}
       \rho^{|\delta|+|\gamma|}\big(1+\eta C(\delta)\big)\\
   &+\eta^2\sum_{y<d<c} r_c l_d Z(xc;ij;yd).                          \tag{2}
 \end{split}
$$

In particular this difference is nonnegative. For the upper half-plane $h(i,j)=A(j-i)$ and the left side is $A(n)-2A(n+1)+A(n+2)$, $n=j-i$. In (1) the first sum uses only the ports to the right of $y$, since for $c<x$ the coefficients are $r_c=0,l_c=1$ (the same baseline with a lift of six). For the second sum each opposite-ray pair $c<x,\ d>y$ has coefficient $\sqrt2$, and each pair to the right of $y$ coefficient $\sqrt2-1$. The left-left terms vanish. The last line of (2) vanishes entirely.


## 2. Two adjacent-root identities

Use the single-root and three-root identities (12.5) of *Radial transfer estimates and polygon length laws for honeycomb walks*, sa0, §12.2. The single-root one is

$$
\sum_{d\ne a}w_d z^{\operatorname{sgn}(a-d)}h(a,d)=w_a.
$$

At ordered roots $a<b<c$ put $S_a=w_a h(b,c)-\sum_{d\ne a}w_d z^{\operatorname{sgn}(a-d)}Z(ad;bc)$, and use analogous definitions at the two other roots. Then $S_b=q S_a,\ S_c=q S_b$. Since $L(qu)=R(u)$, we have $R(S_a)=L(S_b)$ and $R(S_b)=L(S_c)$.

We will also use these formulas in the disk on one side of a fixed chord, at original boundary roots. The proof in sa0 applies without a convexity assumption in this finite situation. Propagate the active branch with phase $p^{\pm 1}$ and weight $\rho$ per turn. A self-block pair cancels with the opposite traversal since the starting port has access to the exterior of the loop. Each first collision on a passive chord contributes the same weight for the three possible active arms, with phase ratios $q$ in order, by concatenating two incoming arms through a turn of $-1$ at the common vertex and closing along the disk boundary. These statements also work for zero-length matching edges at boundary inputs. In a slit disk, a branch may terminate along the free ray of a vertex of the fixed chord. It stops before paying that vertex, and uses the phase accumulated by its actual turns. The phase from an original root $a$ to such a new exit is its initial $w_a$ times $p^{W}$, with $W$ its total turn. Equivalently use a slightly displaced boundary following the chord to see the order and angle rule. Keep any isolated edges to the slit at zero cost. In particular if a vertex at a root port was swallowed by the fixed chord, this means joining the root directly to the new exit without a turn and with weight one. The order and noninterlacing rules are unchanged. This formulation concerns a geometric disk, not necessarily a connected remaining graph.


At $x,i,j$, the identity $R(S_x)=L(S_i)$ reads

$$
h(i,j)-h(x,j)=\eta\sum_{c>j}r_c Z(xc;ij).                  \tag{3}
$$

Indeed $L(w_d\bar z)=0$ for any rightward exit $d$ between $i,j$, and all other exits from $i$ would interlace or coincide with the passive chord $xj$. Likewise the only possible partners for $x$ are past $j$. Subtract the same identity with $y$ replacing $j$, separating out $c=y$ on the first right side.

For $c>y$ fix the outer chord $\alpha:x\to c$ in the remaining difference. In its inner disk (on the side of $i,j,y$) take $R(S_j)=L(S_y)$ at $i,j,y$. Write $h_{\rm in},Z_{\rm in}$ for the corresponding sums. The same calculation, with $x,i$ adjacent so there is no terminal to the left of $i$ on the retained original boundary, gives

$$
\begin{split}
 h_{\rm in}(i,j)-h_{\rm in}(i,y)
   ={}&\eta\sum_{y<d<c}l_d Z_{\rm in}(yd;ij)\\
    &+\eta\sum_{v\in\alpha}\ \sum_{\beta:y\to v,\ \gamma:i\to j}^{\rm disjoint}
                 \rho^{|\beta|+|\gamma|} L(p^{W_\beta}).                \tag{4}
 \end{split}
$$

Here $\beta$ is on the inner side and stops along the free ray, so only vertices $v$ with that ray facing inward are used. Indeed an exit of $j$ in the presence of $iy$ must be between $i,y$, hence carries zero $R$-coefficient. The first line of (4) gives the second line of (2) after summing (3).


## 3. Rerouting and exterior conversion

In the second line of (4), concatenate the initial segment of $\alpha$ up to $v$ with reversed $\beta$, obtaining $\delta:x\to y$. Its exterior contains a tail from $v$ along the old $\alpha$ to $c$, leaving on the free ray of $\delta$. Direct exits at $c$ are permitted. These constructions give a bijection with $\delta,\gamma$ as in (2) plus one such exterior tail to $c$, and the weights agree exactly: $v$ is paid once on $\alpha$ or once on $\delta$. For the converse use $\delta$ from $x$ to $v$, then the tail. The cyclic order $x,i,j,y,c$ and disjointness force the remaining part of $\delta$ reversed, as well as $\gamma$, to be on the inner side of this new chord.

If $u$ is the lifted incoming angle along $\alpha$ at $v$, with the initial angle $3$ from $x$, then its turn there is $+1$ and the turn of $\delta$ there is $-1$. The phase of $\beta$ satisfies

$$
p^{W_\beta}=p^{-2}w_c\, p^{-W_{\rm tail}} .           \tag{5}
$$

Indeed $W_{\rm tail}=\theta_c-(u+1)$, while the total turn from $x$ to $y$ on $\delta$ is $-3=(u-3)-1-W_\beta$. This verifies the lift also at a direct exit on either side.

Now use ordinary DCS in the exterior of $\delta$, from $c$, reversing the tail. The sum of its phases $p^{-W_{\rm tail}}$ times tail weights is

$$
1-\bar w_c \sum_{\substack{d\ne c\\d>y}}
                   w_d z^{\operatorname{sgn}(c-d)}h_\delta(c,d).
$$

Subtract the full-domain identity to replace this by
$\bar w_c \sum_{d\ne c}w_d z^{\operatorname{sgn}(c-d)}\Delta_\delta(c,d)$.


By (5) and the multiplier $r_c$ in (3) the required coefficient is therefore

$$
\sum_{c>y}\ \sum_{d\ne c} r_c L\!\left(p^{-2}w_d
                       z^{\operatorname{sgn}(c-d)}\right)\Delta_\delta(c,d).
$$

Since

$$
L(p^{-2}w_d z)=\sqrt2 r_d-l_d,\qquad
 L(p^{-2}w_d\bar z)=-r_d+\sqrt2 l_d ,
$$

pairing the two orders on the outer interval gives (1). For $d\in[x,y]$ there is only one order, with $r_d=1,l_d=0$. This proves (2). The sign follows from the monotone angle order: for $y<d<c$, $r_d l_c\ge r_c l_d$.

## 4. Half-plane passage

One may first pass (3) to the half-plane, as in sa0. Indeed all products with the cutoff exit are bounded by the ordinary free exit mass from one fixed root times a fixed companion mass, and this vanishes by half-plane saturation and convex exhaustion. Then (3) uses exactly the ports $c>j$ in the usual left-to-right order with coefficient one; ports to the left of $x$ have coefficient zero.

For a **fixed** $c>y$, sum (4) first restricting $\alpha$ to lie in a convex half-plane cutoff. The entire inside lies in that cutoff. All tails after rerouting lie in it as well, and conversely every rerouted configuration restricted to the cutoff is counted. Apply exterior DCS and full DCS there. In the limit the cutoff exits in the two identities are uniformly negligible in $\delta$, by the same unrestricted bound at $c$. Each resulting signed contribution per $\delta,\gamma$ is bounded by an absolute constant using saturation of the half-plane arch mass. The pair weights sum to a finite quantity. Hence the half-plane exterior expression at this $c$ follows by dominated convergence. This procedure avoids interchanging a potentially divergent sum over all signed interior tails.


It remains to justify the pairing as $c$ is summed. For a fixed $\delta$ let $b=2+\operatorname{diam}\delta$ in lattice units. We claim the useful crude bound

$$
\sum_{c>y}\sum_{d\ne c}\Delta_\delta(c,d)\le C b             \tag{6}
$$

in the left-to-right convention for $c$. Terms with $d\in[x,y]$ cost $O(b)$ by saturation. Every remaining deficit is the mass of arches hitting $\delta$. Arches of diameter at most $b$ cost $O(b)$ since their first mark lies in an interval of that length. For longer arches, translate the initial mark along the entire baseline. A fixed arch shape $\xi$ admits at most $C b N_{C b}(\xi)$ such translations, using the number of horizontal boxes met below height $C b$. This has integrated cost $O(b)$ by exponential-row.md (1) (already the weaker estimate of ../positivity/visits.md suffices). This gives (6).

Finally $\sum_{\delta:x\to y} \rho^{|\delta|}\operatorname{diam}\delta<\infty$. At diameter dyad $b$, if height exceeds $b^{9/10}$, sum the free-arch upper bound in seam.md §6 over height dyads at least that large, giving $O(b^{-9/8})$. Only a two-arm one-turn chain and prescribed displacement are used in that estimate, so the endpoint gap need not be comparable to the height. All scale constants depend only on the height dyad: the count even drops horizontal confinement entirely. Below that height the thin-subarc estimate (6) of ../positivity/visits.md is exponentially small in $b^{1/10}$, since horizontal range is then at least a constant times $b$. The extra companion arch has bounded total mass. Thus (6) is integrable, permitting the desired pairing of exterior terms. This proves the claimed half-plane formula. The finite convex sign and the half-plane convexity inequality alone follow by finite convex exhaustion without these extra estimates.


## 5. Two different flat sides

Use the same order $x<i<j<y$, still $x,i$ adjacent horizontal bottom ports, $j,y$ now consecutive on any one other straight side. Take $x$ first. Write $s=\lambda\theta_j$, $t_d=\lambda\theta_d$ in radians and

$$
I=(i,j),\quad O=(y,x),\qquad k_d^\pm=\pm\sqrt2\sin(t_d-s).
$$

Here $O$ denotes the outer cyclic interval. Other orders in sums use $x$ first. The same calculation gives

$$
\begin{split}
 h(i,j)-h(x,j)-h(i,y)+h(x,y)
  ={}&\eta\sum_{\delta:xy,\gamma:ij}^{\rm disjoint}
   \rho^{|\delta|+|\gamma|}
   [r_j+l_j+\eta C^+(\delta)+\eta C^-(\gamma)]\\
   &+\eta^2\Big[\sum_{d<c\in O}r_c k_d^+ Z(xc;ij;yd)
             +\sum_{d<c\in I}l_d k_c^- Z(id;jc;xy)\\
   &\hspace{9mm}-\sum_{c\in O,d\in I}
       (r_c k_d^- Z(xc;iy;jd)+l_d k_c^+ Z(id;xj;yc))\Big].             \tag{7}
 \end{split}
$$

The two ordered sums require both indices in the indicated interval. Here $\Delta_\delta$ uses the exterior as before, and $\Delta_\gamma^-$ is $h$ minus the chord sum on the inner side of $\gamma$, extended by zero for that sum off $I$. The coefficients are

$$
\begin{split}
 C^+(\delta)&=\sum_{c\in O}\sum_{d\ne c} r_c
        L(p^{-2}w_d\bar w_j z^{\operatorname{sgn}(c-d)})\Delta_\delta(c,d),\\
 C^-(\gamma)&=\sum_{d\in I}\sum_{c\ne d} l_d
        R(p^2 w_c\bar w_j z^{\operatorname{sgn}(d-c)})\Delta_\gamma^-(d,c).
 \end{split}
$$


For details, (3) has the extra term $-\eta\sum_{d\in I} l_d Z(id;xj)$ when $j$ is on the other side. Its analogue for $y$ has in addition the $d=j$ term, giving the $l_j$ in (7). For the first term with $c\in O$ and fixed $\alpha:xc$, (4) now has first-line coefficients $k_d^+$, an extra sum $-k_d^-$ over $d\in I$ with passive chord $iy$ and active $jd$, and a factor $\bar w_j$ on the right of (5). Indeed use $R(\bar w_j S_j)=L(\bar w_j S_y)$. For the extra term with $d\in I$, fix the chord $id$ and work on its outer side at $x,j,y$. The unblocked exits on the boundary are $y\to c$ for $c\in O$, and $j\to c$ for $d<c<j$, with the two signs now reversed by the extra term before applying (4). A hit of $j$'s branch on $id$ is rerouted into $\gamma:ij$, leaving the old tail from the collision vertex to $d$ on its inner side. The two central turns are now $-1$ on $id$ and $+1$ on $ij$. The phase entering the $R$-projection is $p^2w_d\bar w_j p^{-W_{\rm tail}}$. Applying DCS in the inner disk from $d$ gives $C^-$ exactly as in §3. These exhaust the terms. The finite numerical check in mixgeneral.py enumerates the two sides of (7) independently on small triangular domains. It is not needed as a proof.

### Infinite strip with marks on opposite walls

Let $x,i$ be bottom ports a unit apart, $y,j$ top ports a unit apart, listed here in physical left-to-right order. Write $t$ for the displacement from $i$ to $j$ and $D_t$ for the double mass $Z(xy;ij)$. In the infinite strip of fixed positive height, (7) reads


$$
\begin{split}
 2b_h(t)-b_h(t+1)-b_h(t-1)
   ={}&2D_t+\eta\sum_{\delta:xy,\gamma:ij}^{\rm disjoint}\rho^{|\delta|+|\gamma|}
   \big[2\sqrt2 M_h+\rho(K_L(\delta)+K_R(\gamma))
                   +(\sqrt2-1)(A_L(\delta)+A_R(\gamma))\big]\\
    &-\sum_{\substack{c<y\ {\rm top}\\d>i\ {\rm bottom}}} Z(xc;iy;jd)
      -\sum_{\substack{c<x\ {\rm bottom}\\d>j\ {\rm top}}} Z(id;xj;yc).       \tag{8}
\end{split}
$$

The two sums on the last line use physical order. Here $M_h=\sum_{n\ge1}n A_h(n)$ is the same-wall first displacement moment on one half-ray. $K_L(\delta)$ sums $\Delta_\delta$ from top ports strictly to the left of $y$ to **all** bottom ports. $A_L(\delta)$ sums the same deficit over unordered pairs of distinct top ports strictly to the left of $y$. Use reflected definitions for $K_R(\gamma), A_R(\gamma)$, with top ports to the right of $j$ and domains on the right of $\gamma$. All of these quantities are nonnegative.

Indeed $s=3\lambda$ and $r_j=l_j=1/\eta$; in $O$ only the top-left ports have nonzero $r_c$, and in $I$ only the top-right ports have nonzero $l_d$. The ordered positive triples in (7) vanish. In $C^+$, endpoints on opposite top rays, counting $y$ itself on the right, give the term $\sqrt2 M_h/\eta$. Endpoints on the same top-left ray give $(\sqrt2-1) A_L/\eta$, and top-left to any bottom port has coefficient $\rho/\eta$. Use reflection for $C^-$.


At fixed $h$ the passage to the infinite strip follows by convex cutoffs and exponential lateral decay in the strip (as used in ../triple/three-id.md). Each triple is dominated by the product of its individual chord weights, with each variable endpoint paired to a fixed root. In the capacity terms at least one of the endpoints is on a prescribed side of a fixed chord, and the weight deficit is bounded by the unrestricted chord mass for paths meeting this chord, except for the automatic cross-side terms. For a chord of horizontal range $W$ this gives a total bound $C_h(1+W)^2$: within the range use saturation or the uniform individual bound, and outside use exponential lateral decay in the distance from that range. The fixed chord supplies exponential tails in $W$. For the cutoff side ports one uses that their number is bounded in $h$ and reaching them along any path from a fixed compact set has exponentially small mass. Thus all cutoff errors vanish. One can equivalently exhaust at the first (3) step and use (4) for each fixed pair of roots and exterior endpoint, as in §4.


## 6. Consequences for two lattice derivatives

Conditional below on the cited sharp walk inputs in the earlier notes. I get

$$
\begin{split}
 A(n)-A(n+1)&\asymp n^{-9/4},\qquad
 A(n)-2A(n+1)+A(n+2)\asymp n^{-13/4},\\
 |2b_h(t)-b_h(t+1)-b_h(t-1)|
   &\le C h^{-13/4} e^{-c|t|/h}.                                      \tag{9}
 \end{split}
$$

The lower-bound proof for the second half-plane difference is given separately below. The first difference follows already from convexity, monotonicity and two-sided $A(n)\asymp n^{-5/4}$, using a sufficiently large aspect ratio for the lower bound. The lower estimate on $A$ is the corridor bound. For the upper estimate use the free-arch argument of (6), now also paying the exponential width cost $e^{-cn/r}$ at height dyad $r$: on splitting at the maximum one of the two arms has width $\ge n/2$, so use exponential-row.md §1 to charge this event on the arm **other** than the one paying the displacement. This gives the sharp upper bound by summing $C r^{-5/4}e^{-cn/r}$.

### Four-arm baselines

For the first line of (2) in the half-plane, take height dyads $a,b$ for the inner and outer arches $\gamma,\delta$, respectively. We may assume $a\le b$ by nesting. Their unrestricted weight with the indicated endpoints is bounded by

$$
C a^{-2}b^{-2}(b/a)^\alpha e^{-c n/a},
                     \qquad \alpha=3/4.                                \tag{10}
$$

Split both at their maxima. The four pieces form a cyclic alternating list with two microscopic neighboring-port turns at the starts and ends, and two peak turns. The baseline of direct.md (2) is $(b/a)^\alpha$. Refine one arm of each arch for one full displacement atom in each. These removals lie in different arches and each equation determines its own atom, yielding $a^{-2}b^{-2}$ by (7) there. No absolute translation is summed.


As in polygon.md, one successful removal suffices to open the cyclic list for the tested integrals. On complete failure of just one refinement discard just its own equation, paying for this with the sufficiently many disjoint failure gains at its own scale. On complete failure of both drop one of the original small-scale turns and discard both equations. Use more than 200 interior triples in each refinement. Include bounded heights by the trivial atom bound. The exponential in (10) can be retained since one of the inner arms has width at least $n/2$: choose the inner charge on the other arm. For either outer arm one may in addition include the exponential of a sufficiently small constant times its width divided by $b$, charging the opposite outer arm. The width estimates of exponential-row.md §1 with the ordered return tags apply. In particular combined tags use only Hölder inside each bounded test.

Likewise in the strip

$$
D_t\le C h^{-4}e^{-c|t|/h}.
$$

The two crossing bridges and two neighboring-port turns give baseline 1, each bridge pays its own prescribed displacement, and we can insert the same exponential width factor on either bridge. To justify the width factor on the very bridge used for the displacement, refine it by a fixed tree first, with more than 200 interior triples. One leaf must bear a fixed fraction of the width. Exclude its touching triples from the displacement search. The width tag on that leaf in the estimate of exponential-row.md §1 uses a default probe at each of its ends and its full dyadic scale, no larger than $C h$. This only strengthens the cost for large widths, so every small-retreat sum persists. This argument also gives width tilts at the natural scale for the isolated free bridges, with free or prescribed horizontal displacement. For each of the two triple terms in (8) there are three crossing bridges, two adjacent turns and two free ends. Thus the baseline is $h^\alpha$, the middle bridge pays its prescribed vector, and the two others each pay a prescribed height, giving

$$
C h^{\alpha-4}e^{-c|t|/h}.
$$

For a single height, use the same search with the normalized M height atom as in exponential-row.md (10). Discard equations on complete failure only for the corresponding bridges. All necessary probes at neighboring launches involve disjoint portions near their ends, with the same shared-jump conventions as in ordered.md.


### Near-wall box counts under the four-arm weights

We spell out the additional estimate needed to integrate (1) and (8). Let $B=b$ for the upper half-plane and $B=h$ for the strip. Take the unweighted pair ensembles in the preceding paragraphs at their designated scales, with $P$ denoting the upper bound there **without** its exponential factor, i.e. $P=a^{-2}b^{-2}(b/a)^\alpha$ or $P=h^{-4}$. Let $N_t$ count boxes of side comparable to $t$ met by the outer arch below height $t$ in the first case, or by either chosen crossing arm within depth $t$ of the top in the second, $1\le t\le C B$. Then

$$
\mathrm{mass}\{N_t>m\}\le C P (1+B/t)^C e^{-c\sqrt m}.                  \tag{11}
$$

In fact the flexibility to lose powers of $B/t$ in this display considerably simplifies the estimate with prescribed displacements.

For $t\gtrsim B$ this follows by the width bounds. For smaller $t$ take the valley decomposition of ../positivity/visits.md (V) §2 at threshold $At$ with $A$ large. Use depth measured inwards from the tested wall. For a half-plane arch there are $k+1$ retained low components reaching depth at most $t$ and $k$ complete peaks of dyads $R_i\ge At/2$, the largest comparable to $B$. For the strip there are $k\ge0$ such peaks, followed by one weak bridge of height comparable to $B$ from the last minimum to the opposite wall. Keep the two original neighboring-port turns tying this tested path to its companion, but use scale $c\min(a,t)$ there in the half-plane, $ct$ in the strip. Relative to the full-turn powers their extra cost is bounded by $C(1+B/t)^{2\alpha}$.


Before imposing window gains the contribution from this tested path alone, apart from $C^{k+1}$ and the two old neighboring-port turns, is

$$
t^\alpha\prod (R_i/t)^\alpha
 \quad\text{or respectively}\quad B^\alpha\prod (R_i/t)^\alpha .
$$

In the first case set aside one largest peak for the displacement atom, dropping its difference window altogether. Its factor combines with $t^\alpha$ into $O(B^\alpha)$. In the second case charge the atom on the terminal bridge. Keep one charge on the companion exactly as in the unmarked bound. For each of the other complete peaks the signed span difference belongs to a window of width $Ct$. Use V §2: two M residuals give $C t/R_i$, one M gives $C(t/R_i)^\alpha$ and each Z gives $C(t/R_i)^{\alpha-1/8}$ from the small valley end. Thus there remains $C(t/R_i)^{1/4}$ per such peak. A neighboring-port turn at a scale even less than $t$ still gives this Z bound. There is no global exact-height requirement left to impose, since it is in the prescribed displacements. Internal refinement trials used for those displacements leave all of these peak windows and their tests intact. The sum over all peak dyads and the position of the designated largest peak is bounded by $C e^{-c k}$ after increasing $A$. All original neighboring-turn losses were allowed separately, and all per-peak constants in the window bound are independent of $A$.

Finally if $k+1<c'\sqrt m$ and $N_t>m$, some retained component has horizontal range $\ge c''\sqrt m\,t$. It lies on at most two of the arms at the selected minima; one bears at least half the range and stays in the $At$ band on that part. Apply (9) of exponential-row.md (or its one-arm version): the relative cost is $C(1+B/t)^C e^{-c_A\sqrt m}$ on this arm, keeping its window estimate. The powers here are needed only on the marked arm. For clarity on the choice at the respective displacement charges:


* When the marked arm is in the designated largest peak, use its partner for the atom. The mark retains the same thin-band bound, without a difference window.
* On the terminal strip bridge, take $t/B$ sufficiently small relative to $1/A$ and to the fixed outer tree depth. The last low component after its minimum is before the first hit of $At$; hence it lies entirely in the first outer leaf. Use only interior triples for the atom. This first leaf has its original small-scale lower test, and its upper G stops and pre-B prefixes are high above $At$ even if an upper turn has tiny scale. The full B thin tag and M residual bound of exponential-row.md (9) therefore still apply. The remaining range $t\gtrsim B$ was already disposed of by ordinary width.
* A choice among $O(k+1)$ possible arms is absorbed in the peak summation. The compact parameter reduction is unnecessary: exclude the indicated arms or leaves before the success search, keep the full sums (6)–(7) of direct.md, and on an all-failure term discard only the corresponding equation as before. If no charge succeeds, open the cycle at one of the original neighboring-port turns; its loss is at most $C a^\alpha$ or $C h^\alpha$ and incident pieces now have free ends there. This can only improve the Z issue for a peak window (the exposed piece is M).

This proves (11). Interpolating it with the unmarked bound, then summing in $m$, gives

$$
\int N_t \le C P\,e^{-cX}(1+\log_+(B/t))^2 ,
$$

where $X=n/a$ or $|t_{\rm disp}|/h$ and $c$ can be decreased. For example take a geometric mean with the unmarked exponential bound until the right side is below that bound, and sum the resulting tail.


### Integrating the capacities

For an obstacle of width $W$ in this ensemble, the total of ordinary wall arches of diameter $\le B$ hitting it, with both ends free, is at most $C\sum_{t\le B} t^\alpha N_{C t}$ over dyadic $t$, exactly as in exponential-row.md (11). The preceding estimates integrate this to $C P e^{-cX} B^\alpha$. For larger arches the number of translations of a fixed shape possibly hitting the obstacle is bounded by $C(B+W)N_{C B}$ with the count now on that **arch**. The first moment of its count restricted to diameter $>B$ is $O(B^{-1/4})$ by exponential-row.md (1) with the ordinary diameter tail. The width bounds integrate the resulting cost $C(B+W) B^{-1/4}$ to the same order. This applies also to the strip same-wall arches by half-plane domination. For strip cross-wall chords hitting the marked path, a shape of width $W'$ admits at most $C(B+W+W')$ shifts. The free $B_h$ bound with width tilt controls this at the same order. Deficits between boundary intervals separated by the obstacle's ends also satisfy this cost: the deterministic arch crossing sum in the half-plane is $O(n^\alpha)$ by the sharp upper bound for $A$, absorbed by decreasing $c$; $M_h=O(h^\alpha)$ by the ordinary strip estimates. Opposite-wall chords whose endpoints lie on the two different sides necessarily hit the marked path.

Thus the strip upper bound in (9) follows from (8). For the half-plane sum (10) with the $b^\alpha$ factor:

$$
\sum_{a\le b} C a^{-2-\alpha}b^{-2+2\alpha} e^{-c n/a}
                 \le C n^{-4+\alpha}.
$$

This gives the second half-plane upper bound.


### Lower bound in (9)

The unrestricted double-arch mass $\sum_{\delta:xy,\gamma:ij}^{\rm disjoint}\rho^{|\delta|+|\gamma|}$ is $\gtrsim n^{-4}$. Here is a two-cut construction. At the two neighboring pairs independently run two disjoint strict bridges to common height $u\in[s,2s]$, where $s$ is a small fixed fraction of $n$, with gap between $u$ and $2u$, and width at most $M u$ for each bridge. At each fixed $u$ this costs $\asymp u^{-5/4}$ by ../deformation/gates.md (2), summed over the indicated gaps. For the width cutoff use the same upper one-vector and one-height atom bound there, or just two prescribed heights and two free displacements, giving $C u^{-5/4} e^{-cM}$ on excess width as above. Fix $M$ large, then $s/n$ small. Thus the two launch boxes are disjoint, and the total over these independent selected heights is of order $n^{-1/2}$.

Join the two inner tips and the two outer tips by disjoint corridors over the two boxes, costing at least $c n^{-5/4}$ each. They leave strictly upward in patches of radius a fixed fraction of $s$, and can be required to stay strictly above their own launch level throughout their launch box, going out above both boxes. For example take straight vertical initial tubes at the four tips, then round the corners of two rectangular arches at different heights with the outer one higher. The prescribed-end corridor lower bound is uniform: all separations and tube widths are fixed positive fractions of $n$. Require a central portion outside both boxes above $3s$, and each route to reach its low levels only in its designated tip tubes. These requirements retain the corridor bound. The first moment of cut representations is therefore $\gtrsim n^{-3}$.

For the second moment retain the smaller selected height at each box, allowing ties. Between the two choices in one box are two strict bridges, and the remainder is determined by the two larger cuts. Indeed each selected cut is the first hit from that side on each path, and the larger bridge has a strict single crossing at the lower cut since before leaving that box the earlier selected continuation stays above it. The portion between those cuts stays in the launch box by the larger bridge condition. The selected choices of which cut came from which representation are bounded in number, and the two nested tips are ordered. The first portions at the smaller cuts cost at most $C n^{-1/2}$ in total. The intervening sums, one per box, cost at most $\sum_{j\le 2s} B_j^2\le C\sqrt n$ each. The two retained terminal corridors from the larger cuts (possibly taken from different representations at the two ends) cost at most $C n^{-5/4}$ each by direct.md: their endpoints have strict upward patches, they fit inside a fixed enlarged box, and outside access below the boxes is uniform. To see the patch condition, all mixed remainders coincide with the corresponding larger-cut continuation near that box, and any extra arm at the opposite box is far away. The second moment is thus $O(n^{-2})$. Cauchy–Schwarz gives the claimed double-arch lower bound.

In (1) the deterministic crossing contribution alone is $\gtrsim n^\alpha$, using the ordinary half-plane corridor lower bound at gaps comparable to $n$. This finishes (9).


## 7. Extracting a half-plane amplitude from folded differences

Suppose also the profile limit (1) of ../deformation/reflection.md and its interpretation in folded.md hold. Here is a short transfer requiring only existence of the differences there. For circumference $M=2N$ let $h_M(k)$ count the rightward lift of the half-cylinder arch at separation $1\le k<M$, and set it to zero for $k\ge M$. Then $0\le h_M(k)\le A(k)$, and saturation and the sa7 deficit bound (or ../deformation/deficit.md) give
$\sum_{k\ge1}(A(k)-h_M(k))=O(M^{-1/4})$.
For $U=2m\le M/2$, the cross-block sum counting both lifts is

$$
S_M(U)=2\sum_{k=1}^{M-1}\min(k,M-k,U)h_M(k).
$$

Indeed exactly the indicated minimum counts pairs at rightward separation $k$ between the blocks for a fixed choice of starting block. Thus with $F(u)=\sum_{k\ge1}\min(k,u)A(k)$,

$$
|S_M(U)-2F(U)|\le C U M^{-1/4}.                          \tag{12}
$$

The changed weight for $k>M/2$ costs at most this much by the ordinary arch tail.

Fix any $a,b>0$. For any large fixed $L$ choose $M\sim L R,\ U\sim a R,\ U'\sim bR$ by bounded rounding, satisfying $4\mid m-n$ at both splits; for instance take $N$ a multiple of four and $m$ even. The profile hypothesis gives a limit of $R^{-\alpha}(S_M(U)-S_M(U'))$. Hence the limsup and liminf of $R^{-\alpha}(F(aR)-F(bR))$ differ by at most $C_{a,b} L^{-1/4}$, using (12) and that $F$ is Lipschitz. Send $L$ to infinity. Finally $F(bR)\le C (bR)^\alpha$, so sending $b\downarrow0$ gives $F(R)\sim F_0 R^\alpha$, with $0<F_0<\infty$ by the same two-sided arch estimates.


Taking monotone difference quotients gives

$$
\sum_{k\ge n}A(k)\sim \alpha F_0 n^{-1/4},\qquad
  A(n)\sim C_0 n^{-5/4},\qquad
  A(n)-A(n+1)\sim \tfrac54 C_0 n^{-9/4},\qquad C_0=\tfrac{3}{16}F_0 .
$$

For the last application one uses convexity from (2). In each step squeeze the monotone quantity between averages in the two intervals $[(1-\delta)n,n]$ and $[n,(1+\delta)n]$ and send $\delta$ to zero. This argument alone gives neither the numerical value of $F_0$ nor the profile's shape.
