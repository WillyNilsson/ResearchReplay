# A uniform angular bound at the end of one exterior row

Working proof. This gives a nonzero sector with no dependence on the length or on obstacles. It does not yet reach the desired sharp angle.

Use a pure straight wall, and write $p_\gamma=\eta \rho^{|\gamma|}$ for the critical weight of a rightward arch in the full half-plane, $\eta=2\cos(3\pi/8)$. All horizontal units are distances between ports. Recall

$$
\sum_{\gamma:i\to j,\ j>i}p_\gamma=1,\quad
 X_d:=\sum_{\gamma:i\to j,\ j-i>d}p_\gamma\asymp(1+d)^{-\beta},
 \quad\beta=1/4,\quad\alpha=1-\beta=3/4 .
$$

We use the collision bound from sa0 (12.6) in its normalized form

$$
\sum_{\gamma:i\to i+d}p_\gamma
 \sum_{\substack{\gamma':a\to b\\ i+d<a<b\\\gamma'\cap\gamma\ne\varnothing}}
      p_{\gamma'}
 \le C d^{-2\beta},\qquad d\ge1.                              \tag{1}
$$

The corridor bound of continuum/trace.md for a pair of forced crossing boxes will be the only other input.

Fix an interval of $n$ successive ports. Allow **any subfamily** $A$ of the half-plane arches with endpoints in the interval. Use disjoint closed intervals between endpoints and disjoint actual paths. Put

$$
P_A(s)=\sum_{M\subseteq A\ \mathrm{compatible}}(1-s)^{u(M)}
                                      \prod_{\gamma\in M} s(1-s) p_\gamma ,
$$

where $u$ counts sites outside the selected closed intervals. Thus $s=1-B$ in the row notation.


**Claim.** There are absolute $t_0,\theta_0,c>0$ such that at $0<t=|s|\le t_0,\ |\arg s|\le\theta_0$,

$$
|P_A(s)|\ \le\ 1-c\min(1,t n^\alpha).               \tag{2}
$$

To allow deleting arbitrary interior blocks in the argument, the same statement is proved for **any ordered subset** of $n$ ports on the line. An unchosen port has no factor. Only the chosen ordered positions are counted in $n$ or in any interval length unless called physical distance. Disjointness uses the actual paths and their actual intervals. In particular a pair separated by $d$ steps in the list has physical distance at least $d$. Thus (1) holds with the same upper bound for any fixed such pair. The tail of permitted jumps of list length exceeding $d$ is at most $C(1+d)^{-\beta}$. The empty list has value 1.

## 1. Errors from a single site

Prove (2) by induction on list length, using only $|P|\le1$ for shorter lists. Number the chosen sites in increasing order and, for fixed allowed family $A$, let $P_i$ denote the sum on the suffix beginning at $i$, with $P_{n+1}=1$. In sums $\gamma:i\to j$ on this list, use **ranks**. Write $P_{j+1}^{\gamma}$ for the residual sum after forbidding all arches that hit $\gamma$. The exact first-site recurrence is

$$
P_i=(1-s)P_{i+1}+s(1-s)\sum_{\substack{\gamma:i\to j\\\gamma\in A}}
                                      p_\gamma P_{j+1}^\gamma .
$$


At site $i$ put $w_i=1-\sum_{\gamma\in A:i\to j}p_\gamma$, the mass of forbidden jumps including all missing endpoints. Set

$$
e_i=\sum_{\substack{\gamma:i\to j\\\gamma\in A}} p_\gamma
             |P_{j+1}^\gamma-P_{i+1}|,\qquad
 V_i=|P_i-P_{i+1}|\le t(w_i+e_i)+t^2.                                 \tag{3}
$$

To estimate $e_i$, first observe that deleting a single arch $\xi$ in the suffix after $j$ changes that sum by at most $2t p_\xi$. The exact difference is the factor $s(1-s)p_\xi$ times a partition sum on the list obtained by removing the entire closed span of $\xi$. Restrict the family to arches with disjoint intervals from it and disjoint actual paths. Thus the bound follows from induction even when the remaining list has gaps. Delete all the required arches one at a time and use absolute convergence for infinite families. By (1), the part of $e_i$ from jumps of list length at most $h$ due to imposing the conflict restriction on the suffix is bounded by

$$
\sum_{\gamma:i\to j,\ j-i\le h,\ \gamma\in A}p_\gamma
                  |P_{j+1}^\gamma-P_{j+1}|
              \le C t\sum_{d\le h}d^{-2\beta}\le C t h^{1-2\beta}.      \tag{4}
$$


For any consecutive block $I$ of $h$ sites in the current list, put $V(I)=\sum_{i\in I}V_i$. When summing (3) over this block, jumps ending to its right can be charged by their tail times 2. This gives $O(h^\alpha)$ in the sum of $e_i$'s.


For the remaining jumps use (4) and $|P_{j+1}-P_{i+1}|\le\sum_{k=i+1}^j V_k$. At each $k\in I$ the sum over possible earlier $i$ of the tail to $k$ is at most $C h^\alpha$. Therefore

$$
V(I)\le t\sum_{i\in I}w_i+
             C t h^\alpha+C t^2 h^{2\alpha}+ C t h^\alpha V(I).
$$

Fix a small absolute $\epsilon>0$. For $t h^\alpha\le\epsilon$ this gives

$$
V(I)\le C t\left(h^\alpha+\sum_{i\in I} w_i\right).                    \tag{5}
$$

Choose $m=\lfloor (\epsilon/t)^{1/\alpha}\rfloor$, sufficiently large by taking $t_0$ small. Put $N=\min(n,m)$. For each $i$, let $I(i,h)$ be the next $h$ sites after $i$, trimmed at the end of the list if necessary. Then

$$
e_i\le C N^{-\beta}
    +C\sum_{\substack{h\le N\\ h\ {\rm dyadic}}}h^{-\beta}
                    \min\left(1,t\sum_{k\in I(i,h)}w_k\right).         \tag{6}
$$

Indeed pay the jump tail beyond the largest dyad. For shorter jumps pay (4) at $N$ and for $h/2< j-i\le h$ use the tail to $h/2$ and (5) with the distance capped by 2. The unlisted errors are bounded by $C t N^{1-2\beta}+C t\sum_{h\le N} h^{\alpha-\beta}\le C N^{-\beta}$ with a dyadic sum. These estimates apply at every suffix with any further fixed restrictions.


## 2. A real attempt process

Write $\tau=\Re s\in[t/2,t]$, initially assuming only $|\arg s|\le\pi/3$. Visit sites in increasing order starting with the first site. At a visited site skip to the next site with probability $1-\tau$. Otherwise sample an independent full half-plane arch with law $p_\gamma$ from this site. Fail and stop if forbidden. If allowed, delete all sites up through its endpoint, forbid conflicts with that arch in the future, and visit the new first site if present. Exhaustion of the list without failure is success. All restrictions are retained when passing to a suffix. We call one such visit, even a skip, one step.

Couple to an unrestricted process by placing independent potential attempts at every site with probability $\tau$, each with an independent sampled arch. Ignore the restrictions in advancing, skipping up to the first chosen site physically strictly beyond a sampled endpoint even if that endpoint is not a chosen site. Then the actual process agrees until failure. From a current site any given one of the next $N$ sites is visited in this unrestricted process with probability at least $1-C\tau N^\alpha$. Indeed a missed site is skipped by some earlier potential attempt reaching at least its location; sum the tails over all possible earlier sites since the current site. Take $\epsilon$ small so this probability is at least $9/10$. The same estimate holds towards any specified site if one starts at a later site still no farther than $N$ ranks from it.

In any current state at $i$, with the conditional future law just described, one consequently has

$$
\min\left(1,t\sum_{k\in I(i,h)}w_k\right)
       \le C\Pr_i(\text{failure within the next }h+1\text{ steps}),\qquad h\le N.     \tag{7}
$$


Here the current step is included. Count sites of $I(i,h)$ visited in the unrestricted process and carrying a potential attempt forbidden by the **current** restrictions. Their expected number is at least $(9/10)\tau\sum w_k$, since a site's visit is decided before its own attempt. Its second moment is at most $\tau\sum w_k+(\tau\sum w_k)^2$ by dropping visit requirements. Cauchy–Schwarz proves (7), since one such attempt means the actual process fails by then if it did not fail earlier.

Two consequences, with expectations in the real process stopped after at most $N$ steps, are

$$
\mathbf E\sum_{\rm steps} t e_i\le C t N^\alpha,\qquad
 \mathbf E\sum_{\rm steps}\tau w_i=\Pr(\text{fail by step }N).           \tag{8}
$$

Indeed use (6) at each current state and sum (7) by conditional expectation. For each dyad the same failure can be counted at most $h+1$ times, even when it occurs after step $N$ in the continued process. Thus before multiplication by $t$ the bound is $C N^{1-\beta}+C\sum_{h\le N} h^{1-\beta}$, again a dyadic sum. The second assertion follows by conditioning at each step.

## 3. Uniform probability of a loss

We claim with an absolute constant (depending on fixed $\epsilon$) that

$$
\Pr(\text{fail by step }N)\ge c\, t N^\alpha.            \tag{9}
$$

If $N=n$, each site has $w_i\ge c n^{-\beta}$. Indeed among physical distances $1,\ldots,2n$ at least $n$ endpoints are missing, each with arch mass at least $c n^{-1-\beta}$ by the ordinary half-plane lower bound. Use the proof of (7) on the first $n$ sites including the initial site.


Suppose $N=m<n$. If no physical interval of length $N/4$ contains $N/8$ of the first $N$ sites, then at each of the first $N/2$ sites at least $N/9$ potential endpoints at physical distances at most $N/4$ are missing. These sites give (9) in the same way.

In the other case choose two clusters $I_1,I_2$ of these first sites, each with $\gtrsim N$ members, physical diameter $\le N/1000$, and with $I_1$ to the left of $I_2$ at distance between $N/20$ and $N/3$. For example take the outermost $N/50$ members on each end of the indicated dense interval and use pigeonhole in cells of length $N/1000$. Prescribe two arch corridor families.

* From any $i\in I_1$, end strictly between the two clusters in a fixed window of length $cN$. Use a simple hooked corridor which, before returning, crosses horizontally over $I_2$ inside a box above that cluster.
* From any $j\in I_2$, use a corridor crossing this box vertically and ending farther right in another window of length $cN$.

These templates can be taken from compact geometry. For instance the first corridor rises to height $3N$ left of both terminal windows, passes across and to the right of the box at height $3N$ above the base, descends to $N$, returns to the first terminal window and ends normally. Take the horizontal pass at $3N$ as the crossing by centering the box there, and take the second arch upward beyond $4N$ before bending to the right to its own window, avoiding its initial stretch. Keep all nonincident portions of each individual corridor separated. More directly any two such polygonal arcs with a transverse intersection and normal end stretches give disjoint tubes within each individual arc and a forced intersection between the two tubes.


By the tube lower bound with prescribed endpoints, each designated start has probability at least $c N^{-\beta}$ of its arch family in the full half-plane law. The terminal is **not** required to be chosen. The bound is also $O(N^{-\beta})$ by the tail, using physical distances comparable to $N$.

Count pairs $i,j$ of potential attempts with these families, both visited in the unrestricted process. Conditional on the attempts and their two shapes, the first is visited with probability at least $9/10$. The already known first jump ends before $I_2$, so starting just beyond it the second is again visited with probability at least $9/10$. The expected count is at least $c(t N^\alpha)^2$; its second moment is at most $C[(t N^\alpha)^2+(t N^\alpha)^3+(t N^\alpha)^4]$ by dropping the visit conditions. If counted, the pair forces a failure since the arches intersect, unless a failure already occurred. Both ranks are among the first $N$, so the failure is by step $N$. This gives (9) by Cauchy–Schwarz, using $t N^\alpha\asymp\epsilon$ in this case.


## 4. Sector contraction

In any state, replace the complex recurrence by one real step of §2 and an error. Indeed

$$
P_i=(1-\tau)P_{i+1}+\tau\sum_{\gamma\in A:i\to j}p_\gamma P_{j+1}^\gamma
       +i\,\Im(s)\left(\sum_{\gamma\in A:i\to j}p_\gamma P_{j+1}^\gamma-P_{i+1}\right)
       -s^2\sum_{\gamma\in A:i\to j}p_\gamma P_{j+1}^\gamma .
$$

The last two terms cost at most $t|\sin\arg s|(e_i+w_i)+t^2$ by the induction hypothesis. Unroll this equality to step $N$ or earlier termination, assigning zero to failed branches. Every remaining branch is on a strictly shorter list. With $p_F$ the probability in (9), (8) gives

$$
|P_A(s)|\le 1-p_F+|\tan\arg s|\,p_F+C|\sin\arg s|\, t N^\alpha + t^2 N.
$$

Use (9) and $t^2 N/(t N^\alpha)=t N^\beta\le C t^{2/3}$. Choose the absolute angle sufficiently small, then $t_0$ small. This leaves at most $1-p_F/2$ and proves (2). All infinite family sums have absolutely convergent deletion estimates by (1), or one may first argue on finite families and then take limits termwise in the finite-degree polynomials.


## 5. Real decay and a smaller sector

For real $s=t$ in this range, the stronger conclusion is

$$
0\le P_A(t)\le C(1+n/m)^{-1-\beta},\qquad
                  m=\lfloor(\epsilon/t)^{1/\alpha}\rfloor .             \tag{10}
$$

In particular $m\asymp t^{-1/\alpha}$. In this argument dominate the weights of surviving real transitions by iid unrestricted steps on an unsparsified interval. A skip has mass $1-t$, a jump of rank length $d\ge1$ has mass at most $t p_d$, where $p_d$ is the normalized arch mass at physical distance $d$. This uses the monotonicity of the flat kernel in sa0 §12.2, since the physical distance is at least $d$. The extra $1-t$ in the actual arch factor only decreases this upper bound. The number of sites consumed is $1+d$ with $d=0$ for a skip.

Let $S_k$ be the sum of $k$ independent excesses $d$ with this probability law. For $k\le m,\ r\ge m$,

$$
\Pr(S_k=r)\le C k t r^{-1-\beta}.                \tag{11}
$$

Group according to a dyad $[a,2a)$ containing a largest jump and its index. Expose all other terms; the required jump is fixed and its probability is at most $C t a^{-1-\beta}$. The probability that the other terms are at most $2a$ each and have sum at least $r-2a$ is at most

$$
\exp(2-r/a+C k t a^{-\beta})\le C\exp(-r/(2a)).
$$

Indeed use the truncated exponential moment at $1/a$, bounded by $1+C t a^{-\beta}$, and $k t\le C m^\beta$. Sum the resulting dyadic series to obtain (11).


Write $p=1+\beta$ and prove the bound $K\min(1,(m/n)^p)$ by induction on $n$, with $K$ large. By (9), if $n>m$ the total real mass remaining after $m$ steps is at most $1-c_1$ for an absolute $c_1>0$. Choose $\delta>0$ with $(1-c_1)(1-\delta)^{-p}\le1-c_1/2$. It suffices to treat $n\ge 3m/\delta$. Exact exhaustion in at most $m$ steps costs $C m^2 t n^{-p}\le C(m/n)^p$ by (11), summing over the step count. The $m$-step histories consuming at most $\delta n$ contribute at most $K(1-c_1/2)(m/n)^p$ after the residual sum. For each of the other possible residual lengths the $m$-step mass is bounded by $C_\delta m t n^{-p}$, again by (11). Sum their continuations using the trivial bound up to $L m$, then the induction bound. Their total contribution is at most

$$
C_\delta m t n^{-p}\big[L m+C K m L^{1-p}\big]
       \le C_\delta (m/n)^p\big[L+C K L^{1-p}\big].
$$

First take $L$ large and then $K$ large. This proves (10).

A complex consequence, still uniform over arbitrary lists and arch restrictions, is

$$
|P_A(s)|\le C(1+n |s|^{1/\alpha})^{-9/8},
 \qquad |\arg s|\le\theta_0/32,\quad 0<|s|\le t_0/2.                  \tag{12}
$$


Indeed choose $\theta_0$ small so $\kappa=\pi/(2\theta_0)\ge 6$. In logarithmic coordinates $s=t_0 e^{x+iy}$, $x\le0,\ 0\le y\le\theta_0$, put $a=\log(n^\alpha t_0)$. A harmonic majorant of $\log|P_A|$ is

$$
C-\frac{p}{\alpha}(x+a)(1-y/\theta_0)
       +\frac{p}{\alpha}\,a_+ e^{\kappa x}\cos(\kappa y).
$$

Use (10) at $y=0$ and (2) on the other two sides, since $\cos(\kappa y)\ge1-y/\theta_0$. The left side of a sufficiently long truncated strip also obeys the bound by (2). For $x\le-\log2$, $a_+e^{\kappa x}\le 2^{-\kappa}(a+x)_++C$. In the case $a+x>0$ this gives (12) in the indicated smaller angle. Otherwise use (2), and reflect for $y<0$.

## 6. Externally marked chord

In the geometry of tracecheck/exponential-row.md §6 with $n\asymp R$, write $H_+(s)$ for the modified mass and $H$ for the original mass of the prescribed chord. Put $z=R^\alpha s$. In the smaller sector of (12),

$$
R^{5/4}|H_+(s)-H|\le C\min\{|z|,|z|^{-1/3}\}.                   \tag{13}
$$


Cut at the first and last interface contacts $i<j$ exactly as there. For each fixed pair of outside arms (12) applies to the intervening rail, restricted to avoid the two arms. Each individual arm has mass $O(R^{-5/4})$. Thus the left side is at most

$$
C R^{-1/4}|s|
       \sum_{d=1}^{CR}(1+d|s|^{1/\alpha})^{-9/8}
       \le C R^{-1/4}|s|\min(R,|s|^{-1/\alpha}),
$$

as claimed. In the full sector (2) gives the bound $C|z|$.
