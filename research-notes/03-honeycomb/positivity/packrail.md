# A rail with fixed nested screening arches

This note extends hrail.md (H), conditional on its inputs and also
../deformation/packs.md (P), ../deformation/all-arms.md (AA),
../tracecheck/triple-gates.md (TG), especially its width argument
in §6, and the inputs there. Write

$$
p_k=k(3k+2)/4,\qquad \sigma_k=3k(k-1)/8,\qquad
  \alpha=3/4,\quad p=p_1=5/4,\quad \nu=8/3.
$$

Use k consecutive ports immediately before the homogeneous rail
interval of $2n$ ports, and k immediately after. Let $\Gamma$
be a k-tuple of disjoint ordinary arches between the two packs in
the upper half-plane. The pairing is forced, in reverse order.
For $\zeta=n^\alpha s$, set

$$
U_{k,n}(\zeta)=n^{p_k}
     \sum_\Gamma \mathrm{wt}(\Gamma) P_{\infty,n;\Gamma}(s)
$$

where the arches of the ordered-interval rail in H must all
avoid $\Gamma$. Equivalently they lie on the inside of its
innermost arch. Here $k\ge1$ is fixed. With $k=0$ the
corresponding claim is in H.

**Claim.** $U_{k,n}$ has a limit $\mathcal U_k$ locally
uniformly on an open sector about the positive ray, by which we
mean $0<|\zeta|<\infty$, $|\arg\zeta|<\theta_0$.
The limit extends holomorphically to

$$
|\zeta|>C_{k,\epsilon},\qquad
  |\arg\zeta|<3\pi/8-\epsilon
$$

for each $\epsilon>0$, with

$$
|\mathcal U_k(\zeta)|\le C_{k,\epsilon}
                         |\zeta|^{-2k-5/3}.                    \tag{1}
$$

Also $U_{k,n}(0)$ converges to a positive constant. The
assertion about the large sector is for analytic continuation
of the scaling limit. This version does not assert local uniform
convergence in the whole plane, or bounds for an individual
fixed arch. The normalizing constants allow (1) to be read as
an estimate on the conditional mean of the rail.

## 1. Two-pack tails in the flat chart

Here are details on the geometric input to the half-plane limit.
Write $N=m+n$, $N\ge10(n+k)$. In the half-cylinder with
$2(N+k)$ ports take the same archives including all lifts.
For either geometry,

$$
\sum_\Gamma\mathrm{wt}(\Gamma)\le C_k n^{-p_k};
 \qquad
 \sum_{\Gamma:\text{some diameter}\ge D}
       \mathrm{wt}(\Gamma)\le C_k n^{-p_k}(n/D)^p
                   \quad (D\ge n).                            \tag{2}
$$

In the cylinder take diameter in the plane after lifting each
arch from its prescribed source. A displacement of absolute
value at least the circumference is impossible, since the
arch and its translate would have interlacing endpoints or
coincidences. In particular there are at most two choices of
lift displacement per arch. The arch endpoints are prescribed
up to a bounded number of choices. They all have displacement
of absolute value at least $c n$. Disjointness restrictions
between the initial histories at a single pack survive on
lifting them with all origins at that pack, even if different
arches have different deck integers. These observations suffice
for the same proof in either geometry.

Take dyads $D_i\ge c n$ of actual diameters and $H_i$
of maximum heights (using $1+\text{height}$ at bounded
scales). Use $F=\max(1,\max_i D_i/H_i)$ and
$H_*=\min_i H_i$. We show the bound

$$
C_{k,b} F^{-b} H_*^{-2\sigma_k}
                          \prod_i H_i^{-p}                    \tag{3}
$$

for each fixed $b$. This implies (2) by
$H_*^{-2\sigma_k}\le (C F/n)^{2\sigma_k}$ and
$p k+2\sigma_k=p_k$. Indeed for given diameter dyads and a
dyad of $F$ there are at most $C_k(1+\log F)^k$
height choices and $\prod H_i^{-p}\le F^{kp}\prod D_i^{-p}$.
Sum with $b$ sufficiently large and use the largest-diameter
tail of that last product.

The unrestricted single-arch bound in
../deformation/profile.md §3 on these dyads is
$C H_i^{-p}e^{-c D_i/H_i}$, by the two-arm peak cut,
the width tilt and the opposite arm displacement charge.
This deals with bounded $H_*$ and also $F\ge H_*^{1/10}$
by assigning the exponential from a maximal ratio.
Thus assume all scales large and $F<H_*^{1/10}$.

Here is the bound without the $F^{-b}$ gain. With
$h=\lfloor c_* H_*\rfloor$ and sufficiently small fixed
$c_*$, give both ends of each arch arbitrary normalized
nonnegative weights on the relative first-hit histories
through level $h$ as in AA §4. The bound per arch is
$C H_i^{-p}$. Indeed use the two-arm cut at the global
peak in seam.md §6 and refine both arms by fixed-depth
trials as in AA (7). Only the first leaf from each initial
point carries a mark, and its span has macroscopic headroom
because $h$ is a small fraction of $H_i$.
The two marked leaves are separated by ordinary leaves.
The displacement and height equality of the two branches
give **one vector equation** on the total alternating list,
so the argument of AA (7) costs $C H_i^{-2}$ relative
to the $O(H_i^\alpha)$ baseline. The bounded local peak
records have no extra placement cost. First-hit history
marks do not involve that chosen interior residual.
Thus the same estimate holds for every pair of normalized
history indicators. Multiply over all arches and retain
only the two pack survival tests through $h$ in these
histories. Summing with their independent renewal
probabilities gives $S_k(h)^2\le C H_*^{-2\sigma_k}$
by AA, proving this bound.


For large $F$ select an arch with a maximal ratio, write
$D'=D_i,\ H'=H_i$. It has a branch of horizontal
diameter $\ge c D'$. Use TG §§6.2–3 on that branch,
as follows.

* Place the vector atom on the opposite branch, retaining
  the two marks. If the width is witnessed, to a constant
  fraction, by a leaf other than the marked initial one,
  TG (10) supplies an exponential gain in $D'/H'$.
  For clarity, the marked initial leaf refers to the branch
  being tested for width. The other branch, also carrying
  its own initial mark, is not being tested for width.
  Both branches are refined. The marked obstacles are
  sufficiently far apart to require no common marked test.
  The trial triples for the vector charge are interior to
  the opposite branch. Thus they do not touch the tilted leaf
  or any of its incident turns. The fixed-fraction probes at
  the turn through the peak are ordinary.
* On an initial-leaf witness, apply the initial peeling of
  TG §6.3 with $t_0=c_d H'$, $t_j=t_0 4^{-j}$,
  and stop when $t_j<(D')^{9/10}$. This threshold is below
  the fixed-fraction starting scale for all sufficiently large
  $H'$ because $D'\le (H')^{11/10}$.
  Horizontal diameter is subadditive under concatenation.
  Thus either a stage has total peeled diameter at least
  $c D'\sqrt{t_j/H'}$, or an initial subarc of span at
  most $C(D')^{9/10}$ has diameter at least $cD'$.
  The latter can be discarded unconditionally to arbitrary
  polynomial precision in $D'$ by TG §6.2 on this one
  arch, working in its box of size $O(D')$. Equivalently
  use the unmarked thin-subarc estimate on this arm with
  the vector charge on the other. This precision suffices
  since $H_*\le H'\le C D'$. No history costs need be
  retained for this exception.
* For a witnessing stage $j$, retain the two survival
  tests only to level
  $h_j=\lfloor c' \min(H_*,t_j)\rfloor$ throughout.
  All peeled pieces are then unmarked. Use the paired-height
  estimates of TG §6.3, which apply unchanged since the
  selected arm lies in its own box of size $O(D')$ so
  at most $C (D')^2/t_j\lesssim t_j^2$ nonterminal
  peels are possible at this scale. The opposite branch
  and all other arches remain in their previous trials with
  marks to the reduced level. This gives

$$
C_{k,q} C_k^{j+1} F^{-q} (t_j/H')^{q/2}
                \min(H_*,t_j)^{-2\sigma_k}\prod_i H_i^{-p}.
$$

  In particular the $C_k$ in the geometric stage factor
  does not depend on $q$. Only a single peeled piece is
  tilted at the last stage. A polynomial in that stage's
  count from the ratio in its required diameter is summed
  against the superexponential count bound there. The
  geometric sum in $j$ proves (3) upon taking $q\ge b$
  sufficiently large, using
  $H_*/\min(H_*,t_j)\le C H'/t_j$.

The preceding argument uses the two history estimates as
relative weights on the individual branches, so in particular
it never asks to tilt the giant containing an arbitrary
conditioned first-hit history.

## 2. Screening identity on the cylinder

Let $U_{k,N,n}$ denote the analogue of $U_{k,n}$
in the same cylinder as (2). In the cyclic order of P
use $X,(0^k,u),Y,(v,0^k)$ with $X,Y$
homogeneous of sizes $2m,2n$, and set
$u=\xi-3\lambda,\ v=\xi,\ \xi=3\lambda/2+iW$.
By the cup and exchange of ../rail.md (R),

$$
n^{-p_k} U_{k,N,n}(\zeta)
 = H_{(0^k,u),(v,0^k)}
 = \frac{\mu^k [2(2+\sqrt 2)]^{k(k-1)/2}
            (2+\sqrt2)^{2Nk} L_{mn}}
          {p_{2N+2k}(1^{2N+2k})}
   B^{2n} Z_{mn}^{(k,W)},                                       \tag{4}
$$

where $B=1-s=(\cosh(2W)-c)/(\cosh(2W)+C)$ as in R,
and $Z_{mn}^{(k,W)}$ combines the $J_{5/2}^{2k}$
in P with the factor $J_1(v'+iW)J_1(v'-iW)$ on B labels
from R. Here $v'$ is the local contour coordinate.

For the first equality the external matching must be the
reverse pairing of the two packs of $k+1$ endpoints.
In particular the extra endpoints $u,v$ must connect.
Their path uses the unique active row component at each
occupied row position on its way from left to right with
the same disjoint base excursions as in R §2. To check that
the fixed exterior strands cannot interrupt this component,
write down the ordered interface visits. They carry the
row links $u$ to the first, the second to the third, etc.,
and the last to $v$. In the base matching, any connections
from left exterior ports to the interface must reach it
before any from right exterior ports. Between successive
such defects (including the two exterior extremes) the
remaining visits are paired internally. Thus if there is
any exterior defect the first is at odd rank, and the
row from $u$ must connect to the left exterior bundle
(or leave a closed component). The numbers of left and right
defects are equal since each exterior-exterior base pairing
uses one endpoint of each group. This rules out defects.
With all visits paired in the base, the closed-component
test of R gives exactly the ordered excursions. The argument
uses disk topology and therefore includes all lifts.

For the scalar cancellation use P (1) before coalescence.
For every old occupied spectator the new factor in its
same-side $Q$ ratio is either $p_2(u)p_3(u)$ or
$p_2(-v)p_3(-v)$. Both equal $p_5(\xi)p_6(\xi)$.
These cancel the spectator factors in the cup specialization
of the Pfaffian denominator. Every paired variable gives the
same quotient as in R §2, which proves (4).


## 3. Reflected estimate

For transparency here are the changes in H §§2–5 needed in
this joint specialization. Write $d,L,D,T,b'$ as in H.
Thus $\zeta\to 2(c+C)e^{2d}$ and
$D=L+d+i b'/2$. Use $4\mid m-n$.
Let $F_{k,L}(d)$ be the fixed-aspect $n\to\infty$
limit of (4) multiplied by $n^{p_k}$. Then on
$\Re d>d_0,\ |\Im d|<(3/2-\epsilon')\lambda$
it exists holomorphically with the discrete expansion
H (5) for

$$
e^{\gamma_k d} F_{k,L}(d),\qquad
       \gamma_k=\nu(p_{k+1}-p_k)=4k+10/3,\quad L=(M+4)h.       \tag{5}
$$

As in H, coefficients are bounded on this range with a small
sector margin. The finite spectrum in the expansion, including
the polynomial degrees, is independent of $d$, and may depend
on $k,h$.

Indeed in R §3 shift the common $j_\ell$ by
$-2k(1-e)\sinh(3a/2)/\sinh(4a)$ as in P, keeping R's
unchanged moving source. The scalar term $F_T$ coming from
the linear number of sites is additive, hence has the constant
required to cancel $B^{2n}$ and the static constants of P.
Use $N^{-5/48+p_k}$ in place of $N^{-5/48}$ in H §4.
The resulting conversion to $F_{k,L}$ contributes a fixed
nonzero constant and $e^{-\nu p_k L}$ by (4) and P.
At order zero in R §4 use

$$
h_\ell^0=(1+3k)(e-1)/4,\qquad
 h_\ell=h_\ell^0+3(e-\cos(p'W))/4
$$

where $p'$ is R's frequency. The same two quadratic sums
therefore give
$\log(\mathcal P_T^{(k,W)}/\mathcal P_T^{(k)})
  =-\gamma_k (T/2-W)+O(1)$.
The cross remainder with the static source has the same
residue expansion H (6), since its extra transform is rational
in the same exponential variable with faster high-frequency
decay. Consequently H (13) holds after changing $10/3$
to $\gamma_k$ and allowing the functions $c_*,b_1,b_2$
to depend on $k$. The extra $e^{-\nu p_k L}$ is itself
of the form allowed in H §3.3.

In the field the sole changes are the static left tail and
the replacement of $1/2$ by $(1+3k)/2$ in H (16).
The first possible new offset is $5/2$, beyond all
endpoint contours. The crossing pole stays far from this
static chart. In the middle use slope $2+3k/2$ instead
of 2 in H §4.2, and the same slope for the right-cell
majorant in H §5.1. On the right cell the adverse integral
is still bounded by a fixed multiple, depending on $k$,
of the first moments of the damped particles there. On
the middle interval the loss against the squared charge is
$O_k(L)$ as before. Pair kernels, volume damping and
Fock factors are unchanged. H §5.2 thus verifies H §3
with a compact middle operator allowed to depend on $k$.
This gives (5). Without the moving insertion the same
fixed-aspect limit at $s=0$ is P (2).

## 4. Transfer to the half-plane

For real $0\le s\le s_0$ and $N/n$ sufficiently large,

$$
|U_{k,N,n}(\zeta)-U_{k,n}(\zeta)|\le C_k (n/N)^p.            \tag{6}
$$

Indeed the unrestricted cylinder rail on any subinterval
has upper bound $C(1+a s^{1/\alpha})^{-p}$ for length
$a$, by H §1. When $n s^{1/\alpha}<1$ the same induction
uses $s a^2 N^{-p}\le C(n/N)^p$ directly. These are
positive partitions, so imposing the fixed screening paths
can only decrease them. By (2) we may therefore discard
archives with any lifted diameter $\ge N/4$ at the cost
in (6). Discard also rail arches of diameter $\ge N/4$
or off the native lift. Mark one such arch and drop all its
interactions with the two exterior lists and screening paths,
as well as between the lists, as in H §1. The cost for
each fixed archive is $C(n/N)^p$ before the normalization
by the archive mass. Use (2) again. The residual
configurations are identical by projection, proving (6).

At $\zeta=0$ use P and (6) to obtain the asserted limit,
positive by the lower bound in AA. For the small open
sector use ../deformation/sector.md with the fixed paths
forbidden and (2). The family $U_{k,n}$ is locally bounded
there. By (6), every two subsequential limits agree for
real $d>d_0$, taking $n\to\infty$ before $L\to\infty$.
Here each index $n$ can be used, by choosing $N$ in
the required congruence class. The small variation of
$\zeta$ in the $W$ parametrization vanishes locally and
causes no change by normality. This gives convergence by
the identity theorem. Apply H §2 to (5): agreement on this
real interval kills all growing and oscillatory terms of the
finite discrete expansion, and its coefficient at base 1
and degree 0 is bounded and holomorphic on the entire indicated
$d$-range. Undoing $e^{\gamma_k d}$ gives (1).
