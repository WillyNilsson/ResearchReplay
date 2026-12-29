# DCS positivity for negative adjacent arch polymers

Working note. Regular critical honeycomb weights $\rho$, $\phi=3\pi/8$, $\eta=2\cos\phi$, $q=e^{i\pi/4}$. In a simply connected finite convex pure wall disk $D$ choose a subset $S=\{1,\ldots,n\}$ of ports on one straight wall in counterclockwise order (arbitrary unchosen ports between them). A polymer is a simple arch $\gamma:j\to j+1$ for two consecutive **chosen** ports. Distinct polymers conflict if sharing a vertex or port. For any collection $\mathcal A$ of such polymers put

$$
\Xi_t(\mathcal A)=\sum_{M\subseteq\mathcal A,\ M\text{ disjoint}}(-t\eta)^{|M|}\prod_{\gamma\in M}\rho^{|\gamma|}.
$$

I claim $\Xi_t(\mathcal A)>0$ for $0\le t\le1$. This handles arbitrary arch removals and arbitrary subsets $S$. In particular one may delete base vertices and impose extra obstacles, by embedding in such a disk. With no change one may also replace each $t$ by an individual value in $[0,1]$, by independent thinning. This positivity alone does **not** yet handle the weights of unspecified-site gaps in the centered row expansion.

## Flux convention

The local parafermionic proof is (12.5) of *Radial transfer estimates and polygon length laws for honeycomb walks* (RT). Remove a common phase so the chosen wall has normal angle zero, and lift the other exterior angles into $[0,2\pi]$. From a chosen root $u$ emit the DCS signed prefix, carrying fixed mutually disjoint spectator chords between other boundary ports. At a first hit of a spectator chord write down the block term of RT. The identity says that spectator mass alone equals the sum of exit terms plus all spectator blocks. Each term is also multiplied by the weights of all other spectators. Self-blocks cancel in pairs unchanged. For a collision tripod with roots $i<j<k$ on this wall the block phases for active $i,j,k$, respectively, have ratio $1:q:q^2$, and their moduli are equal. A different active placement is obtained by concatenating its two other branches through the central vertex. Their remaining spectators are unchanged, so the cancellation works before any path sums. A possible sharing at a starting vertex would be covered by the same local rule; distinct ports of the chosen flat wall have distinct inner vertices.

Use the real part after multiplying by $g=1+i\cot\phi$ for rightward emission, and by $\bar g$ for leftward emission. On the flat wall the coefficient is $\eta$ in the preferred direction, zero otherwise. For a rightward initial emission, the coefficient $\lambda_R(u,d)$ at any other wall or exit is nonnegative, since it is $\Re(g e^{i\beta(\theta_d-\pi)})$, $\beta=3/8,\ 0\le\theta_d\le2\pi$. For a port behind $u$ on the same base use $+i\phi$ instead. The leftward formula is reflected, though only base exits are needed after the initial emission. The crucial equality

$$
g=q\bar g
$$

means that a rightward block from $i$ against chord $jk$ cancels a leftward block from $j$ against $ik$ when the two identities are subtracted. Equivalently a leftward block from $k$ against $ij$ cancels a rightward block from $j$ against $ik$.

## Exact emission expansion

Take all available polymers. The initial state has active site 1 facing right and remaining chosen list $2,\ldots,n$. Take the signed sum of DCS identities, written start minus exits minus blocks, over all disjoint dimers (polymers as above) on this remaining list. For clarity all terms in this argument refer to disjoint **path** sums with one sign $-t\eta$ per dimer. Add descendant states as follows.

* A current state has a chosen interval with an active end $i$ and remaining sites on its inside, facing towards them. It has a list of nested fixed exterior chords specified by their endpoint pairs, and possibly further disjoint dimers outside the interval. Its coefficient besides all path weights and dimer factors is $(t\eta)^p$ where $p$ is its depth. The depth counts fixed enclosing chords. The initial state has depth zero.
* Order the interval in the direction of emission for this step (so it may be right-to-left). For **each** nonadjacent prospective exit $b$ on the chosen list, let $a$ be the preceding chosen site. Create a child state with new enclosing chord $ib$, active $a$ facing back towards $i$, and active interval from $a$ down to the first chosen site after $i$, inclusive. Chosen sites strictly beyond $b$ carry arbitrary mutually disjoint dimers, along with all older exterior dimers. Include all disjoint dimers on the remaining interior sites as usual. Sum the child's identities with the positive extra factor $t\eta$.
* A block against an inner dimer $ab$ appears exactly against the child's block at its newly enclosing chord $ib$. The coefficients are opposite because of the removed $-t\eta$. The block against the immediate enclosing chord is the parent cancellation in reverse. No other spectator can be hit, by planar separation. In particular any unchosen ports between $a,b$ carry no dimers, and the active $a$ is next to $b$ on the **chosen** list.

After this cancellation only starts and exits remain. Consider one state and an interior exit to a chosen $b$ other than the nearest one. Write $X$ for the residual sum with $ib$ fixed, $a$ unpaired, and arbitrary other compatible dimers (including all old exterior data). If there is a site $d$ preceding $a$ strictly between $i$ and $a$, write $Y$ for the same sum with $da$ fixed as a chord, leaving out its dimer factor. Otherwise put $Y=0$. The contribution divided by the state multiplier is

$$
-\eta(X-t\eta Y)+ t\eta X - t\eta^2Y=-\eta(1-t)X .
$$

These are exactly the parent's exit, the child's start, and the child's adjacent chosen exit. The latter is the only adjacent exit used in this simplification. This accounts once for every start other than the initial one and all chosen exits except the initial adjacent exit. The initial start minus $t\eta$ times that adjacent exit gives $\Xi_t$, with a further term $-\eta(1-t)$ times its residual sum. For $n=1$ there is no adjacent term. All exits to unchosen ports retain nonpositive coefficients in start-minus-exits. Below depth zero they must be on the chosen wall inside the enclosing chord, hence have the indicated sign.

Consequently $\Xi_t$ of the full family is a sum with nonnegative factors of terms given by (i) fixing disjoint chords, then (ii) taking $\Xi_t$ of some residual subfamily of the original polymers compatible with the fixed chords. All residual families omit the initial dimers incident to 1. In case every wall site on the interval is chosen and $t=1$, this simplifies exactly to

$$
\Xi_1(1,\ldots,n)
 =\sum_{d\notin S}\lambda_R(1,d)
 \sum_{\gamma:1\to d}\rho^{|\gamma|}\Xi_1(2,\ldots,n;\ D\setminus\gamma).
$$

Here the unchosen exits beyond the active end of a child have weight zero and the enclosing chord forbids any other nonchosen exit below depth zero.

## First zero

Follow the argument for the cylinder in *sa11*, §7. Suppose some subfamily first reaches zero at $t_0\in(0,1]$. At that time all subfamilies have nonnegative partition sums. Deleting any one polymer can only increase $\Xi_{t_0}$ by the deletion identity. Thus the full family has value zero. If the full polymer conflict graph is connected, any proper subfamily is strictly positive: an inclusion-minimal zero family could have no conflict to its complement by the same deletion identity. The emission expansion then contradicts zero because an initial nonchosen exit at positive flux and positive arch mass exists, and all its residual families are proper.

To ensure those two elementary geometric conditions, first work in a large equilateral triangular cap above a longer portion of the base. The gap between any consecutive chosen sites admits its short bottom zigzag arch. Consecutive such arches conflict at their common endpoint, and every polymer conflicts with the short one at its own endpoints. A bottom exit to the right of the last chosen site is possible with flux $\eta>0$. The trivial cases $n=0,1$ are immediate. For an original disk or any finite list of possible arches in the half-plane, take a cap containing these arches and apply the result for subfamilies there. For infinite admissible families the asserted positivity becomes nonnegativity by exhaustion whenever sums converge. Convergence holds in the half-plane by the finite total rightward mass at a fixed port and the fixed bound on the number of dimers.
