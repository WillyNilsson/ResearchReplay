# Exact positivity at the nearly horizontal endpoint

Working note. Use the notation of dimers.md. Consider any ordered finite subset $S$ of flat pure wall ports, any collection $A$ of simple arches in the supporting honeycomb half-plane joining members of $S$, and weights $h_\gamma=\rho^{|\gamma|}$. A compatible system $M\subseteq A$ has disjoint closed intervals between endpoints and disjoint interior paths. Let $u(M)$ count the members of $S$ not in any of those closed intervals. For $e\in\{0,1\}$ put

$$
F_{S,A}(t)=
 \sum_{M\text{ compatible}}(1+t)^{u(M)}
 \prod_{\gamma\in M}[-\eta t(1+t)^e h_\gamma].
$$

The case $e=1$ is the added-row chord with variable $B=1+t$, and $e=0$ drops one $B$ factor per excursion. A contiguous list is the physical version. The ports of a noncontiguous list are counted in their own order, so unchosen sites have no $B$ cost.

**Claim.** Every coefficient of $F_{S,A}$ is nonnegative, simultaneously for arbitrary admissible families. This also holds if each arch receives an individual multiplier in $[0,1]$, by thinning. At positive $t$, deleting admissible arches increases the polynomial coefficientwise. For the growing scaling variable $s=(1-B)n^{3/4}$ this proves the signs of every Taylor coefficient at zero, even after imposing arbitrary fixed obstacles or two remote marks. It does not by itself prove complete monotonicity at $s>0$.

## Emission identity

Work first in a convex pure cap containing all ports, using all arches there. Use $e=1$ throughout the emission proof and write $L=\eta t(1+t)$, $G=1+t$. For a list $J$, $F(J)$ always sums over all compatible arches, including compatibility with all previously fixed paths. An expression with multiple $F$'s is evaluated on mutually disjoint systems, not by multiplying their numerical values.

For $i$ the first site in $I$ use the ordinary rightward emitter of dimers.md, multiplied by all compatible systems on $I\setminus i$ with weights $G$ per unconsumed site and $-L$ per arch, as well as all older fixed data. The signed identity is start minus exits minus collision blocks. A blockage against a visible arch $ab$ (in emission order $i<a<b$) is canceled by the child having fixed chord $ib$, reversed emitter $a$, and extra multiplier $L$. The intervening sites strictly between $a,b$ are inactive, being swallowed originally. Sites beyond $b$ still carry their compatible systems. Inside $ib$, the current emitter $a$ has active list consisting of the sites strictly between $i,a$, in the reversed order. As in dimers.md the only possible contacts concern the immediately enclosing fixed chord (the cancellation in reverse) and the interior system. The contact phase ratio is exactly canceled by the alternating $g,\bar g$ projections. This gives a finite tree. Exits to sites unchosen on the original list are nonpositive terms in the signed identity. At depth zero this uses convexity and at positive depth only the flat portion inside the newest chord is accessible. Any chosen site swallowed by an earlier arch and still visible is behind the current emitter, so its coefficient is zero.

To check the surviving terms it is convenient to group each chosen exit $i\to b$ with all child subtrees having the same added chord. Suppress every unchosen exit in this computation, keeping them separately. By induction on list length the remaining algebraic contribution, divided by the current multiplier, has the form

$$
F(I\setminus i)-C\sum_{b\in I\setminus i}h_{ib} F(I_{>b}),
 \qquad C=\eta G.
$$

Here $h_{ib}$ indicates full path integration with all earlier and later compatibility retained. Indeed for each fixed chord the coefficient multiplying $h_{ib}F(I_{>b})$ is

$$
-\eta G F(I_{(i,b)})+
 L\sum_{a\in I_{(i,b)}}\Big[F(I_{(i,a)})-C\sum_{d\in I_{(i,a)}}h_{da}F(I_{(i,d)})\Big].
$$

The direct exit consumes an unpaired site $b$ which carried the extra $G$. A selected site $b$ swallowed by a spectator cannot be an exit by planarity. Since $F(J\cup a)=G F(J)-L\sum_{d\in J}h_{da}F(J_{<d})$ by its last-site recurrence, the bracket is exactly $[F(I_{(i,a]})-F(I_{(i,a)})]/t$. Hence the coefficient is $-\eta G F(I_{(i,b)})+\eta G[F(I_{(i,b)})-1]=-\eta G$.

For $e=1$ we obtain exactly

$$
\frac{F(I)-F(I\setminus i)}t =
 \sum_{\text{all unchosen exits}} \lambda
 L^{\mathrm{depth}}\,
 h_{\text{fixed paths and exit}}\,

 F(\text{remaining lists}).
$$

For a contiguous list all terms at positive depth vanish, so the expression reduces to the depth-zero exterior flux with $F(I\setminus i)$ evaluated after removal of its path.

## Induction

The constant coefficient is 1. Assuming the result for all coefficients of degree below $k$, for the same degree $k$ induct on list length. Deleting any one arch adds $L h_\gamma$ times the polynomial on the residual list obtained by removing the entire closed span of that arch. Only admissible disjoint paths that do not cross this removed span are allowed. This is a subfamily of the original kind. Hence the deletion increases the degree $k$ coefficient by induction on degree. It suffices to use the full cap. The first term $F(I\setminus i)$ is positive coefficientwise by the length induction. Each unchosen exit term in the emission identity uses at least one lower degree thanks to the outside factor $t$. The remaining lists merge into one admissible list with a restricted subfamily: forbid all arches between lists and all intersections with fixed or exit paths. Thus the induction applies by positivity of all displayed multipliers. Infinite collections follow by increasing finite subsets inside caps, since the total arch mass per chosen pair is finite.


Finally, $e=0$ replaces each factor $-\eta t(1+t)$ by $-\eta t(1+t)+\eta t^2$. Expand by the compatible subsystem receiving the positive correction. For each fixed such subsystem the residual polynomial is of type $e=1$ with all its forbidden intervals removed as above. This proves the $e=0$ case as well.
