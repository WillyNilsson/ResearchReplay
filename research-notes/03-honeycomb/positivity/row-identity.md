# Two formulas for one row

This finite identity explains an obstacle to complex continuation. It does not need the recent asymptotic results. Use the flat wall and the right and left fluxes in [the negative dimer note](dimers.md). Take a consecutive interval of ports numbered from 0 to $n$ on the supporting wall of a convex disk, in the positive boundary order. Put $\eta=2\cos(3\pi/8)$, $p=1-B$. Let $X_{ij}$ denote the formal sum of arches $i\to j$ with weights $\eta\rho^{|\gamma|}$. In all products discard configurations with a shared vertex or port. Let $F(i,j)$ be the sum over sets of disjoint arches strictly between $i$ and $j$, with their boundary intervals mutually disjoint. Give each chosen arch the extra factor $Bp$. Give each site outside all closed arch intervals the factor $B$. The notation also makes sense in reverse order. Thus an empty list of ports gives 1.

A direct split at the first port gives the side-to-side row sum
$$
 F(-1,n+1)=B F(0,n+1)+Bp\sum_{b=1}^n X_{0b} F(b,n+1).
$$
A second expression is
$$
 F(-1,n+1)=B\left[\mathcal E_0 F(0,n+1)+\sum_{b=1}^n X_{0b} F(b,n+1)\right].
$$
Here $\mathcal E_0$ inserts a chord from 0 to an exit outside $[0,n]$, with its critical weight multiplied by the rightward flux coefficient at the exit. In general $\mathcal E_0 F$ is a sum of row partition functions in the domains remaining after the chord. The usual convexity assumption gives nonnegative exterior fluxes with total mass $1-\sum_{b=1}^n X_{0b}$ after summation. The polynomial formula itself allows nonconvex disks with the appropriate signed fluxes.

## Verification

Emit rightward from 0 with spectator list $F(0,n+1)$. At a spectator block on $ab$, $0<a<b$, subtract the leftward emission from $a$ with $0b$ in place of $ab$. Use the multiplier of the original spectator, so the new chord carries $Bp$ in addition to the normalization in $X$. The spectator lists inside $(0,a)$ and $(b,n+1)$ are retained. The slots in $(a,b)$ are empty and carry no weight. The tripod phases match by $g=q\bar g$ in the flux convention of the dimer note. The new active point is inside the chord $0b$. Its other possible blocks are against its own interior list. Apply the reflected rule to each of those blocks, repeating until the interval is empty. The outer enclosing chord always absorbs exactly the parent block. Earlier enclosing chords and exterior spectators are inaccessible by planarity. The left emission can exit to the right of $a$ inside the enclosing chord only with coefficient zero.

For precision the resulting polynomial recursion is as follows. A boundary exit at $b$ requires a skipped site there, giving $B$. With $X_{ib}$ and the outer tail stripped away, collect the direct exits and the starts and interior descendants of the exchanged tripods under $H(i,b)$. For $i<b$ this gives
$$
 H(i,b)= B F(i,b)+Bp\sum_{i<a<b}
 \left[F(i,a)-\sum_{i<d<a} X_{da}F(i,d)H(a,d)\right]
$$
and for $i>b$ use the reversal. All factors here are subject to disjointness with the enclosing configuration. There are no unspecified block terms. In particular
$$
 F(0,n+1)=\mathcal E_0F(0,n+1)+\sum_{b=1}^n X_{0b} H(0,b) F(b,n+1).
$$
On every shorter interval $H=B$ by induction, starting with adjacent slots. The inner sum in brackets then becomes $B\sum_{i<d<a} X_{da}F(i,d)$. Splitting $F(i,a+1)$ according to its last site gives
$$
 p\left[F(i,a)- B\sum_{i<d<a} X_{da}F(i,d)\right]= F(i,a)-F(i,a+1).
$$
Telescoping proves $H(i,b)=B$. Substitution gives the stated second expression.

## Why this has not settled the analytic estimate

The second expression would imply $|F|\le1$ on $|B|\le1$ by induction if the nonnegative exit weights persisted in every slit domain. The slits need not be convex. Exit phases in them depend on the lifted boundary angle. The absolute-value induction therefore lacks a necessary sign estimate. The positive real segment $0\le B\le 1$ follows separately from the first recursion and the rightward half-plane arch bound.
