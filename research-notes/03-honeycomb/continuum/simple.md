# An approach to simple subsequential limits before identifying the range

Working draft, conditional on the imports in `ordered.md` and `trace.md`. The aim here is to remove a potential topological obstruction to identifying a Loewner process. Simplicity is a separate issue from a proof of conformal invariance.

Write $\mu_R$ for the free-height, free-terminal bridge measure of (4) in `trace.md`, scaled spatially by $R$ and normalized by $R^{-\alpha}$, $\alpha=3/4$. It has mass bounded above and below by positive constants. Auxiliary estimates below hold in any one lattice normal projection used as vertical. We use PC for *Critical honeycomb chords with prescribed boundary endpoints*, MC for *Mass and covering exponents for fixed-length honeycomb walks*, FB for *Uniform marked-polygon estimates and sharp finite bridge moments*, RL for *Renewal and changes of law for critical honeycomb walks*. The additional imports are FB Theorem 1.1, RL Proposition 2.4, PC Proposition 6.2 and *Radial transfer estimates and polygon length laws for honeycomb walks*, Theorem 12.2. These recent estimates have not been independently verified here.

## 1. Variable-scale turns

There is a useful scale-local version of (1) of `ordered.md`. For a chain of pieces with specified spans in dyadic ranges $H_i$ (use $1+\text{span}$ and bin bounded spans together), put $s_i=\min(H_i,H_{i+1})$ and probe at turn $i$ to $q_i\le c_1 s_i$, with a good stop required to be below $c_2 s_i$. Then, up to $C^m$ for $m$ pieces, the bound is

$$
\prod_i H_i^\alpha\ \prod_{i<m}s_i^{-\alpha}
  \prod_{i<m}(s_i/q_i)^{\alpha(\mathbf1_{\rm GG}-\mathbf1_{\rm BB})}.
\tag{1}
$$

An M piece retains an independent normalized middle bridge measure $H_i^{-\alpha}\mathcal R$ up to height $C H_i$, for bounds uniform in all remaining variables. Bounded-scale turns can be left unprobed and their two empty probes called G. If one uses $q_i=\zeta s_i$ with $0<\zeta<c_1$ and this rounds below one, both probes may again be empty and called G. The GG factor then costs at least a constant after including $s_i^{-\alpha}$. In this convention a Z piece always has B at both ends.

To verify (1), use the already bounded $K_N$ and the tag proof of `ordered.md` at each turn separately. The first-hit line is a sufficiently small fixed multiple of $s_i$ from the junction. The return checkpoint $s_0$ inside a bad jump is a fixed smaller multiple of $s_i$. A distinct bad jump of dyadic height $u\ge c s_i$ has weight scale $u^{-\alpha}$, and summing the tag dyads costs $C(1+\log^+(u/s_i))$ per tagged end, by (3) of that note. Thus for an unshared jump the entire sum costs at most $C s_i^{-\alpha}$. A shared jump of a piece of scale $H$ is of scale comparable to $H$. At its two ends use the geometric mean of the two tag gains. The cost is at most

$$
C H^{-\alpha}(1+\log^+(H/s_l))(1+\log^+(H/s_r))
 \le C H^\alpha s_l^{-\alpha}s_r^{-\alpha}.
$$

This exactly fits the piece and two bad-end budgets. At a BG turn the designated test incorporates the entire designated birth if it is early; otherwise the birth cost cancels the preceding ordinary test. At BB the remaining worker birth costs $C q_i^\alpha$ after summation. The other costs are unchanged. This proves (1), including simultaneous middle restrictions. For bounded leaves the crude bounded mass suffices, with a bounded number of local endpoint choices. A zero-length retreat at a port has mass one in this estimate.

Two further middle restrictions will be used. For a normalized middle with scale $H$, an endpoint constrained to an arbitrary strip of width $w\ge1$ in the plane costs at most

$$
C\min(1,(w/H)^\alpha).
\tag{2}
$$

It suffices to sum over all numbers $n$ of irreducibles. For $n\ge1$, the chance of a displacement in any strip of width $w$ is at most $C\min(1,w n^{-1/\alpha})$. One way to see the uniformity in direction is the proof of PC Proposition 6.2, equation (6.5): the one-dimensional projected characteristic function has modulus at most $\exp(-c|u|^\alpha)$ near zero, for every unit vector, with a uniform neighborhood and constant. Integrate there against the compactly supported Fourier transform of a rescaled squared sinc that is bounded below on the width-$w$ interval. Summing this bound in $n$, including the atom at $n=0$, costs $C w^\alpha$. The normalization and unrestricted bound prove (2).

The second restriction is a length cap $L\le \lambda H^{4/3}$. Its cost is at most

$$
C(\lambda^{9/16}+H^{-\alpha}).
\tag{3}
$$

Indeed the renewal sum over all heights tilted by $e^{-L/x}$ equals $(1-\mathbb E_\nu e^{-L/x})^{-1}\le C x^{9/16}$ for $x\ge1$, by RL Proposition 2.4. Use $x=\max(1,\lambda H^{4/3})$. Bounded local recodings change the right side only by a constant factor. The uniform shifted interval bound for height already follows from $B_j$.

## 2. A tree with scale control

Use this variant of the tree in `trace.md`. At an expanded bridge of span $h$ split at a largest reverse change if that change is at least $h/12$. Otherwise choose an independent uniform lattice level in the middle third. If crossed once, split there with an empty middle retreat. If crossed more than once, take the last minimum after the first visit to the line (orient the parent upward), and a maximum before that minimum. This is MC Lemma 7.2. All children are weak bridges. Write $a,d,c$ for their spans in chronological order. Then

$$
h=a-d+c,\quad d\le a,c\le h,\quad \min(a,c)\ge h/12.
$$

For a small middle leaf with $1+d$ on dyadic scale $D<h/24$, a specified decomposition has trial probability at most $CD/h$, since the chosen line must be in the retreat interval, or the prescribed single-crossing line. This is a probability on trial choices **for a given input path**. We use upper bounds for the expected number of witnesses in this tree; if a bad path gives a witness for every trial, the same bound applies to the path event. All expansions below occur at macroscopic span in the iterated limit, so lattice roundings are harmless. At fixed finite $R$ a deterministic tie convention at extrema and stopping at bounded span specify the tree. Each actual split has shorter path pieces except for the empty child.

A witness keeps a rooted subtree of expanded nodes and all their children; all unexpanded children are leaves. Its chronological frontier is an alternating chain. The logarithmic decrease budget of the witness is

$$
\Lambda=\sum_{v\to w:\ v,w\ {\rm expanded}}\log(h_v/h_w).
$$

For an integer $J\ge1$, consider witnesses with $\Lambda\le C_0 J$ and at most $C_0 J$ expanded nodes that have either zero or more than one expanded child. Suppose $k$ is the number of expanded nodes. All constants in this section may depend on $C_0$. There are two elementary counting facts.

* At $k\le A J$, the total bound from (1), using $q_i=c_1s_i$, is at most $C_A^J$ after normalizing the input by $R^{-\alpha}$. This includes summing all the choices of tree, records, types, height dyads and trials. Extra independent gains imposed uniformly in the remaining data can be retained.
* For $k=\lceil A J\rceil$ and $A$ sufficiently large the total is at most $e^{-J}$ in $\limsup_{R\to\infty}$. Here no extra restrictions are needed.

For the first fact, the dyads of the internal spans are nonincreasing down the tree; the sum of their integer drops is $O(J+k)$. Composition counting therefore costs $C^{J+k}$. Tree shapes, bounded recodings and M/Z and G/B choices cost $C^k$. Outer leaf dyads are comparable to the parent. There is a free dyad only for a small middle leaf. If the frontier scales are $H_1,\ldots,H_m$, the logarithm of $(\prod H_i/\prod s_i)$ is

$$
\tfrac12\log(H_1 H_m)+\tfrac12\sum_{i<m}|\log H_i-\log H_{i+1}|.
$$

Its variation part is at most the sum of all the parent-child log drops by a depth-first tour of the tree, with $O(k)$ rounding cost. Consequently the first two products of (1) are at most

$$
C^{J+k}R^\alpha\prod_{\text{small middle leaves }i}(h_{\rm parent}/H_i)^\alpha .
$$

The trial probabilities for these leaves give the reverse ratio with power one. Their dyads therefore sum geometrically, retaining e.g. half of the positive saving $1-\alpha$ if a smallness restriction is imposed. Other trials can be summed at cost one since the prescribed frontier and tree fix the internal cuts; no trials outside the witness are specified. This also proves the same preliminary bound for all $k$, before the next improvements.

For the second fact, put $T=k/J$. Except for $O(J+k/\sqrt{T})$ nodes, each expanded node has one expanded child and that child's relative span drop is at most $T^{-1/2}$. Thus its two other children are leaves comparable to the parent and their spans differ by at most $C h/\sqrt T$, by the same height identity used for (5) of `trace.md`. These are disjoint pairs covering all but $O(J+k/\sqrt T)$ leaves. Choose $q_i=c_1 T^{-\beta}s_i$ with fixed small $\beta>0$. If at least one quarter of all leaves are M, at least $k/6$ of the close pairs contain one, for large $T$. Integrate its shifted residual height to get $C T^{-\alpha/2}$ per such pair, against at most $C^k T^{2k\beta\alpha}$ from the turns. The pairs are at macroscopic scale for fixed $J,k$ as $R\to\infty$, since $\Lambda\le C_0J$. If there are fewer than one quarter M, use $\#\mathrm{BB}-\#\mathrm{GG}\ge k-O(1)$. Taking e.g. $\beta=1/50$ gives a bound $C^{J+k} T^{-c k}$. Take $A$ large. A witness exceeding the cutoff $k=\lceil AJ\rceil$ can instead be truncated on reaching the cutoff, provided the same decrease and branching budgets hold for that prefix. Below we only take prefixes of a single spine, or of a spine with at most $C J$ added side branches. Their prefix budgets hold with an enlarged absolute $C_0$.

## 3. No flat germs

Here is the useful geometric event. On a continuous path there is a point $v$ at some time strictly inside the path. On both sides in time the path reaches distance $r_0$ from $v$. For each $u_j=r_0 2^{-j}$, $1\le j\le J$, the portion between its first exits on the two sides from the radius-$u_j$ ball about $v$ lies in a strip of half-width $w u_j$ about some line through $v$. Call this a flat germ over $J$ scales. The choice of $v$ and the lines is unrestricted. A one-sided version using only the inward portion is allowed at an endpoint of the whole path.

At a fixed $r_0>0$, with $w$ sufficiently small independently of $J$, the probability of such an event tends to zero as $J\to\infty$ in any subsequential bridge limit. We give first the estimate for paths on which at least $J/2$ of the lines have unit direction with absolute vertical component at least $1/4$. The others will be handled by changing the exterior direction. The estimate concerns large $J$; constants can depend on $r_0$, and $r_0$ may be restricted to a countable decreasing sequence. In lattice units the radii below are $R u_j$.

The line directions at adjacent scales differ modulo $\pi$ by $Cw$, since an exit point for the smaller scale belongs to both strips. Rounding directions on a mesh comparable to $w$ therefore costs at most $C w^{-1} C^J$ possibilities, independent of $R$. Enlarge the permitted width by a fixed factor. At an aligned scale the vertical displacement at either first exit is at least $c R u_j$, with $c>0$ absolute. If only one third of the directions are aligned the argument below is unchanged.

Follow the tree down a spine whose nodes contain the time of $v$. At a cut time choose an incident child of nonzero span which continues to that time. Descend until its span falls below $c' R u_J$, with $c'$ sufficiently small. A node containing $v$ of height at most $c' R u_j$ is entirely inside the corresponding flat portion at an aligned scale, for otherwise it includes one of the first exits. For that scale take the first such node on the spine. If its span is comparable to $R u_j$ with a fixed sufficiently small lower constant, select it. If it is smaller, the last drop must have been into a small middle child, because outer children have at least $1/12$ of the parent span. The preceding outer sibling ends at the near end of that small middle child. Its terminal point is at vertical distance at most the small child's span from $v$. Descend down that outer sibling following its last children until its span is at most $c'R u_j$. As the outer sibling of the parent has span at least a twelfth of that parent, this produces a node comparable to $R u_j$. Both this node and the intervening portion of the small child are inside the flat portion: the sum of their spans is less than the vertical displacement at either first exit. This is an auxiliary branch for this large drop. Use the same auxiliary branch for every skipped scale at that drop. For an original endpoint simply follow the first or last children throughout, with no possible skip.

The spine and auxiliary branches require a budget $C(r_0)+C J$ for $\Lambda$ and $O(J)$ branch or terminal nodes. Indeed the main spine costs $\log(C/u_J)$ up to an absolute constant, excluding the final step if it is a tiny retreat leaf. For a skip from $H$ down to $d$ the auxiliary branch costs at most $C+\log^+(H/\max(d,c''R u_J))$, since it stops within a fixed factor of the smallest skipped scale and follows outer children only. Summing over skips telescopes up to $O(J)$. The final tiny retreat can remain unexpanded. Among the selected scales keep a subcollection of $c_0 J$ scales separated by a large fixed number of dyadic steps. The selected nodes have span comparable to $R u_j$ with absolute comparison constants, so they are distinct. At each selected node retain one comparable outer child as a flat leaf off the continuing branch. On the main spine, if the continuation is into a middle child and the left outer one is needed as an auxiliary branch, choose the right outer child. Otherwise take an available outer child. On a terminal selected node perform this one extra split. Thus the retained flat leaves are disjoint and each has span comparable to its assigned radius. All constants are independent of $w$ when $w$ is sufficiently small.

Refine each retained flat leaf once by the same split procedure. This adds $O(J)$ to the budgets. If the resulting retreat is smaller than $w^{1/4}$ times its parent, its placement and scale factors leave a net saving at least $w^{(1-\alpha)/8}$ after summing the small dyads. Otherwise its two incident turns join spans at least $c w^{1/4}$ times the assigned radius. Set $q_i=c_1 w^{1/4}s_i$ at just the first of those two turns and use $q=c_1s$ at other turns. If both incident pieces are Z, BB gives the gain $w^{\alpha/4}$. Otherwise an M middle must have perpendicular displacement at most $C w R u_j+O(1)$, since it lies on the flat subarc apart from bounded recodings. The prescribed direction comes from the already counted list. Estimate (2) gives $C w^{3\alpha/4}$, paying the worst GG loss $C w^{-\alpha/4}$. These gains are simultaneous because the selected triples are disjoint and the middle estimates are uniform.

For accuracy about witness size, first grow the skeleton of the spine and its auxiliary branches without these final refinements. If it exceeds $A J$ internal nodes use the cutoff bound in §2. Otherwise the refinements add only $O(J)$ nodes. The first counting fact then gives an upper bound

$$
e^{-J}+C w^{-1} C_A^J w^{c_1' J}
\tag{4}
$$

for the $\limsup_R$ mass of the event, for a fixed $c_1'>0$. Possible assignments of selected scales to nodes do not cause a factorial: the scale of a selected node is fixed up to a bounded number of dyads by its span label, so marking a subset and recording these bounded choices is exponential. The branch/truncation labels and all other choices are also exponential in the budget. The omitted fixed additive cost $C(r_0)$ can be absorbed for sufficiently large $J$. Choose $w$ small after $A$.

The same estimate applies to a limiting flat germ with a sufficiently smaller width, by uniform convergence of the parametrized paths in a coupling, using radii $u_j/2$ in the approximants. Each approximating segment up to these smaller first exits is trapped inside the original interval between the larger first exits, and its positions are close to it. A fixed finite list of scales is used before taking $R\to\infty$. At least one of two nonparallel lattice normals is aligned at a positive fraction of scales, since for two directions at $60^\circ$ at least one projection has absolute size at least $1/2$ for every line. The exterior change of direction in §5 below therefore rules out a flat germ at all sufficiently small scales at any time.

## 4. A uniform fast-crossing bound and zero area

At a fixed small $u>0$ let an event require a contiguous subarc of vertical span at least $uR$ and length at most $\lambda (uR)^{4/3}$. For each fixed $0<\zeta<2/3$, taking $\lambda=u^\zeta$, its $\limsup_R$ mass tends to zero as $u\downarrow0$.

Use $J=1+\lceil \log_2(1/u)\rceil$. Such a subarc contains an entire tree node of span at least $c uR$. To see it, descend until it is no longer contained in a single child. Its intersections with the outermost of the visited children are terminal or initial subarcs and every intervening child is complete. One such portion has vertical span at least $uR/3$, by the triangle inequality for oscillations. In a prefix of a weak bridge with this span follow first children until the span first falls below, say, $uR/6$. The whole resulting node is inside the prefix, since the prefix reaches a level more distant than the height range of the node, which has the very same starting endpoint. Its span is at least $uR/72$. For a suffix use last children. This gives a witness on a single branch with logarithmic decrease $O(J)$. If that branch exceeds $AJ$ expanded nodes use §2's cutoff estimate.

At a retained node of height $H\ge c uR$, expand both outer children through a fixed number $d$ of levels, leaving middle retreats as leaves. This yields $2^d$ outer leaves at scales comparable to $H$ (constants may depend on $d$) with one intervening retreat at every consecutive pair. Take disjoint triples of consecutive outer, retreat, outer leaves. They all meet the length cap. If the retreat is smaller than $\lambda^{1/4}H$, retain the small retreat saving $C_d\lambda^{(1-\alpha)/8}$ after summation. Otherwise set $q_i=c_1\lambda^{1/4}s_i$ at one of its turns. BB or an M middle gives a gain by the same allocation as for (4), now using (3). The largest length cap relative to the incident scale to the $4/3$ power is $C_d\lambda^{2/3}$, so even after a GG loss the resulting improvement is $C_d\lambda^{(2/3)(9/16)-\alpha/4}$, up to a term vanishing at fixed $u,\lambda,d$ as $R\to\infty$. Each triple thus gains at least $c_d\lambda^{c_3}$ in the sense of an upper multiplier $C_d\lambda^{c_3}$, for an absolute $c_3>0$.

The original spine costs $C_A^J$. This base **does not depend on $d$**. In the appended finite subtree, every outer height is comparable to $H$ within a factor depending only on $d$. Internal height label sums there have $C_d$ possibilities per node, and the added contour log variation, except for small middle leaves paid by placement, is at most $C_d$. This gives an upper bound

$$
e^{-J}+C_d C_A^J\lambda^{c_3 2^{d-1}} .
$$

Choose $d$ large after fixing $\zeta$. This proves the claimed estimate. The tree argument is applied to an event defined only through the path, so the trial choices can indeed be integrated as in §2.

By FB Theorem 1.1 the total length divided by $R^{4/3}$ is tight in the free-height bridge ensemble, since $\sum_{h\asymp R}h^{13/12}=O(R^{\alpha+4/3})$. For horizontal control transfer the short-subarc event to the other projection by §5. Outside a small exception, every Euclidean move of size $u$ in scaled units consumes at least $c u^{4/3+\zeta}R^{4/3}$ steps. Covering by consecutive moves of this size uses $O(M u^{-4/3-\zeta})$ disks on the event of total length at most $M R^{4/3}$. At convergence of the ranges these disks can be enlarged to twice their size, with a negligible adjustment for the lattice spacing. For fixed $M$, the total area tends to zero as $u\downarrow0$. Then take $M\to\infty$. Every subsequential bridge range has zero planar area almost surely.
