# Slit forests as individual disk coordinates

This is a finite identity for arbitrary chords and disjoint configurations, conditional only on the physical homogeneous disk and the finite exchanges/fusions of sa7 §§2 and 5.2. The projection formulas use the additional inputs of sewn.md. The family includes a prescribed slit tip and a prescribed ordinary wall site, two wall sites interacting with many slits, and either bank of arbitrarily many branching slits. All bulk edges retain the usual honeycomb weight. No asymptotic formula for these general coordinates is claimed here.

## 1. Boundary calculus

Use triangular dual vectors $U=1,\ B=e^{i\pi/3},\ A=U-B$ in center-to-center units. The triangular vertices are the face centers of the honeycomb. Each elementary triangle contains one honeycomb vertex. Its edge midpoints are the ports for that vertex. Take the horizontal period $NU$, $N\ge3$, and first use the upper half-cylinder with the wall passing through the dual vertices $jU$.

A finite cut along dual edges means splitting the crossed honeycomb edges into two terminal half-edges, one on each bank. Unless explicitly used as endpoints the resulting ports must be vacant. A prescribed path may end at either bank. The disk state of a domain records every finite family of disjoint arcs with endpoints on the boundary ports, each used vertex having weight $\rho=1/(2\cos\lambda)$, $\lambda=\pi/8$. A family has weight the product of its vertex weights, and closed loops are discarded. Fill the infinite end only for the purpose of recording the boundary matching, so different possible windings contributing the same matching are added. Use the same spin vector convention as in folded.md: a cup is $\omega=q|+-\rangle+q^{-1}|-+\rangle$, $q=e^{2i\lambda}$. Write $\Psi(V)$ for the normalized disk vector and $P(V)$ for the centered Pfaffian in this convention.

Read boundary steps with occupied domain on the left. The label of a step of lifted angle $t$ will be $3t/8$. We display labels in units of $\lambda$, so the steps

$$
-U,\ -B,\ A,\ U,\ B
$$

have labels $-3,-2,-1,0,1$, respectively. A slit tip is read as a clockwise half-turn: the two consecutive labels $r+3,r$ are in **descending** order. Initially all $N$ labels are zero. By the physical vacuum construction this state equals $\Psi(0^N)$, with $P(0^N)>0$.

Two operations suffice.

1. Attach a fresh triangle along a port of label $r$, leaving the other two ports on the boundary. The label $r$ becomes $r-1,r+1$. On spin vectors the operation inserts the splitter

$$
T|0\rangle=|00\rangle+\rho\,\omega,\qquad
 T|\pm\rangle=\rho(|\pm0\rangle+|0\pm\rangle).
$$

Indeed an unused vertex contributes one and any pair of used incident edges contributes $\rho$. By the ascending $2\lambda$ insertion rule the new vector is $\Psi$ on the longer list whenever the scalar specialization is nonzero.
2. Identify adjacent boundary ports in order $r+3,r$ across the same split edge. Apply the cap $C_*^\top$, where $C_*=|00\rangle+\omega$. Its two terms glue the edge as vacant or occupied. A resulting closed loop cancels. No new vertex weight is incurred. This is precisely the descending $3\lambda$ transpose deletion of the two rapidities.

All these rules work across the cyclic junction by choosing the linearization at the time of application, or by working with the disk diagrams directly. They preserve the physical multipath interpretation. In particular convergence for the finite modifications follows from that of the initial half-cylinder: the extra diagrams have only finitely many local choices.

We use only splitters with $r\in\{-2,-1,0\}$ and all spectator labels $s\in[-3,1]$. In the centered Pfaffian the insertion multiplier is $\sqrt2\prod_s 2\cos((s-r)\lambda)$, strictly positive since $|s-r|\le3$. On a deletion from $r+3,r$, where $r=-3,-2$, the longer Pfaffian equals the shorter times

$$
\mu\prod_s p_5((s-r)\lambda)p_6((s-r)\lambda),\qquad
 \mu=2\cos(3\lambda),\quad p_j(w)=2\sin(w-j\lambda).
$$

Every such product is strictly positive since $-1\le s-r\le4$. Thus every intermediate vacuum polynomial is nonzero by induction. The identities of sa7 may be specialized with repeated angles: after clearing these nonzero vacuum factors they are polynomial identities. In particular an interval of **four** units of angle is available in this construction.


## 2. Arbitrary forests directed by $U,B$

Let $\mathcal F$ be a finite dual forest in the upper half-cylinder. Each component is rooted at a vertex of the wall and every edge is directed **away** from its root by $+U$ or $+B$. No edge lies on the underlying wall. Assume distinct branches do not touch again and distinct components are disjoint, including their vertices. Equivalently for our construction, every vertex above the wall has at most one incoming forest edge, with the ancestry of every edge leading to the wall. In particular there is no horizontal directed cycle.

**Identity.** Read the boundary word along the wall from left to right, inserting at each root the contour of its slit tree, exploring $B$ children before $U$ children. Each forward $B,U$ contributes $1,0$ respectively, and its reverse contributes $-2,-3$ respectively. The physical vector on the cut domain is exactly

$$
\Psi(\lambda\cdot\text{word}).          \tag{1}
$$

There are no normalization factors. For example a single slit $B^h$ between two wall sites inserts $1^h(-2)^h$ at the corresponding gap. A split into several long runs, a staircase, or a branching forest uses the identical rule. The empty state still has component one.

**Construction.** Start on the horizontal line at height $HB$, strictly above the forest, with $H$ an integer. In the annular region down to the original wall use the parallelograms

$$
[x,x+U,x+U+B,x+B],\qquad x=iU+jB,\quad
          i\bmod N,\quad 0\le j<H .
$$

Split each along its $A$-diagonal from $x+B$ to $x+U$. The northeast triangle has two possible incoming edges, its north side (a forward $U$) and its east side (a forward $B$ along the forest convention). Both end at $x+U+B$. Designate the north side its parent unless that side belongs to the forest, in which case designate the east side. Both cannot belong. The parent is the edge along which the northeast triangle will be attached to what was already constructed. Rightward parent dependencies within a row have no cycles, since a cycle would require every north edge of that row in $\mathcal F$. Process the rows downwards, ordering each row with rightward dependencies first.

If the parent is north, use $U\mapsto A,B$; if east, use $-B\mapsto -U,A$. In either case immediately use $A\mapsto -B,U$ for the southwest triangle. The parent was indeed available as a port: the north parent is the south output of the row above, or at the starting wall; the east parent is the west output of the neighbor to the right. Every step uses an allowed splitter and each triangle is attached exactly once.

At this stage each unglued interior edge, now with both banks present, is exactly the **other** incoming side of a cell. In dual coordinates this gives one incoming edge at every vertex above the wall and up to level $H$, either $U$ if its incoming $U$ was prescribed in $\mathcal F$, or $B$ otherwise. These edges form a larger rooted forest $\mathcal F_*$: going backward from a vertex decreases the $B$ level or moves left, with no possible all-left cycle. The prescribed forest is closed under ancestry in this larger forest by the hypothesis on its roots. All edges on the top line were glued, all bottom edges are boundary ports.

The resulting boundary, with coincident split edges interpreted as distinct banks, is therefore the wall with the contours of $\mathcal F_*$ inserted. This can also be seen by thickening each tree a little inside the domain. At a branching vertex the traversal first takes the counterclockwise child $B$, then the child $U$ on the return, preserving the domain on the left. At each leaf the outward and return steps are consecutive, either $1,-2$ or $0,-3$, so §1 operation 2 deletes that leaf edge. Repeatedly do this at leaves outside $\mathcal F$. Since $\mathcal F$ is closed under ancestry this deletes exactly the undesired splits. This proves (1).

The argument extends to any translated wall, and to rotated or reflected copies of this lattice situation with the corresponding orientation convention. It makes no claim that an arbitrary changing direction around an unrestricted tree can be inserted into the same short interval of angles.


## 3. Varying wall heights

A second direct construction realizes arbitrary heights and straight slits on walls expressed as graphs transverse to $B$. Work in coordinates $jA+tB$. For each $j\bmod N$ choose a step $D_j=A+\epsilon_j B$, $\epsilon_j=0,1$, starting at $jA+r_jB$. Use integers $r_{j+N}=r_j+N$, so that the period is $NU$. Between successive steps join along the column $jA+\mathbb R B$, first to height $s_j$ and then to $r_j$, where

$$
s_j\ge\max(r_{j-1}+\epsilon_{j-1},r_j),\qquad s_{j+N}=s_j+N .
$$

This is an ordinary graph boundary with vertical connectors and, wherever the inequality is strict, one slit extending farther up the column. Its vector is again (1), with the step and connector labels from §1.

Indeed choose $H$ high enough that $j+H\ge s_j$ for every $j$. Starting at the upper horizontal wall, split the $j$-th step iteratively by $U\mapsto A,B$, $A\mapsto-B,U$ on the central step only. Two successive splits decrease its starting height by one. Stop on the desired step:

$$
(-B)^{j+H-r_j}\ D_j\ B^{j+1+H-r_j-\epsilon_j}.
$$

Between columns $j-1$ and $j$ seal $j+H-s_j$ adjacent $B,-B$ pairs by cap deletion. All columns are thereby filled down to the prescribed graph with exactly the specified slits. Here all labels belong to $[-2,1]$.

In particular, on letting the circumference increase these domains include all finitely many prescribed straight slit tests over a horizontal support wall, even with slit lengths or gaps large relative to the distance between the two specified wall marks. To pass to a fixed planar half-plane configuration, fix its finite modifications and fix distinct marks. Cut a period long enough to contain the modifications and marks in its middle and place no others in it. A lattice chord from either mark in any fixed ball corresponds exactly to a cylinder chord in that ball for all sufficiently large periods. For both endpoints on the wall, the omitted tail on the plane or cylinder is bounded by the ordinary planar half-plane arch tail from the first site: every simple cylinder chord has an injective lift with that starting site, and deleting the slits only enlarges the half-plane class. This tends to zero by the finite total weight (sa7 (2.2)). It is $O(M^{-1/4})$ for diameter above $M$ by sa7 §4. When a pointwise scale-normalized approximation is needed for two wall sites distance comparable to $R$, use the stronger $O(M^{-5/4})$ pointwise tail for $M\gg R$ in ../deformation/profile.md §3. For the cylinder lift the target may also be another translate, but the same $O((|j|N)^{-5/4})$ bound for its total weight, $j\ne0$, is summable. Thus the loss is $O(N^{-5/4})$ on a period of length $N$ when the unmodified central planar configuration has size $o(N)$. These last estimates use the geometric inputs of that profile; they are not needed for the finite identity.


## 4. Endpoint-specific projected formula

Every label in §2 supplies an individual port. If the boundary word is $V$ and a designated earlier port $p$ has sign minus and a later one $q_*$ plus, all other ports vacant, write $\mathbf s=\mathbf e_{q_*}-\mathbf e_p$. Its single-arc weight is $q\,\Psi(V)_{\mathbf s}$ with $q=e^{2i\lambda}$. This holds for marks on the same bank, opposite banks, an ordinary wall and a tip, or two arbitrary separated wall sites. No bulk parameter changes at the slit tips.

Here is a reduced formula particularly for two fixed wall sites with finitely many intervening obstructions. Choose any unmarked contiguous even run with a common angle (for example most of the remote outer wall), use it as the initial folded list $X$ after subtracting the common angle from all rapidities, and call the remaining list $Y$. The folded $r_i$ are zero. The same formula holds with no folded sites. Choose the signs as above in the resulting linear order on $Y$. Then

$$
H(p,q_*)=\frac{q}{P_{XY}}
    \sum_{\substack{\mathbf a\text{ neutral}\\
                     S_j(\mathbf a)\le S_j(\mathbf s)\ \forall j}}
        \frac{G_{\mathbf a}(Y)}{\widetilde D_{\mathbf a}(Y)}
             F_X^0(\mathbf a;Y)\,(R_{\mathbf a}(Y))_{\mathbf s}. \tag{2}
$$

All terms are explicit in sewn.md §§1–6, where $S_j$ is the spin partial sum, $R_{\mathbf a}$ the lower triangular bra, and $\widetilde D_{\mathbf a}$ the scalar (6) with angle and sign negations and conjugated constants. Equation (2) follows by resolving the neutral-sector vector $U_0(X;Y)$ in those bras and using (3), (5) there. The dominance condition restricts the height to at most minus one between the marks and zero elsewhere. One may cyclically cut at the first mark with $X$ empty. For other individual matching weights the disk vector determines all matching coordinates by the triangular spin embedding of sa7 §5.1; the same resolution works for each needed spin coordinate.

At repeated angles and other special loci the sum in (2) is evaluated by continuation, **after** summation. A concrete prescription is to perturb the folded and unpaired angles by generic distinct slopes times a small parameter and take the constant Laurent coefficient. The scalar $P_{XY}$ is nonzero at the target, so the complete sum divided by it is regular by the polynomial disk theorem. One may equivalently extract the constant by a small Cauchy circle avoiding the finitely many poles locally. Using a paired spectral deformation at the initially homogeneous remote run inserts $K_0(r_i)$ there along the deformation; this tends to exact vacancy at its zero endpoint. For any imposed linear combination of matching coefficients, (2) is an exact finite calculation, not yet a bound on the conditioned sum or its asymptotic complexity.


## 5. Finite parallelograms and unrestricted rectilinear meshes

There is a useful finite-domain variant that avoids any angular restriction on **the assembled domain**. It uses a network of disks instead of assuming that a list winding through many angles gives one regular vacuum.

Take the filled parallelogram with corners $0,mU,mU+hB,hB$, where $m,h$ are positive integers. Include all $2mh$ triangular centers and leave all perimeter ports available. Read the boundary counterclockwise starting at the top-right corner. Its complete physical disk vector is

$$
\boxed{\quad \Psi\big((-3\lambda)^m,(-2\lambda)^h,0^m,\lambda^h\big).\quad} \tag{3}
$$

Powers in a list denote repetitions. To prove this, begin with a zero-height strip with the $m$ north ports joined straight to the $m$ south ports. This is the tensor of nested $C_*$'s, constructed from the empty vector by ascending insertions at $-3,0$ in the inner gap. These vacuum factors are positive by §1. The list is now $(-3)^m,0^m$ in angle units. Expand each south step down through $h$ cells to $(-2)^h,0,1^h$ by the two splitters in §2. Seal the $h$ adjacent pairs $1,-2$ at each of the $m-1$ internal column interfaces. The outside perimeter is exactly that of (3). The initial through lines simply carry the top ports of the highest triangles to the north wall. Thus the proof uses ordinary physical weights and the same nonvanishing specializations as §1. It also works if a prescribed $U,B$ directed forest rooted at the bottom or left wall is retained: use the parent construction of §2 on the finite rows, regarding the outer east side as an available boundary only when no parent there is needed. For definiteness in this last variant require the forest strictly away from the top and right sides. The unused edges on the east wall are boundary ports, not a slit to close.

For general polygons use (3) as a four-sided array, with **every port** on its perimeter retained. Here is an explicit assembly rule for a finite region whose outer and hole boundaries follow $U,B$ coordinate lines and which may have slits or trees following those lines. Include all coordinate lines through their vertices, and any extra lines needed to ensure partial interface conditions are constant on every elementary mesh segment. This forms a finite grid of parallelograms. Retain the grid rectangles in the region. Interiors have disjoint centers. Glue neighboring rectangles along every common port not on an imposed cut. Keep the two ports separate along a cut and leave exterior ports as they are. At an unmarked exposed port impose vacancy.

Equivalently, on each rectangle take the coefficients of ordinary disk matchings recovered from (3). Sum their products over matchings compatible on all identified occupancies. Join the paired arcs there, rejecting closed components and retaining the prescribed connection. This formula applies also if holes or a cut disjoint from the outer wall mean that the desired marks are not all on one boundary component. It follows directly by splitting each physical configuration among the rectangles; compatibility and absence of closed components give a one-to-one reconstruction. Each vertex weight is paid precisely once. Thus it does not depend on resolving winding phases around any hole.

For an ordinary disk, an equivalent tensor contraction uses only caps. Glue rectangles first along any spanning tree of the adjacency graph (one segment per tree edge suffices). Use disk duality, with the cyclic cut chosen to leave the glued intervals adjacent in the concatenated order. Glue from the inside of that interval outward by nested caps. For the other identified ports, the remaining matching of identifications is noncrossing in the complementary disk of a small planar thickening of the spanning tree. With all external marks on the same resulting face one can always remove an innermost identification away from them, projecting intervening unused exposed slots to vacancy. This gives the same answer by cup contraction. Rotating a linear cut in a spin tensor entails the usual cup factors: moving a leading segment of total spin $s$ to the end multiplies a coefficient by $q^{-2s}$. Equivalently rotate the disk diagrams before mapping back to spins. Without that correction a contraction of fixed linearizations need not represent the desired weights.

For a fixed polygonal description with $k$ segments in a box of radius $R$ this uses $O(k^2)$ disks with a total of $O(kR)$ boundary slots: every grid line contributes at most twice its length in the box. In particular there is **no factor proportional to area in the number of rapidity slots**. The state-space dimension is still exponential, and the bound on slots alone is not an efficient asymptotic evaluation.


## 6. Interior cuts without angle restrictions

A second exact prescription, useful when one wants a single disk vector instead of multiple rectangles, is available for any collection of dual edge cuts inside a parallelogram or finite-height half-cylinder modification. It has a larger number of slots. Use the independent-column construction of §§1, 3 or 5 before sealing **any** of the column interfaces. At each expanded column the splitter circuit is a rooted tree; its final leaves occur consecutively on the boundary. All horizontal $U$ edges and the $A$-diagonals internal to the column are individual wires of that tree. All $B$ edges between columns are pairs of leaves. The same formulas hold after a whole-lattice rotation of the coordinate convention.

To impose a cut on an internal wire $e$, with no mark on it, multiply the spin coefficient of the expanded vector by

$$
{\bf1}_{\{\sum_{\ell\in I(e)}s_\ell=0\}},                       \tag{4}
$$

where $I(e)$ is its contiguous interval of descendant leaves. This is exact because each splitter in §1 preserves the signed sum, so the sum of those final spins equals the spin on the wire at every nonzero tensor assignment. Zero spin is precisely vacancy. Consequently even an arbitrary product of these multipliers is exactly the corresponding product of internal vacancy restrictions, before any caps. A cut at a column interface instead simply leaves the two boundary ports separate, with vacancy on unmarked ports. At other column interfaces seal the original adjacent pairs. No unusual loop phases remain because (4) is a local vacancy restriction, independent of the orientations of occupied paths. If convenient one can use

$$
{\bf1}_{\{s=0\}}=\tfrac13\sum_{j=0}^2\exp(2\pi i j s/3),
        \qquad s\in\{-1,0,1\}
$$

on the interval sums in (4), giving ordinary diagonal twists. Marks on the original wall are unrestricted. A specified mark on a slit can be handled directly on a $B$ bank or by the matching construction of §5 after refining the grid and splitting every necessary cell into its two elementary triangles. These triangle tensors are just the physical splitters. Thus the full lattice family of connected cuts is available even when a short angular interval cannot carry its lifted tangents. This is an exact representation, with no assertion of a favorable estimate on the sum of twist terms.

## 7. A determining family for a supporting half-plane arch

For the unparametrized simple chord law a convenient continuum reduction uses only rectangles and two marked wall ports, together with the previously stated geometric inputs. Identify triangular coordinates by the real linear map $(s,t)\mapsto sU+tB$. Work in a large fixed bounding parallelogram above $t=0$, with the marks in disjoint interior subintervals of its bottom side. Use the ordinary chord ensemble in it. The finite chord mass on avoiding any union of finitely many closed grid boxes in its interior is computed by §5 (additional holes have no marks). These events are sufficient for subsequential limit identification once their ratios are known.

Here is a version that does not require proving that every fixed grid is a continuity set. For any two subsequential laws on compact traces, choose a countable dense set of closed boxes inside the open parallelogram such that the hit event of each is a continuity set for both. In fact for each rational center vary the radius in triangular-coordinate sup norm, omitting at most countably many atoms of the distance of the center to the random compact set under either law. Choose a dense set of positive radii among the rest, keeping boxes strictly inside. Hitting a box is then equivalent almost surely to hitting its interior. Rounding the sides to the nearest lattice coordinate lines gives the same limits by this strict dichotomy: disjoint compact sets have a positive gap, and a point strictly inside remains inside under uniformly small perturbations. Lattice paths visiting any cell of those deleted interiors are exactly forbidden by the matching restriction. The same convergence holds for finite unions by a union bound on the exceptional events. Corresponding avoidance probabilities for all unions determine the joint law of the countable vector of hit indicators by inclusion-exclusion. It determines the interior trace as a relatively closed set; the only additional boundary points are the given endpoints by simple-upgrade.md. Simplicity determines the ordered path up to reparametrization. Thus matching all limiting ratios with a candidate having the same geometric properties would identify the full chord law. Finally remove the outer truncation by the pointwise arch tail from §3, using the lower bound on mass in a fixed corridor. For an identification argument across different candidate laws it suffices to have the asymptotic formula on arbitrary fixed **polygonal box data**, independently of the meshes subsequently used to test the law.

The missing step is the asymptotic evaluation for this family or another determining subclass. In particular (1)–(4) do not by themselves establish dilation or the sine profile.
