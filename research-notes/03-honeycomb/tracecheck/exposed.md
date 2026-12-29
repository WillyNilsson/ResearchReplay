# Vanishing arclength of exposed contact sets

Working proof conditional on the estimates in direct.md, simple-upgrade.md, exponential-row.md (EW), ../continuum/ordered.md, ../continuum/simple.md (CS), ../deformation/width.md and their specified preprint inputs. No conformal conclusion is assumed. The reason for considering arclength here is shape differentiation for polygonal obstacles.

Let $\Gamma$ be any subsequential unparametrized scaling limit of one of the ordinary critical honeycomb chord measures of direct.md in its bounded setting. Then almost surely the following holds simultaneously.

* Every portion of the path meeting a Lipschitz graph **in order** has intersection of zero graph arclength. More precisely there is no compact positive-length subset of a Lipschitz graph whose preimage on the curve contains a compact set traced in the order of graph parameter, or in the reverse order.
* Suppose $p$ ranges over points of the path such that $p+C$ is disjoint from the path, where $C$ is a fixed open truncated positive-angle cone based at zero. Then this set of $p$ has zero one-dimensional Hausdorff measure. One can even allow an arbitrary such cone depending on $p$.

Here we use the simple curve conclusion of simple-upgrade.md. Neither claim follows just from no flat germs. A set of positive length on a line could be connected by a family of arbitrarily tall excursions over gaps between its points. We estimate many visits to prescribed boxes with no restriction on the sizes of intervening excursions.

## 1. Quantitative area estimates in the turn integrals

For a path $K$ in lattice units let $A_d(K)$ be the Euclidean area of its $d$-neighborhood, for $d\ge 1$. As in direct.md, $\alpha=3/4$. Constants denoted by $C,\kappa$ can be enlarged or decreased, respectively, and $\kappa>0$. Throughout, all estimates with fixed macroscopic ratios can be taken as bounds on a limsup as the lattice scale $R\to\infty$, before varying ratios. In particular every $d$ used as a tolerance will have $d/R$ fixed and positive in this first limit.

**Area tag.** In an alternating chain integral with any dyadic leaf scales $H_i$ and mixed-scale probes as in direct.md (2), a selection of distinct leaves can be marked with weights

$$
A_d(K_i)/H_i^2,\qquad d\le H_i.
$$

Use no restrictions on the residual middles of the marked leaves. The same upper bound holds, multiplied by

$$
\prod_{\rm marked} C (d/H_i)^\kappa .                 \tag{1}
$$

As usual this statement keeps the remaining residual kernels for independent restrictions. Constants can be increased for bounded aspect variations and for $O(1)$ local recodings.

First prove the assertion on an ordinary bridge with height in $[H,2H]$, terminal and height summed, and mass divided by $H^\alpha$. For any fixed $p\ge1$,

$$
\mathbb E_{\rm unnorm}(A_d/H^2)^p \le C_p (d/H)^{\kappa_p}
                 \quad\text{for some }\kappa_p>0,                         \tag{2}
$$

where the displayed expectation includes that division. To see the power gain, put $u=d/H\le1$. Vertical fast crossing in CS §4 bounds the mass of paths possessing a subarc of vertical span at least $uH$ and length less than $u^{4/3+1/12}H^{4/3}$ by a positive power of $u$. This is the displayed $e^{-J}+C_{d_0}C_A^J\lambda^{c_3 2^{d_0-1}}$ there with $J\asymp\log(1/u)$, $\lambda=u^{1/12}$, choosing $d_0$ large. The proof uses only the vertical range of the ordinary bridge, without a horizontal restriction at fixed tree depth. If a box restriction is imposed in the cutoff argument, one may first impose an arbitrarily large fixed box and then let it grow, since the finite cutoff $AJ$ and all resulting bounds are independent of its radius. The probability of a horizontal subarc displacement above $u^{1-1/12}H$ while confined to a vertical range $2uH$ is $O(u^{-C}e^{-cu^{-1/12}})$ by EW (4) and its cited thin-subarc estimate. Cut the path at successive first vertical changes of $uH$. Except on these events and a length tail of mass $O(u^{1/12})$ by the ordinary bridge first moment, there are $O(1+u^{-4/3-2/12})$ subarcs. Their $d$-neighborhoods have area at most $C u^{2-1/12}H^2$ each. This gives a positive power. On the exceptions use Cauchy–Schwarz with the unrestricted diameter moments of width.md (2).

The proof of EW (5) now applies to the hereditary weight $A_d(I)$ on a full irreducible of height dyad $a>d$. Its mark is retained intact inside each ordinary output of height comparable to $a$. The hairpin first moment against this area to power $p$, by Cauchy–Schwarz with (2) to order $2p$ and the original **unmarked** representation second moment, gains $C_p(d/a)^\kappa$ for the normalized weight $(A_d(I)/a^2)^p$. Padded single-jump counting similarly controls the fresh mark. Equivalently one can sum the area tail in EW (5) using (2) to order $4p+4$. In the single and paired inductions a retained giant has exactly this same fixed normalization, including the test at smaller height. Thus marked fresh, $F$, and $F_{12}$ bounds with this weight all cost at most

$$
C_p a^{-\alpha}(d/a)^\kappa .                  \tag{3}
$$


For every other occurrence or tested string in EW §1, of total height at most $S\ge d$, let $J_j,W_j$ be its jump heights and horizontal widths. The path formed by joining successive jump endpoints and also visiting the two horizontal extremes of each jump (at the height of its first point) has length at most $C(S+\sum W_j)$. Every jump with $J_j\le d$ lies within distance $d$ of this path. Its $2d$-neighborhood thus gives the bound

$$
A_d/S^2 \le C(d/S)(1+\textstyle\sum W_j/S)
                  +\sum_{J_j>d} (J_j/S)^2 A_d(I_j)/J_j^2.                \tag{4}
$$

The first term has all positive integral moments bounded by $C_p(d/S)^p$ against the reference bounds by the Jensen calculation in width.md, which already bounds the sum of widths. For the second term to power $p\ge1$, Jensen with masses $J_j/S$ reduces to single marked jumps with coefficients $(J_j/S)^{p+1}$. The single-jump integrations of EW (7)–(8) apply with (3), giving the former bound at each $a>d$ times $(a/S)^p(d/a)^\kappa$, after using the original $a/S$ in the dyadic sum. This is at most $C_p(d/S)^{\min(p,\kappa)}$. If the actual cap on a string is less than $d$, use the same upper bound with $S=d$ in (4), retaining the original occurrence count with its actual cap. The estimate for the weighted jump term uses only dyads $a>d$, so there are no such terms in this case. A cap below $S$ may in fact always keep its original occurrence count by the same reasoning.

Use these estimates on the designated giants, stopped strings and residuals in the turn integrations as in width.md. For example an actual jump dyad $a\le C H_i$ takes the extra factor $(a/H_i)^2$ in area normalized by $H_i^2$, so a gain at scale $a>d$ holds also at scale $H_i$, with at most a decrease of $\kappa$. For $a\le d$ bound the area by $C d(d+W)$ with the original width moments. The same applies to the boundedly many string components of each leaf. Several marks within one $E,F,F_{12}$ or fresh integral use Hölder at a bounded order. Keep half of every ordinary return gain by Cauchy–Schwarz. This leaves unchanged the convergence of return dyads and the mixed-scale B-jump summation in ordered.md and CS §1, as in EW §2. There is only one mark per leaf and each shared block involves a bounded number of incident strings and giants, so a common strictly positive $\kappa$ is enough. Summing the boundedly many choices of component per marked leaf gives (1).

## 2. A chronological estimate

Consider an ordinary vertical bridge of span comparable to $R$, height and terminal free, with the normalization $R^{-\alpha}$. Heights are in band units. For $h=R/K$, take $m\ge3$ prescribed boxes of radius $d=\epsilon h$, $0<\epsilon<c_0$ for a sufficiently small constant $c_0$. Their vertical coordinates are increasing with successive gaps at least $h$ (decreasing also works). Fix successive span dyads $L_j\ge c h,\ j=1,\ldots,m-1$. Require visits at ordered times $t_1<\cdots<t_m$, with the vertical range of the path between $t_j,t_{j+1}$ in $[L_j,2L_j]$. Add $L_0=L_m=R$. Put

$$
V=\sum_{j=1}^m |\log(L_j/L_{j-1})|.
$$

We claim the following limsup bound for the mass of this event, uniform in prescribed box locations and subject to the given ratios:

$$
\exp(C m+C V)\prod_{j=1}^{m-2} (d/L_j)^\kappa.                       \tag{5}
$$

One end factor is omitted on purpose. In the proof fix $K,m,\epsilon$ and the ratios first. All possible vertical scales of the large pieces below are comparable to $R$ with constants depending on these fixed choices, but (5) keeps explicit the dependence needed when $K$ grows.

### Cutting inside each gap

For each qualifying path fix one list of visiting times once, **before** drawing any auxiliary trials. In lattice estimates it suffices to visit the boxes enlarged by an absolute bounded amount, and to use vertices as visiting positions. A path between successive visits contains a weak bridge of height the full range in either orientation, obtained between its extrema. Divide this weak bridge by the two fresh level trials of direct.md §1 in its own orientation. We obtain a central bridge $B_j$ of span comparable to $L_j$, preceded by a guard bridge of span comparable to $L_j$ and followed by another such guard. At each end of $B_j$ there can be one intervening retreat, of scale $D\le C L_j$ and of placement probability at most $C D/L_j$. With a large reverse change the central bridge has the reverse sign and both retreats are absent. A singly crossed trial line is encoded as a bounded-scale retreat, with its placement cost, as in direct.md. Refine $B_j$ by the same fixed outer tree as in §4 there, with an arbitrarily large fixed number $p$ of interior disjoint triples. These trials also precede any use of atom estimates. The product of small-retreat placement bounds holds for a specified resulting list of cut positions on the original path. This uses only the random trials, so we will not count times of visits or positions of the original extrema after passing to these records.

A connector $F_j$ carrying the $j$-th visit is the path from the start of the final guard in gap $j-1$ to the end of the initial guard in gap $j$. At the two outer ends take the original bridge endpoints. It has vertical span at most $C\max(L_{j-1},L_j)$, and a strict bound up to the usual recodings on its initial side relative to its own start until it reaches depth $c L_{j-1}$, by the guard. On its terminal side viewed in reverse it has the corresponding property through depth $c L_j$. At an exterior bridge endpoint require only the global support, using the other guard as witness of the connector's range. No upper bounds on horizontal diameters are assumed.

### Peeling the connectors

The following elementary peeling gives only two monotone lists of new scales per connector. From the first endpoint, if the whole path still follows the supporting side, stop peeling. Otherwise cut at the opposite extremum reached before the first crossing strictly to the wrong side of the initial support line. For instance from a lower support cut at a maximum before first going below the start. This is a weak bridge. Start again at that maximum, now in the downward direction. The remaining piece reaches at least the previous span in the new direction before it can cross its current support, by the first crossing just used. Iterate. The peeled spans are nondecreasing and the remaining segment lies on the allowed side of its initial support at the end of the procedure. Its vertical range is at least the first guard height, unless the starting end was globally supported without such a guard; in the latter case one has made no cut from that end.

Peel backwards from the other end in the same way. Either the current segment still contains the original terminal guard, or the support at the terminal end already holds across the whole remaining segment and no backward peel is needed. The initial support holds globally on the leftover by the forward step. When both ends have global support, take one weak bridge if these are opposite supports, or two split at the other extremum if they are like supports. Their spans are at least $c\min(L_{j-1},L_j)$: a nonempty backward peel leaves its own last span as witness, otherwise use the forward witness, or the actual guard if neither peel was made. Every peeled piece has this same lower bound and all are bounded above by $C\max(L_{j-1},L_j)$. Bounded local recodings need only be made after these cuts. By construction this gives an alternating chain with the same directions at the central interfaces as the original guards. At all turns one may retain disjointness up to a fixed small fraction of the smaller span, since the cuts are made on a simple curve.

### Integration of the records

Up to constants exponential in the number of pieces and $m+V$, the product of piece powers and turn powers of direct.md (2), divided by $R^\alpha$, is at most

$$
\prod_{\rm retreats} (L_j/D)^\alpha              \tag{6}
$$

where the gaps indexing the product include the new retreats of the fixed refinements. Indeed the logarithmic variation of spans of the peeled pieces is $O(m+V)$ by monotonicity on the two lists. The remaining spans are comparable to the indicated $L_j$'s except for these retreats, each at cost at most an extra $2\log_+(L_j/D)+C$ in the variation. Use the product identity in CS §2. Placement leaves the summable factor $(D/L_j)^{1-\alpha}$ per retreat. There is no exponential cost per *unit of height*. Each connector's two monotone lists have $O(1+|\log(L_j/L_{j-1})|)$ available dyads. The costs of the bounded number of gaps not in a monotone list, including any final one or two pieces, are at most $\exp(Cm+CV)$. One can include each final piece as a separate group of size one below. Recoding signs and other bounded local data cost at most a constant per piece.

Here are details on summing an unbounded repetition count $k$ within a single dyad of one such monotone list. At turns within this group use threshold $q=c_1 s (k+1)^{-\lambda}$ with $\lambda=1/100$, $s$ the smaller turn scale; at its two ends use the neighboring rule or the default. Pair consecutive pieces disjointly. All but $O(\sqrt{k+1})$ pairs differ in span by $O(H/\sqrt{k+1})$, $H$ the group's dyad. This follows by the total variation bound on that list; a fixed additive recoding error can be retained as well. If a positive fraction, say $k/4$, are M, at least $k/10$ close pairs for large $k$ contain such a middle, yielding $C(k+1)^{-\alpha/2}$ in each pair by the translated interval estimate. If fewer are M, BB count exceeds GG count by at least $k/2-O(1)$. Hence one gains the summable factor

$$
C^k(k+1)^{-c_1' k}                                 \tag{7}
$$

with $c_1'>0$, including all the threshold costs of this group. This argument does not require simplicity across different connectors. The use of these inequalities in limsup over paths without a fixed horizontal cutoff is justified by first imposing a fixed box and then letting it grow, since the upper bounds do not depend on that box. For greater precision, in a fixed box and at fixed ratios one has $k\le C_{\rm box}R^2/H$ for each macroscopic $H$, since each piece contains at least $cH$ steps. Thus $H/\sqrt{k+1}$ and all variable group thresholds grow uniformly to infinity at fixed ratios. The universal constants in (7) suffice for all large $R$ at those ratios. Summing (7) independently over counts per available dyad costs only $\exp(Cm+CV)$.

For area weights on connectors we will also use a second, cruder bound. Drop all the close-height gains while keeping the same thresholds and all tests of the central trees. With (1) on at most one chosen leaf per connector one can use

$$
C^k(k+1)^{\lambda\alpha k}
$$

in place of (7), in addition to the area factors. Interpolation of these **upper bounds for record integrals**, with a fixed sufficiently small weight on the second estimate, still leaves (7) with a smaller $c_1'$. More explicitly one may first apply Hölder $\int W^\theta\le(\int W)^\theta(\int 1)^{1-\theta}$ on the retained records, where $W\ge0$ is the product of area factors, and control the two integrals by the second and first bounds respectively. The same choice of $\theta>0$ works across all dyads since $c_1'$ and $\lambda$ are absolute.

### Removing a middle in each gap

Use the first-success rule of direct.md §4 in every $B_j$, independently in its own scale $L_j$, with parameters $\delta_j$. With the $p$ fixed disjoint interior triples chosen there, every noninitial parameter retains $p-1$ failure gains $\delta_j^{(p-1)/16}$ after placement. Each total failure gains $O(L_j^{-p/32})$ and on those records we can simply drop **all** the near-hit restrictions and use (6)–(7) to see that their normalized mass vanishes at fixed ratios. The altered tests in the central trees are strictly inside those trees and use no connector residuals or connector-internal turns.

On success leave all stopped-string tests incident to each chosen residual in place, as in direct.md. Its displacement has density at most $C\delta_j^{-2}L_j^{-2}$ relative to the ordinary scale including its worst turn cost, and its unrestricted integral is at most $C\delta_j^{-2}$ at that scale. Use gaps $j=1,\ldots,m-2$. The restrictions used are the visits to the $(j+1)$-st box by the **whole connector $F_{j+1}$**. At fixed shapes of this connector and with the preceding position given, the number of possible displacements of the middle in $B_j$ is at most $C A_{C d}(F_{j+1})$, by thickening boxes to include lattice cells and bounded recodings. Integrate the residuals from the last to the first, since translating the chain to the right of that middle leaves all relative-shape constraints unchanged. This gives

$$
\prod_{j=1}^{m-2} C\delta_j^{-2}
          \min\{1,A_{C d}(F_{j+1})/L_j^2\} .
$$

This bound also holds when translating a chain that originally lay in a box: discard that box condition on the translated positions. No anchors after the final connector are prescribed. The unused last gap may pay the same $\delta_j^{-2}$ bound.

Bound each minimum by the corresponding power $\theta$ from the preceding paragraph. Subadditivity of area and of this power permits one choice of a marked leaf of $F_{j+1}$, with cost exponential in the number of pieces. Its dyad $H_i$ is between $c\min(L_j,L_{j+1})$ and $C\max(L_j,L_{j+1})$. Normalizing area by $H_i^2$ instead of $L_j^2$ therefore costs $\exp(Cm+CV)$. Take $c_0$ small enough that $Cd\le H_i$ here; changing fixed factors in the radius is harmless. By (1) and the interpolation retaining (7), this gives $\prod_{j=1}^{m-2}(d/L_j)^{\theta\kappa}$ at the same exponential cost. The unmarked calculation on a record uses the same successes, failures and deleted middles, with each atom replaced by its unrestricted scale, and all incident retained tests, so there is no change to the power from the other $p-1$ failures. All these estimates precede summation of the mixed-scale B-jump records internal to (1): alternatively apply the interpolation across those records together, retaining the group counts and types, the chosen close pairs, the retreat dyads, and success locations. Any dyadic placement gain needed for a failed small retreat is the same in both estimates. The $\delta_j$'s sum geometrically on taking $p>96$. This proves (5) after renaming $\kappa$.

## 3. Excluding ordered graphs

First treat the ordinary bridge of §2 on any subsequence, on a fixed bounded scaled box. Use scaled coordinates unless otherwise indicated. We rule out a compact ordered positive-length set on a graph $x=g(y)$ over the chosen vertical, with $g$ continuously differentiable and $|g'|\le 4$. Reversal or reflecting the order costs a factor of two. Later we vary the choice of vertical. The same proof applies to a compact positive-length part of a Lipschitz graph after restriction to a $C^1$ extension with bounded slope. This restriction is available by differentiability almost everywhere, Lusin's theorem, and the one-dimensional Whitney extension theorem, or directly by interpolating across complementary intervals by cubic polynomials with the prescribed values and derivatives.

Set the following parameters in the indicated order, independent of any interval of contact. The constants $C,\kappa$ of (5) are fixed. Take $\eta>0$ sufficiently small, in particular below $(\log 2)/2$, and then a large integer $T$. The choice of $\epsilon>0$ will come last.

For a proposed compact positive-measure set of contact heights, take an interval $J$ of length $2r>0$ with relative density at least $1-\epsilon^2/C_*$ of those heights, with a large fixed $C_*$. We can use countably many dyadic intervals by the differentiation theorem. At each sufficiently large $K$, set $h=r/K$ and take K centers evenly spaced by $2h$ in $J$. All but $O(\epsilon K)$ of the open intervals of radius $\epsilon h/100$ about these centers meet the contact set. Select such contact points, with at least $K/2$ selected. Their chronological order agrees with the order of the centers. We now bound this event, allowing a fixed multiple of $\epsilon h$ in the box radii and allowing errors vanishing as $R\to\infty$ before $K$ grows. In (5) this means using $hR$ as the lattice spacing parameter. The constant $r$ only contributes fixed factors or powers of $K/r$ to the counts.

Let $a_j\ge0$ be integer labels for the dyadic vertical spans **between successive selected contacts**, chosen so that a span has size $\asymp 2^{a_j}h$ and so that larger labels correspond to larger spans. Use a fixed factor in the dyadic grid to include the minimum $h$. Then $a_j\le \log_2(K/r)+C$. Put $N_t=\#\{j:a_j\ge t\}$ and $S_t=\sum_j (a_j-t)_+$. There are two possibilities:

1. $\sum_j a_j\le C_{\eta,T} K$.
2. For some $t\ge T$, $m=N_t\ge K e^{-\eta t}$ and $S_t\le\eta t m$.

Indeed if the second fails, for every $t\ge T$,

$$
S_{t-1}=S_t+N_t
                   \le(1+1/(\eta t))S_t+K e^{-\eta t}.
$$

Iterating down from beyond the largest label costs at most a polynomial in $t$ times each exponential. This gives the first assertion.

In the second case retain the contacts at the **left ends** of the $m$ high gaps. Between consecutive retained contacts the new span is at least the old high span at its left end. If their center indices differ by $b\ge1$, it is also at most a constant times $1+b$ times that high span: every intervening low gap has smaller label and all its endpoints are within $C b h$ of the first height. Thus for the new labels

$$
\sum_{j=1}^{m-1}|a'_j-t|
             \le C(1+\eta t)m+C\sum_j\log(1+b_j)
             \le C'(1+\eta t)m
$$

since $\sum b_j\le K$ and $K/m\le e^{\eta t}$. The variation $V$ in (5) is at most $C(1+\eta t)m+C\log(C K/r)$. The possible new label lists number at most $\exp(C(1+\eta t)m)$ by counting signed integer compositions. It is not necessary to know any of the discarded labels. The choices of indices cost at most $(eK/m)^m$. Approximate the graph values now only on a grid of sufficiently small **fixed** spacing $c_0 h/100$. There are $O(K/r)$ choices for the initial value on the box and at most $C(1+b_j)$ choices in each increment by the slope bound. Take $\epsilon$ much below this fixed spacing coefficient. Now (5), even with box radius a small fixed fraction of $h$, gains $\exp(-c t (m-2))$. With $\eta$ sufficiently small and $T$ sufficiently large the net upper bound is

$$
C (C K/r)^C e^{-c' t m}.
$$

Since $m\ge c_r\sqrt K$, summing over $m$ and $t$ still gives a vanishing bound.

In the first case keep all selected contacts. The possible subsets and label lists number at most $\exp(C_{\eta,T}K)$ by the same composition bound. Variation costs at most $\exp(C_{\eta,T}'K+C\log(CK/r))$. Use boxes of radius $C\epsilon h$. For any fixed integer $M$, on blocks of $M$ consecutive centers every $C^1$ graph under consideration is within $\epsilon h/10$ of its linear interpolation through the block endpoints, for all sufficiently large $K$. Round those endpoints on a grid of mesh $\epsilon h/10$, using common endpoints on adjoining blocks. The count is at most

$$
(C K/(r\epsilon))(C M/\epsilon)^{K/M+1}.
$$

The graph need not obey a common derivative modulus: the claimed approximation only has to hold eventually for each proposed graph, using parameters fixed in advance. Formula (5) gains $(C\epsilon)^{\kappa(K/2-2)}$. Choose $M>8/\kappa$ and then $\epsilon$ sufficiently small. The bound tends to zero also in this case.

Consequently any fixed such interval in the proposed dense contact set gives a null event. To pass to a limiting curve use a coupling of uniformly converging parametrizations modulo monotone reparametrization. Contacts for fixed $K$ give the same ordered box events with arbitrarily small extra tolerance for all large $R$, since Euclidean range and vertical oscillation are continuous on a fixed time interval in the uniform topology. One may simply classify the approximating visits by their actual gap labels. The above finite union bounds therefore exclude the asserted eventual events in the limit. The event that there is some proposed graph is covered by these countable tests without selecting a random graph measurably.

## 4. Transfer to marked chords

Use either of the two verticals in direct.md. The ordered-contact test above, with a fixed dense interval length $2r$, can equally well be made translation invariant by quantizing the vertical origin of the test as well as the graph's first horizontal value. On a bounded box the additional number of choices is $O(K/(r\epsilon))$. In the second case of §3 use the coarser fixed mesh as before. In particular for ordinary bridges of scale comparable to $R$ this test is hereditary on passage to a larger bridge containing the original path as subarc, allowing either temporal order. Only relative sizes of the box and interval location matter, and a test can require the contacts fit inside a **translated** bounded box. If the ordinary bridge is not restricted in diameter first exclude diameter above $A R$ by width.md (2), and remove this exclusion by taking $A\to\infty$ after the other limits.

The ordinary-bridge test also works for at least $bK$ of the contacts with any fixed $b>0$, taking $M$ sufficiently large and $\epsilon$ sufficiently small depending on $b$. In fact the second case of §3 is independent of $b$ and the first case simply uses $\kappa(bK-2)$ in the final exponent instead. This version allows us to transfer the test to a bounded list of alternating macroscopic bridges with fixed positive first-hit fraction, normalized by $R^{-\alpha}$. Take good stops at a very small macroscopic fraction $s$ of $R$, and probe thresholds smaller still, as in simple-upgrade.md §3. Every G end and each prefix before a B jump is contained in a slab of width $CsR$. Since the entire chain has boundedly many pieces, choose $s$ small depending on the interval $r$ and the number of pieces. In total these portions, together with all M residuals of span less than $sR$, can account for fewer than $K/4$ of the vertically spaced contacts for large $K$. Consequently some macroscopic M residual or some full B giant has the test with $bK$ contacts, $b$ depending only on the list bound. The former uses the unrestricted ordinary kernel. The latter uses the hereditary tag argument in EW (5), with each enlarged ordinary output retaining the contacts in order. All giant scales here are macroscopic, and no small-parameter loss is needed. The ordinary return gains can again be retained to half power. This proves a vanishing bound on the alternating list in the successive limits $R\to\infty,\ K\to\infty$. One may first impose an additional fixed box bound on the locations of the original contacts; translating a subarc with the test then just translates that box.

For marked chords apply §5 of direct.md. As for flat germs in simple-upgrade.md, it suffices to treat a contact set on a subarc whose diameter is sufficiently small relative to the macroscopic outer leaves. Such a subarc meets at most four of the outer triples used there and stays entirely to one side of the selected middle. Choose the compact ranges in that transfer up to arbitrarily small probability loss, including a bound on chain sizes, before choosing $b,M,\epsilon$. The conditional estimates on a bounded list just proved give a vanishing bound through (5) there. The use of countably many possible density intervals does not accumulate the initial loss: for a given accuracy choose the compactness restrictions on paths and trials once, independently of the interval. Within these restrictions invoke the test separately for each interval, choosing the auxiliary $s$ afterwards. There are finitely many possible discards at the central triples; intersect the high-probability restrictions for all those choices first. Any positive-length contact set on the limiting arc would already have a compact positive-length part on a sufficiently small subarc by a finite partition. For each of the two fixed verticals this excludes all ordered contacts of positive length on graphs of slope at most 4.

For an arbitrary Lipschitz graph parametrize by arclength. At almost every point its tangent has absolute component at least $1/2$ along one of our two chosen verticals. If a compact set of ordered contacts has positive length, restrict to a positive-length portion with the same vertical choice and sign of that component. Use a further compact restriction with uniform differentiability of the parametrization there, and continuous tangent there, by Egorov and Lusin. On a small parameter interval the projection to that vertical is then strictly monotone and bi-Lipschitz on this compact restriction, with projected length positive. As a graph over the projection its derivative data satisfy the $C^1$ Whitney condition, and have absolute slope at most $\sqrt{3}$; cubic interpolation on the gaps gives a $C^1$ extension with slope at most 4 on taking the interval small enough. Chronological order persists. This contradicts one of the two tests.

## 5. Cone contacts

It suffices to consider countably many open truncated cones with rational parameters. Fix one, taking local coordinates so it points downward and contains $y<-M|x|$ up to a fixed radius. In a sufficiently small box around a contact, all points of the path in that box obey $y\ge p_y-M|x-p_x|$ for every cone contact $p$ of the box. Taking the supremum over those $p$ gives a Lipschitz function $g$ with the path above its graph and all contacts on it. Work inside the box. Near any contact other than a path endpoint choose a smaller closed curvilinear rectangle bounded below by $g$, above by $g$ plus a constant, and laterally by vertical segments, with the contact strictly between its side boundaries. Choose it small enough to exclude both endpoints. On a simple curve extend in both time directions to the first contacts with the union of the upper and side boundaries. Such contacts exist because the path cannot go below $g$. Between these two outer points every contact on the bottom edge is in its linear order or the reverse. Indeed for any two such intermediate points the two disjoint subarcs leading to them from the two outer endpoints cannot have alternating endpoints on the boundary of the topological disk. The two outer points fix which order is admissible. A small time neighborhood of the original contact lies in this subarc. Cover by countably many such neighborhoods and restrict to compact subsets if needed, using that for a common open cone its contact set is closed on the curve. The first claim proves that these sets are null, as required.
