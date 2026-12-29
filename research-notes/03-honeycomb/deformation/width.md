# Width estimates for the pair gate argument

Internal draft. References to MC, PC, RL and Radial use the abbreviations of continuum/simple.md and tracecheck/direct.md. The proof uses the scale-uniform ordered-turn estimate of continuum/ordered.md, with a marked extension detailed below.

Write $\alpha=3/4$. For one upward infinite renewal walk let $W(s)$ be its maximum absolute horizontal displacement through the first hit of height $s$. The estimate needed for gates is this. For every $A>0,\ \eta>0$ there is a fixed $M$ for which, uniformly over $1\le d\le T$,

$$
\mathbb P\big\{\#\{s\in[d,T]\text{ dyadic}: W(s)>Ms\}\ge\eta\log_2(T/d)\big\}
 \le C_{A,\eta}(d/T)^A.                                                   \tag{1}
$$

All constants below can depend on fixed compact geometric choices and the indicated moment orders.

## Arbitrary ordinary bridge width moments

For the unnormalized critical measure $\mathcal R$ of renewal strings,

$$
\int_{H\le \mathrm{ht}\le 2H}(1+\mathrm{diam}/H)^p\,d\mathcal R
 \le C_p H^\alpha,\qquad
 \int_{H\le J\le 2H}(1+\mathrm{diam}/H)^p\,d\nu
 \le C_p H^{-\alpha},\quad H\ge1.                                         \tag{2}
$$

Here $\nu$ is the iid irreducible law. The second assertion follows from the first by attaching independent ordinary collars of heights in $[H,2H]$, whose joint mass is $\gtrsim H^{2\alpha}$. In the output each irreducible of height at least $H$ can be selected in only boundedly many ways, and an output diameter dominates the marked diameter.

For the first assertion we give the estimates implementing the rotation argument uniformly in the aspect. First consider ordinary bridges of height comparable to $R$, confined in a fixed scaled box, having a subarc of vertical span at least $cR$ lying in a strip of any *specified* direction and width $H\le R$. The strip's offset is free. Their total mass is at most

$$
C_b R^\alpha (H/R)^b
$$

for every fixed $b$. Indeed use the single-spine witness from continuum/simple.md §4 to place a whole weak bridge of span $\gtrsim_c R$ inside the subarc. For the spine, the expanded heights stay between fixed multiples of $R$. Each small middle retreat leaf requires a fixed relative height drop on the spine, so only boundedly many occur. The sibling height differences along the spine sum to $O(R)$. Thus the close-pair method of tracecheck/direct.md §3a (also simple-upgrade.md §5) sums the spine length $k$ with majorant $C^{k+1}(k+1)^{-c_0k}$ beyond $R^\alpha$. Use $k\le C R^2$ by the fixed box. The fixed refinement below and its neighboring turns are reserved, so these constants may depend on the refinement depth.

Refine the selected bridge by $d_0$ layers of the fixed outer tree in direct.md. Put $\zeta=H/R$. For each of the disjoint interior triples a retreat of scale below $\zeta^{1/4}R$ gains $C_{d_0}\zeta^{(1-\alpha)/4}$ by the dyadic placement sum. Otherwise at the first turn use $q=c_1\zeta^{1/4}\min(H_i,H_{i+1})$. Both scales there are at least $c_{d_0}\zeta^{1/4}R$. Two Z pieces give the BB gain $C\zeta^{\alpha/4}$. In all other cases an M residual displacement is constrained to a strip through the origin of width $O(H+1)$, so (2) of continuum/simple.md gives $C_{d_0}\zeta^{3\alpha/4}$, paying a worst GG cost $C\zeta^{-\alpha/4}$. The tests are simultaneous. On non-small triples the threshold is at least $c_{d_0}\sqrt R$ for $H\ge1$. Choose $d_0$ large for the prescribed $b$. This proves the claimed confinement estimate, including $H=O(1)$.

Now take the ordinary bridges in the first assertion of (2) of diameter in $[R,2R]$ with $R\gg H$. Rotate the vertical through $60^\circ$. In the new projection the original bridge contains a subarc of span at least $cR$ in the old strip of thickness $O(H)$. Place the original bridge between two exterior connector tubes as in the gluing proof of continuum/trace.md (6). Translate the original starting port over $\asymp H^2$ choices and divide the possible terminal ports into $O(R/H)$ bins of size $O(H)$. Each old slot pair has an ordinary strict bridge between its horizontal cuts. Use a fixed outer root and an outer terminal varying in a window of order $R^2$ choices. The two exterior connector masses can be thinned to $cR^{-5/4},c'R^\alpha$, respectively. The constants are independent of $H/R$. Indeed the lower connector can run straight down in the old vertical for a distance comparable to $R$, then turn towards the lower new support, and the upper connector can run straight up and turn towards the upper support. Take the new support levels beyond the entire central box. Confine to fixed relative-width corridors in their respective *global* old exterior half-planes and between the new supports. The initial and final stretches are normal to the corresponding cuts and consecutive directions change by at most $60^\circ$. The corridor argument of trace.md §Connector, using PC Propositions 2.1 and 3.1, applies. If necessary use a sufficiently large straight leg and fixed short terminal leg in the new direction, so the common completing arch lies far inside both required half-planes. The lower and upper routes have separate old half-plane supports, regardless of how small $H/R$ becomes.

For clarity, let $S$ be the total central mass for one such pair of slot bins and a central box of size $O(R)$. Allow all strict bridges between the old cuts inside that box. Let $N$ count representations of the new bridge, with thinning factors. Then

$$
\int N\gtrsim R^{-1/2} S,\qquad
 \int N^2\le C R^{-1/2} H^{2\alpha} S.
$$

In the second comparison the difference bridges between two competing slot pairs cost $O(H^\alpha)$ at each end. The inner central chord remains in the box and between the two inner cuts. These facts follow directly from the global half-plane conditions, so no $H$-dependent widening of a corridor is needed. By the total new bridge mass $O(R^\alpha)$, one obtains $S\lesssim R^{\alpha+1/2}H^{2\alpha}$. For a central event requiring diameter at least $R$, Cauchy–Schwarz applied to its first moment and the same unrestricted second moment saves the extra factor $C_b(H/R)^{b/2}$ by the confinement estimate. Divide by the translation count, sum over bins, and normalize by $H^\alpha$. This gives $C_b(H/R)^{b/2-\alpha-3/2}$. Taking $b$ sufficiently large and summing diameter dyads proves (2).

## Marking the ordered integrals by widths

Here are details justifying the needed uniform marked version of continuum/simple.md (1). For specified leaves $i$ of the chain insert the weight

$$
\left(\frac{\mathrm{diam}(\gamma_i)}{H_i}\right)^p .
$$

The bound of (1) there still holds with an additional $C_p$ per marked leaf. The original exponential $C^m$ is independent of $p$, and we use the marked estimate only at fixed-fraction thresholds without any simultaneous conditions on the middle displacements.

Use the Jensen argument of tracecheck/exponential-row.md §1, with the following polynomial version to keep its inputs explicit. For jumps of heights $J_i$ and horizontal diameters $W_i$ in any string of total height at most $S$,

$$
\left(\sum_i W_i/S\right)^p\le\sum_i(J_i/S)(W_i/J_i)^p,\qquad p\ge1.
$$

For one marked jump in a dyadic bin $a$, the fresh-jump mass or the mass of either F test with this designated giant, tilted by $(W_i/J_i)^p$, is at most $C_p a^{-\alpha}$. Indeed the jump uses (2). For the tests repeat continuum/ordered.md (3) with a large-horizontal-diameter tag. The giant is retained intact in the hairpin output, so (2) to order $2p+4$ and the original untagged second moment give tail power $p+2$ on either X integral. MC §6.4 closes with a tag by exactly the same smaller-test and fresh-giant alternatives as in ordered.md, with no change of the original birth denominators. Summing the tail gives the stated power-weighted F bound.

The single marked jump calculation in tracecheck/exponential-row.md (7)–(8) therefore applies verbatim with the exponential replaced by this power. In particular for the E strings the marked dyad costs $C_p a^{-\alpha}(1+\log_+(h/a))$. For a worker or a prefix of either F test the corresponding cost is $C_p r^{-\alpha}(h/a)^\alpha(1+\log_+(h/a))$. Multiplying by $a/S$ and summing over $a\le S$ gives at most $C_p h^{-\alpha}$ and $C_p r^{-\alpha}$, respectively, since $S\ge h$. This proves the claimed width bounds for every tested component with the original height caps. Ordinary stopped or occurrence continuations follow by the same Jensen argument and one untested birth sum. M residuals are covered by (2). For several components within a block use Hölder at a higher fixed order. With simultaneous return tags combine the marked bound at twice the order with the original tagged bound by Cauchy–Schwarz. This merely halves the return saving. All corresponding dyadic sums are still bounded including mixed-scale Z bookkeeping. Each marked leaf uses only boundedly many blocks. Expand its width bound into its own two stopped strings, bad jumps and possible middle. Only blocks actually marked in each term incur the moment-dependent costs.

## Proof of (1)

Let $L=T/d$ and take $L$ large. A first renewal at or above $T$ exceeding $T L^b$ costs $O(L^{-\alpha b})$ by MC Lemma 6.1. Choose $b$ large. On any remaining height dyad $H$ of that stop, append an independent ordinary bridge of height in $[H,2H]$. The stop can be recovered uniquely. The original probability there is thus bounded by $C H^{-\alpha}$ times ordinary bridge mass at heights between $H$ and $4H$ retaining the width event. There are $O_b(1+\log L)$ such dyads.

In that bridge grow a first-child spine with the splits in continuum/simple.md §2, until the first span below $d L^{\eta/4}$, using $0<\eta<1$. Use the whole fixed-fraction tree rule, including the large-reverse-change case. The expanded heights cost $O_{b,\eta}(1+\log L)$ in total logarithmic decrease. With cutoff $k=\lceil A_0\log L\rceil$ on the number of splits, the close-pair argument of §2 there makes the normalized mass reaching the cutoff $O(L^{-A-2})$ by choosing $A_0$ large. Indeed all paired scales are at least a fixed multiple of $d L^{\eta/4}$, so all large-$T$ comparisons in that argument hold uniformly as $L$ grows with $A_0$ fixed. The preliminary exponential costs are $C_b^{k+\log L}$, whereas the close pairs or BB gain a factor $(k/\log L)^{-c k}$, with an absolute $c>0$.

On the remaining trees let the frontier spans be $H_i$ in dyadic notation, and $W_i$ their path diameters plus a fixed constant for local recodings. The normalized weighted sum with factor

$$
\prod_i (1+\varepsilon_p W_i/H_i)^p
$$

is at most $L^{C_0}$ with $C_0$ independent of the integer $p$. Indeed use $(1+t)^p\le2+C'_p t^p$, expand the product, and use the marked estimate above. Choose $\varepsilon_p$ sufficiently small relative to $C'_p C_p$. This adds only an absolute exponential per piece. The small-middle placement sums and all tree record counts are as in continuum/simple.md §2. Trial probabilities can be used because the witness exists for every trial outcome on the original event.

For a dyadic $s$ at or above the stopping scale, the smallest ancestor on this spine of span at least $s$ contains the entire prefix until height $s$, and has span at most $C s$. This follows from the lower ratio $1/12$ for first children. Thus $W(s)>Ms$ implies

$$
1\le\sum_{H_i\le C s}\min(1,W_i/(M s)).
$$

Summing the right side over all such dyads is bounded by $C\sum_i\log(1+C W_i/(M H_i))$, by a geometric sum on each side of the threshold $s=W_i/M$. At most $(\eta/4)\log_2 L+O(1)$ lower dyads were omitted. Hence the event of (1) forces the displayed product weight to be at least $L^{c\eta p}$ if $M\ge C/\varepsilon_p$. Choose $p$ large after fixing $C_0,A,\eta$, then $M$ sufficiently large. This dominates the height-dyad sum and proves (1).
