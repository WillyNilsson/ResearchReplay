# Consequences of folded reflection for boundary kernels

Assume reflection.md and all of its inputs. Also use the geometric estimates named below. Use $L$ for the actual circumference in boundary spacings. In particular $L=2N$, $k=2m$ in the folded formula. Put

$$
K_L(k)=h_L(k)+h_L(L-k),\qquad 0<k<L,
$$

with $h_L$ the positive directed lift in sa7, and use $h(k)$ for the ordinary rightward half-plane arch. Let $S_L(k)$ be the total summed arch weight from a block of $k$ sites to its complement. At the folded sizes this is $S(0^m\mid 0^{N-m})$. Set $\alpha=3/4$. We obtain:

1. There exists $C_h>0$ such that $h(k)\sim C_h k^{-5/4}$.
2. There is a symmetric real analytic function $P$ on $(0,1)$ with $L^{-\alpha}S_L(k)\to P(k/L)$, in the sense of locally uniform approximation as $L\to\infty$. At either endpoint $P$ tends to zero.
3. $L^{5/4}K_L(k)=-P''(k/L)/2+o(1)$ locally uniformly. In particular the limiting density is real analytic. We have **not** identified it with a power of sine.

## 1. Sums and transfer to the half-plane

Write $H(k)=2\sum_{j\ge1}\min(j,k)h(j)$. By sa7 §4 this is of order $k^\alpha$. For $k\le L/2$,

$$
0\le H(k)-S_L(k)\le C k L^{-1/4}.                    \tag{1}
$$

Indeed $H$ counts all planar arches from the given block to its exterior. A cylinder arch lifts uniquely with fixed source and is a planar arch. A lost arch either fails projection, exceeds the available lift length, or lands on a distant translate of the original block.

Each loss requires diameter at least $cL$, hence has summed mass from one source $O(L^{-1/4})$ by sa1 Proposition 2.1 or sa7 §4.

Initially work along admissible sizes $k=2m,L=2N,4\mid 2m-N$. By reflection.md the normalized difference at any two interior fractions has a sequence-independent limit. Since $S_L(k)\le C\min(k,L-k)^\alpha$, compare to a second fraction $\epsilon>0$, then let $\epsilon\downarrow0$. This yields an absolute sequence-independent limit $P(a)$ at each $a=k/L\to a_*\in(0,1)$. It is symmetric and vanishes continuously at the endpoints. Every bounded shift of $k$ changes $S_L$ by $O(1)$, since the column sum of $K_L$ is bounded by the half-plane sum. Thus the convergence extends to all $k$ when the circumference is divisible by four. It extends locally uniformly by the sequential criterion.

Along arbitrary integers $k\to\infty$, choose the nearest permitted circumference to $k/a$ for any fixed $0<a<1/2$. By (1)

$$
\limsup_{k\to\infty}|H(k)k^{-\alpha}-a^{-\alpha}P(a)|\le C a^{1/4}.
$$

Thus $H(k)\sim C_H k^\alpha$ with $0<C_H<\infty$, and $P(a)=C_H a^\alpha+O(a)$ as $a\downarrow0$. Monotone differences applied to $H(k+1)-H(k)=2\sum_{j>k}h(j)$, and a second time to the nonincreasing $h(k)$ of sa7 §4.3, give $C_h=\alpha(1-\alpha)C_H/2$ as claimed. By homogeneous monotonicity of the first differences where available, one may take a further difference.

## 2. Analyticity


The limit in reflection.md §9 admits continuation in the fraction $a=m/N$ to

$$
|\arg a|<\eta_0,\qquad |\arg(1-a)|<\eta_0
$$

for a sufficiently small absolute $\eta_0>0$. To see this, work with the limiting endpoint integrals from that section. The only dependence on $a$ after removing the common factors is through the limiting powered $G_T$ sources, whose exponents are linear in $a,1-a$. On compact endpoint ranges this is entire dependence per letter. At large endpoint distance $u$, the non-negligible exponential tail of $\log G_T$ after multiplication by N has size comparable to $e^{\nu u}$, and its phase at offset $t$ is the argument of $-e^{\pm i\pi t/3}$. This follows by the first exponential term of $\log G$; the lift bend is zero in the original coordinates there, and the other image contributes only $O(e^{-\nu u})$. For good particles the offsets are $0,\pm1$, and for unbound outer particles the sign is reversed at offsets $\pm(3/2+\delta)$. Thus the sign needed in (9) persists on compact subsets for any $\eta_0<\min(\pi/6,\pi\delta/3)$. Other compounds have no source. The same normal majorants as in §9 hold locally uniformly, proving holomorphy also after the Cauchy extraction and subtraction at a fixed comparison fraction in §10. Since the strictly positive limiting denominator involving the Pfaffian is common to all splits, the differences $P(a)-P(1/2)$, and hence $P$, are analytic there.

## 3. Equicontinuity of the lift kernels

This step uses direct.md, simple-upgrade.md, continuity.md, exponential-row.md and seam.md in the adjacent tracecheck folder, as well as their inputs. At macroscopic separation the lift is a prescribed half-plane arch conditioned by the event that it stays simple under projection. Use the unnormalized restriction for the following argument.


At prescribed separation of order $R$, the mass outside boxes of radius $MR$ is $O((MR)^{-5/4})$. Here is a verification of the pointwise tail. On a maximum-height dyad $H$, the two upward arms to the peak give the $CH^{-5/4}$ free arch estimate of seam.md §6 by paying the vector displacement on a refinement of one arm. If horizontal diameter exceeds $MR$, one arm witnesses diameter at least $MR/2$; pay the displacement on the opposite arm. On the first arm use the exponential width tilt of exponential-row.md (4)–(8), with no residual atom required there. This is the one-piece insertion explained in triple-gates.md (10), in the unconditioned case. The arm is untested at its marked end, and tested only at the peak. Thus the bound becomes $CH^{-5/4} e^{-c MR/H}$ for the width exception. Adding the height tail gives the stated result, first allowing arbitrary finite box cutoff and then removing it. All costs in the two-arm calculation use the peak scale, without horizontal box factors. Consequently we may work on smooth bounded approximations with a long flat patch containing both marks and remove the truncations afterwards.

In a subsequential limiting half-plane chord in such a truncation, fix a horizontal translation $v\ne0$ not equaling the endpoint separation or its negative. Almost surely either the chord and its translate are disjoint, or they intersect stably under uniform perturbations of both copies, including small changes of $v$.

Indeed endpoint contacts are excluded by boundary avoidance. For the other contacts apply the argument of simple-upgrade.md §6 to the event that there is contact but no stable intersection. The two contact times split off a nonconstant prefix, a nonconstant middle and a nonconstant suffix, so the same positive vertical-range cutoffs and intervening bridge $B$ apply. Use the same retained chronological subpaths $K,L$ as in §6, now testing near-contact of $K$ and $L+v$ or $L-v$. On a coupling the retained subarcs are uniformly close to corresponding subarcs of a compact high-probability family of good limit curves.

Require additionally that the pair of retained shapes in their actual relative positions is within $o(1)$ of the compact set of touching subarc pairs at the specified translation without stable contact. Such a restriction is available on the coupled event: stable contact on any subarcs would imply stable contact for the whole paths. The compactness argument for counting admissible slots in simple-upgrade.md §§1–2 therefore applies unchanged. More explicitly, on taking any converging sequence of relative shapes, every limit of admissible translations must yield touching without stable contact, because stability is open. The set of such translations is compact and null by §1 there, and adding or subtracting the given $v$ merely translates that null set. Hence the number of admissible slots is $o(R^2)$ uniformly, by the same subsequence contradiction. This replaces the ordinary nonintersection used in §6; it is unnecessary to prohibit lattice intersections here. The other end extension and displacement counts are unchanged. This proves the claimed dichotomy.

Taking the countable set of nonzero integer translates of a fixed circumference, the event of simplicity under projection is thus a continuity event in the curve and the circumference. Only finitely many translates need be checked in any fixed box. Geometric intersection of two translated lattice curves here coincides with failure of projected simplicity because the translation is a lattice period, the graph is embedded and endpoint separations are strictly between 0 and the circumference.

It follows that, whenever $k/R\to a,\ L/R\to b$ with $0<a<b$, changing both integers by $o(R)$ changes $h_L(k)$ by $o(R^{-5/4})$. Indeed in a common fixed smooth truncation use the chord coupling and mass continuity of continuity.md and the subsequential dichotomy just proved; then send the truncation size to infinity by the first paragraph. The same holds for $K_L$. These functions are also bounded after multiplying by $R^{5/4}$ on compact aspect ranges by comparison with the half-plane kernel.

## 4. Inversion

For all integer $0<k<L$,

$$
S_L(k+1)-2S_L(k)+S_L(k-1)=-2 K_L(k)
$$


by the cyclic count
$S_L(k)=\sum_{j=1}^{L-1}\min(j,L-j,k,L-k)K_L(j)$. On circumferences divisible by four use the convergence of $L^{-\alpha}S_L$ and discrete summation by parts against smooth tests compactly supported in $(0,1)$. This yields weak convergence of the density $L^{5/4}K_L$ there to $-P''/2$. The equicontinuity in §3 upgrades this to locally uniform approximation and removes the congruence restriction on $L$ by comparison to the nearest admissible circumference. The identity for the sums then extends their convergence to all $L$ by Riemann summation, since $K_L(j)\le C\min(j,L-j)^{-5/4}$ controls the two omitted end intervals.
