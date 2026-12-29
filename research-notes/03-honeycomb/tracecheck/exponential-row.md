# Single-row control at the angular critical order

Working argument, 29 December 2026. All preprint inputs and the auxiliary working notes below are treated as hypotheses. In particular these bounds by themselves do not establish conformal invariance.

## Statements

Use MC, PC, RT and the conventions of `../positivity/visits.md`, henceforth V. Set $\alpha=3/4,\ p=1/4,\ \eta=2\cos(3\pi/8)$. The variable for the complex row is $\delta=1-B$. In the half-plane above a straight pure wall take the normalized rightward arch law of V from any port. Let $N_t$ count horizontal intervals of a grid of spacing $t\ge1$ touched by the projection of the visits to heights below $t$. We will use the stronger estimate

$$
{\mathbb E}[e^{b(N_t-C)_+}-1]\le C t^{-p},\qquad b>0.
 \tag{1}
$$

The bounded subtraction is essential, and the constants are absolute. No condition on the terminal port is imposed.

Let $D$ be a bounded disk-type domain on the inner side of a supporting wall, with a consecutive interval $I$ of $n$ ports there. We always use regular honeycomb weights in the base. Assume that the probabilities $w_i$ for the rightward half-plane arch from port $i$ to leave $D$ satisfy $\sum_{i\in I}w_i\le C_D n^\alpha$. For the single row with exterior wall vacant spanning $I$, side-to-side partition function $P_D$ as in V, we claim

$$
|P_D(B)|\le C\exp(C n|\delta|^{1/\alpha}),\qquad |\delta|\le c.
 \tag{2}
$$

In fact the same bound holds for the sum of absolute multiaffine monomials in V §6 at $|\delta_i|\le|\delta|$. A corresponding version holds for a subinterval of $I$, with the original $n$ and constants. Constants in (2) may depend on the indicated $C_D$.

For the second assertion take external marks $a,b$ of heights at least $c_D n$ above the wall, separated by at least $c_D n$. Assume $D$ has diameter $O_D(n)$ with the uniform local pure marked patches and exterior access of `direct.md` at $a,b$. This allows nonconvexity away from the prescribed wall and marks. In the domain enlarged by that row with vacant exterior sides, write $h_+(a,b)$ for the marked chord sum and $h_D(a,b)$ for the base sum. Then

$$
|h_+(a,b)-h_D(a,b)|
 \le C_D n^{-5/4} \big(|\delta|n^\alpha\big)\exp(C_D n|\delta|^{4/3}).
 \tag{3}
$$

Thus under the ordinary corridor lower bound the right side is at most $C_D h_D(a,b)\exp(C_D n|\delta|^{4/3})$. The restriction $|\delta|\le c$ in (2) and (3) can be enlarged to any fixed compact range by increasing constants, by taking absolute weights in the row expansion for $|\delta|\ge c$.

The proof strengthens the valley and tag arguments of V. In particular the horizontal thin-subarc estimate (5) there is used, not just its application to (6).

## 1. Exponential width tags inside the ordered tests

We use the alternating-chain estimate (2) and mixed-scale Z bookkeeping (3) of V. Let $r$ be a jump-height dyad. Call a tag on a full irreducible $I$ hereditary if it implies the same event on every free bridge containing $I$ as a subarc (up to translation and the chosen orientation). The two tags needed are

* horizontal diameter at least $wr$, for $\operatorname{ht} I\in[r,2r)$,
* existence of a subarc of vertical range at most $T$ and horizontal diameter at least $wT$.

For either tag let $u\le1$ bound the relative free-height vertical bridge mass on scales comparable to $r$, including the enlarged fixed range in MC Lemma 6.3. We can take

$$
u=\min\{1,C(1+r/T)^C e^{-c w}\}
 \tag{4}
$$

by V §§3–4. In the diameter case use vertical range $2r$ on the tagged piece, so $T=2r$, with $w$ adjusted by a fixed factor. It is the existence of this subarc, not confinement of the full larger output, which is inherited.

For such a tag on the designated giant one has, with an absolute $\tau>0$,

$$
\nu\{r\le J<2r,\mathrm{tag}\},\
 F_{\mathrm{tag}}(h,r,0),\
 F_{12,\mathrm{tag}}(h_1,h_2,r)
 \ \le C r^{-\alpha}u^\tau .
 \tag{5}
$$

Here $F,F_{12}$ are as in MC §6. The argument for $F$ is in V §1. To include the paired test, keep the same tag on the joint giant in the two-hairpin first moment of MC Lemma 6.3. The union of tagged outputs is charged by $C r^\alpha u$, since the giant survives intact. The unchanged untagged representation second moment thus gives the same $u^{1/2}$ gain for $X_{12}$. Padded single-jump counting gives $u$ for the jump law. In the paired induction of MC pp. 38–39 the early main-birth branch has a retained paired test at smaller height and the same tagged giant. After peeling off a side at later birth the remaining shared integral is precisely the single tagged $F$, or the fresh tagged jump if both sides peel. Earlier marked worker jumps use the ordinary untagged estimates. The regular-history failure uses the same smaller-test envelope with the same tag in its shared factor, and can be taken uniformly small with the entire giant exposed. Thus the original induction absorbs the same coefficients on dividing throughout by $u^{1/2}$; one may take $\tau=1/2$. This explanation uses the unchanged **untagged** second moments and ordinary tests on jumps other than the original giant. The estimates are uniform for every allowed test height.


Here is the additional control needed on strings that are **not** giants. For any one of the following strings, restricted to height at most $S\ge1$, insert the factor

$$
e^{b\,\operatorname{diam}_x/S}.
 \tag{6}
$$

With $b>0$ sufficiently small this changes the ordinary mass bound by only a constant.

1. An ordinary renewal-occurrence string up to height $S$, of mass $O(S^\alpha)$, or an ordinary stopped renewal string to height at most $S$, of mass $O(1)$.
2. Either stopped string in $E(h)$, $h\le S$, of joint mass $O(h^{-\alpha})$.
3. A worker string in $F(h,r,0)$, or in $F_{12}$ on the side with height $h$, with $h\le S$. The joint mass is $O(r^{-\alpha})$.
4. The prefix preceding the designated giant on one side of either $F$ test, with $h\le S$, again of joint mass $O(r^{-\alpha})$.

To verify this, write $J_i,W_i$ for the heights and horizontal diameters of the successive jumps. Convexity, with weights $J_i/S$ and a remaining atom at zero, gives

$$
e^{b\,\operatorname{diam}_x/S}
 \le 1+\sum_i (J_i/S)e^{b W_i/J_i}.
 \tag{7}
$$

For a single marked jump of dyadic height $a$, the tilted fresh-jump mass, or tilted $F(g,a,0)$ mass when the jump is designated, is $O(a^{-\alpha})$ by (4)–(5). This applies also to the reverse orientation. Below, birth dyads refer to one plus the birth height; bounded test heights can be treated by retaining only the empty prefix.

In 1 the available birth count up to $S$ is $O(S^\alpha)$. The remaining occurrence string, if used, costs $O(S^\alpha)$, already allowed in its untagged bound. Summing with $a/S$ over dyads $a\le S$ gives a bounded multiplier. In 2 the marked birth dyad $g$ is $O(h)$. If that birth is very early, below a sufficiently small fixed multiple of $\min(a,h)$, retain $F(\lfloor \min(a,h)/2\rfloor,a,0)$ using the marked jump. No separate early birth count is needed. Otherwise retain $E$ at a small fixed fraction of $g$, then the birth count $O(g^\alpha)$ and the fresh marked jump. The remaining futures have mass at most one. These cases cost at most

$$
C a^{-\alpha}(1+\log_+(h/a)).
$$

Multiplying by $a/S$, summing and using $S\ge h$ gives $O(h^{-\alpha})$.

For 3 let $f$ be the designated giant's birth dyad and $g$ the marked worker jump's birth dyad, both $O(h)$. Use exactly the three birth regimes on MC pp. 36–39, now with the marked jump from (7). With a sufficiently large fixed $L_*$ depending on the test constants:

* If $f<g/L_*$, retain the earlier $F$ test at a fixed fraction of $g$ (paired, with the opposite side unchanged, if necessary). The retained worker stop is before or at the marked birth. Restarting there costs $C g^\alpha a^{-\alpha}$ for the marked jump and its birth count. The earlier test already includes the giant prefix, with mass at most $C r^{-\alpha}$.
* If $g<\min(f,a)/L_*$, retain the earlier single $F$ test at half of $\min(f,a)$, designating the marked worker jump. It costs $C a^{-\alpha}$. Count the later giant birth at cost $C f^\alpha$, then charge the giant or its remaining opposite-side integral at cost $C r^{-\alpha}$.
* Otherwise retain $E$ at a small fixed fraction of $\min(f,g)$, then both birth counts. This costs $C\max(f,g)^\alpha$ before the tilted marked jump and the giant or remaining opposite-side integral. Summing the retained dyads gives $C h^\alpha(1+\log_+(h/a))$, since for $f\le a$ the dyads are comparable and for $f>a$ the smaller is at least $a/L_*$.

In the first two regimes the *later* birth factor alone is summed, giving at most $C h^\alpha$. The result over all three for this $a$ is bounded by

$$
C r^{-\alpha}(h/a)^\alpha(1+\log_+(h/a)).
 \tag{8}
$$

In each restart, use the smaller test before the marked renewal and drop later restrictions. For paired tests the remaining opposite-side integral is the single $F$ bound because $L_2\ge L$, as in MC. No independence of two tests of one giant has been imposed.

For 4 the marked jump is on the prefix *before* the designated giant, so $a\le h$. For all births sufficiently early relative to $a$, retain the single $F(\lfloor a/2\rfloor,a,0)$ test at the marked jump. This already includes its own entire earlier prefix, and the worker's later future is free. For each later birth dyad $g\gtrsim a$, retain $E$ at a small fraction of $g$ followed by the birth count. In both cases the marked jump has been charged at cost $C a^{-\alpha}$. The later prefix from this jump to the designated giant costs $C h^\alpha$, followed by $C r^{-\alpha}$ for the giant or the remaining opposite-side $F$ integral. This again gives (8). Finally,

$$
\sum_{a\le S\ \mathrm{dyadic}}\frac aS(h/a)^\alpha(1+\log_+(h/a))\le C.
$$

Thus (7) proves (6) in all cases. Several tilts within any one test can be combined by Hölder, with a fixed reduction of $b$, since a single or paired test has only boundedly many strings.


## 2. Simultaneous low-band tilts

Fix a large constant $A$, to be chosen, and write $T=At$. For any bridge incident to a valley, with one endpoint at height at most $t$, peak height of dyadic scale $R\ge At/2$, let

$$
L_T=\sup\{\operatorname{diam}_x(J)/T:\ J \text{ a subarc with all heights }\le T\}.
$$

It suffices here to include only the connected piece from the low endpoint until the first reach of $T$. The supremum over all such subarcs is also bounded by the argument below. For every fixed $\epsilon>0$, the gains used in V §2 are valid with the factors $e^{b L_T}$ on all these arms, at extra cost at most

$$
C_\epsilon (R/t)^\epsilon
 \tag{9}
$$

per arm. The positive $b$ may depend on $\epsilon$, but neither $b$ nor $C_\epsilon$ depends on $A$. In (9) use the ordinary Z improvement (3) of V with its own fixed exponent loss $1/8$.

The verification is as follows. In the mixed-scale turn argument, split an arm into the stopped strings at its ends, any B jump(s) counted separately, and the M residual if present. A Z uses its common jump only once. The initial portions of the G stops or the prefixes before B jumps have height at most a small fraction of the relevant turn scale. At the valley this is $O(t)$. At a peak with $R\gg T$ these strings cannot meet the band below $T$; for $R\le C T$ they have height $O(T)$. Thus every string here that can contribute to $L_T$ has height $O(T)$ except possibly B jumps and M residuals. The contribution from ordinary strings is covered by (6) at $S=C T$. When tested worker strings are split into their earlier test portion and later continuation as in the turn proof, both portions are bounded the same way, using the original birth count even if it is smaller than $T^\alpha$. For example an occurrence continuation up to $C d\le C T$ uses 1 at scale $C d$ to retain $C d^\alpha$, and a good worker continuation stopped at its first renewal above the remaining threshold uses 1 at $C T$. For zero or bounded scales use the trivial empty-test convention.

For B jumps use (4)–(5). Integrating the thin-subarc tail gives the tilted bound with arbitrarily small polynomial loss $C_\epsilon(1+R/T)^\epsilon$ relative to its jump or test bound, by reducing $b$. In detail, $\min(1,C X^K e^{-cw})\le C X^{K\theta}e^{-c\theta w}$ for any $0<\theta<1$. This allows any prescribed positive power in $X=1+R/T$. A B jump tested at both ends counts once. If a return tag is imposed as well, take a fixed fraction of the existing return gain by Hölder against this tilted estimate. The return dyad sums in `../continuum/ordered.md` are unchanged in order, since only a strictly positive exponent is required there. At a mixed-scale turn of scale $s$ and jump dyad $j\gtrsim s$, the return sum is still at most $C(1+\log(j/s))^C$, so the Z saving with loss $1/8$ remains available. The height dyads for a B jump in an M piece still sum against $j^{-\alpha}$. In this argument put the polynomial loss into (9) using the arm scale $R$, independently of the actual jump dyad $j\le C R$. The sums therefore require no new dyadic loss.

For the M residual at scale $R$ write $K(j)=R^{-\alpha} B_j$ on $0\le j\le C R$. Thin-subarc tails on this measure have total mass at most $C u$ as in (4), by the vertical version of V (5) with free heights up to $C R$. Consequently the kernel tilted by $e^{b L_T}$, where now the test can use any subarc of vertical range at most $T$, has $\ell^1$ mass at most $C_\epsilon(R/t)^\epsilon$. On a translated window of $w$ heights, $1\le w\le C R$, the original kernel has

$$
\|K\|_1\le C R^{-\alpha}w^{1-p},\qquad
 \|K\|_2\le C R^{-\alpha}w^{1/2-p},\qquad
 \|K\|_3\le C R^{-\alpha}w^{1/3-p}.
$$

For $w\asymp t$ or $w\asymp R$ the first two bounds persist up to $C_\epsilon(R/t)^\epsilon$ with the tilt. Indeed the kernel carrying the thin tag of width $v T$ has $\ell^1$ norm at most $C u$ and $\ell^3$ norm at most the untagged bound. Interpolating gives its $\ell^2$ estimate $C R^{-\alpha}w^{1/2-p}(R/w)^{\alpha/4}u^{1/4}$. Interpolate again with the untagged estimate with an arbitrarily small fixed power and integrate the resulting exponential tail, just as above. The $\ell^1$ argument is the same without the first interpolation. This gives the identical translated-window estimates, including the $\ell^2$ estimate needed for an exact height sum, up to (9).

Every subarc contributing to $L_T$ has its horizontal diameter bounded by the sum of those of its portions in these boundedly many successive factors. Recoding the two ends changes the needed heights and widths by only bounded constants, so enlarge $T$ by a fixed factor if needed. Thus the product of the preceding tilts pays the required factor on the arm. For emphasis, the restrictions used are on the **full** jump when it is a B jump, on the full residual regardless of its displacement for thin tags, and on bounded-height prefix or worker strings in (6). In applying a smaller test to a tilted worker one always discards the original test after retaining the necessary earlier tested prefixes. One need not condition a renewal process on a distant terminal level.

The argument above applies the turn proof once to the chain, with its individual disjoint test integrations. Integrate M residuals first, imposing their joint window constraints uniformly in the remaining data. Then the ordinary strings outside tests, then the original tests including the complete shared jumps. Hölder for combining tags is used **within each bounded-size test**, never across the whole chain. This is what permits a fixed tilt on any number of consecutive arms.


## 3. Exponential near-contact counts

Use the retained components of V §2. For a half-plane arch that reaches $At$, let $k+1$ be the number of components below $At$ reaching height at most $t$, with the first and last included, so $k\ge1$. Take the alternating chain of the $2k$ arms there. At peak scales $R_i\ge At/2$, the bound in V §2 was

$$
C^k t^{-p}\prod_{i=1}^k(t/R_i)^p.
$$

To see that all its factors are preserved before (9), the tilt just proved permits the same difference window at each peak, using two M kernels by their full $\ell^2$ norms, one M by its translated $\ell^1$ norm, or the two Z gains. The global exact height difference is imposed at a peak with two M kernels if available. Otherwise the two extreme M arms are in distinct peaks and use the translated $\ell^2$ bounds on windows of width $Ct$, as in V. All other requirements are those of the same turn proof. With the tilts this gives

$$
C_\epsilon^k t^{-p}\prod_{i=1}^k(t/R_i)^{p-2\epsilon}.
$$

Take $\epsilon<p/4$ and then $A$ large enough for geometric summability over all choices of $R_i$ and $k$, allowing also a factor $e^{2k}$.

The number $N_t$ is at most $2(k+1)+A\sum L_T$ summed over these arms, since each component is split at its minimum and its projected interval has length at most the sum of those two ranges. Thus for small enough $b'>0$, the expectation of $e^{b'N_t}$ on reaching $At$ is $O(t^{-p})$. If the maximum height is below $At$, the exponential width estimate (6) of V applies directly with $T=At$. This gives (1) after increasing the bounded subtraction. An arbitrary grid shift or fixed rescaling of $t$ affects only constants.

### Remote external arms

We need a variant for the measure $\mathcal A_a$ of ordinary base chords from the fixed mark $a$ to any port of $I$. It has mass at most $C_D n^{-p}$, and for any small fixed $\epsilon>0$ the following is valid with sufficiently small $b_D>0$:

$$
\int e^{b_D N_t(\gamma)}\,d\mathcal A_a(\gamma)
 \le C_{D,\epsilon} n^{-p}(1+n/t)^\epsilon,\qquad 1\le t\le C n.
 \tag{10}
$$

The untilted mass follows from `direct.md` (or its one-mark variant below). To avoid any endpoint-chart issue on $I$, here are the details of the one-mark variant, which does not require the terminal port to be in the middle of a flat patch.

Read the path from the wall port towards $a$. Translate the wall port to the origin and ignore the horizontal constraint. In this upper bound the original horizontal translation is recoverable from the terminal location and the prescribed $a$, so there is no factor $n$. The remaining prescribed **vertical** difference is $h_a\asymp n$. If $t\ll_D n/A$, keep the low components as above. There is an initial one, and there need not be a final one. Let their number be $k+1$ with $k\ge0$, and take the $k$ complete peaks between their minima. At the last minimum $v$ the remaining path stays at height at least that of $v$: within this component by minimality, and afterwards since there are no more returns to height $t$. Apply the two-trial cut of `direct.md` §1 to the remaining path from $v$ to $a$, with height $h_a-y_v$. Its initial part is now a weak upward bridge of span comparable to $n$. Its first reach of $At$ occurs on that part, provided $t$ is below the stated small multiple of $n$. Only the terminal end needs the extension of §§2–3a there. In the case $k=0$ this initial bridge starts at the original wall port.

Apply §4 of `direct.md` to the interior macroscopic bridge of this last construction, now imposing just the vertical difference of the whole path. A successful M of residual height at least $\delta' n$, with dyadic probe parameter $\delta'$, has normalized height atom at most $C n^{-1}(\delta')^{-p-\alpha/4}$ by $B_j\le C(1+j)^{-p}$ and scale at least $c(\delta')^{1/4}n$. Thus the charge there with the worst probe loss is at most $C n^{-1}(\delta')^{-2}$ in place of its vector charge. All other failure gains and the summable estimate (7) of that note apply unchanged. After removing the vertical equation the terminal extension uses only local support and exterior access at $a$. These hold uniformly because the whole original domain translates with the slot. The trial placement factors are valid for any reconstructed path, since its $v$ and the height difference at the start of this last construction are then known. The chosen successful or failed triples lie inside the macroscopic interior bridge. Their tests do not alter any low-component probes or use the M residuals of the initial weak bridge or earlier arms. The tilt can be carried as a factor on those original shapes, unaffected by extension of the terminal end.

Use scale $t$ at each of the $k$ valley turns, including the last one against the initial weak bridge if $k>0$. Before the displacement constraint, valley gains, and (9), the full baseline including the new terminal part is

$$
C_D^{k+1} n^\alpha \prod_{i=1}^k(R_i/t)^\alpha
$$

after summing terminal and interior trial records, as in `direct.md` §§3a–4. At each of the $k$ complete peaks use the difference window of size $Ct$, but no exact sum. This gives at least the same powers $(t/R_i)^p$ once the displayed baseline is included. The prescribed vertical difference has already supplied $C_D/n$ in the terminal part. The initial weak bridge from $v$ requires (9) at scale $n$, with no window restriction of its own. We get a total bound

$$
C_{D,\epsilon}^{k+1} n^{-p}(n/t)^\epsilon
 \prod_{i=1}^k(t/R_i)^{p-2\epsilon}.
$$

All constants per *earlier* peak can be taken independently of $A$. Choose $A$ large and convert the component tilts to $e^{b_D N_t}$ as before. This proves (10) in the indicated range. Without tilts the same estimates, or simply the terminal construction on the whole path from the wall, give $C_D n^{-p}$. For $t\gtrsim_D n/A$ the count itself is bounded by the diameter assumption, proving the remaining range.


## 4. Local collision mass

For any obstacle $\gamma$, let

$$
V_\ell(\gamma)=\sum_{x\in I}\Pr\{\xi_x\cap\gamma\ne\varnothing,\ \operatorname{diam}\xi_x\le\ell\},
$$

where the $\xi_x$ are independent rightward half-plane arches. Here we may count shared endpoints and we make no base-interval restriction. Grouping by the distance to the obstacle, the PC diameter bound gives

$$
V_\ell(\gamma)\le C\sum_{t\le\ell} t^\alpha N_{C t}(\gamma)
 \tag{11}
$$

over dyadic $t$, with bounded distances in the first bin. A constant enlargement of the top dyad makes no difference. Indeed each such $x$ must be within $C t$ of a visit below height $C t$.

For $\gamma$ an independent ordinary half-plane arch from a fixed port, (1) gives

$$
{\mathbb E}[{\bf1}_{\operatorname{diam}\gamma>\ell}
              e^{c \ell^{-\alpha} V_\ell(\gamma)}]\le C\ell^{-p}.
 \tag{12}
$$

To see this use Jensen in (11) with probabilities proportional to $(t/\ell)^\alpha$, of bounded normalizing sum bounded away from zero. The bounded part at each $t$ costs $C\Pr\{\operatorname{diam}\gamma>\ell\}\le C\ell^{-p}$. The excess in (1) costs $C t^{-p}$ even without the diameter indicator. These sum to the claimed order since $\alpha>p$. Likewise (10) gives, for $1\le\ell\le n$,

$$
\int e^{c_D \ell^{-\alpha} V_\ell(\gamma)}d\mathcal A_a(\gamma)
 \le C_{D,\epsilon} n^{-p}(1+n/\ell)^\epsilon
 \tag{13}
$$

by the same Jensen argument with $\epsilon<\alpha$.

For small-small interactions we retain the restriction in V §5. For a center $\gamma$ from $i$ of diameter at most $\ell$, let $\widetilde V_\ell(\gamma)$ count the same sum as in (11), but omit $i$ and require disjoint interiors of the two base intervals. Set this function to zero when the center has diameter larger than $\ell$. Then

$$
{\mathbb E}[e^{c \ell^{-\alpha}\widetilde V_\ell(\gamma)}-1]\le C\ell^{-p}.
 \tag{14}
$$

Indeed all eligible starts are within $2\ell+O(1)$ of $i$. Use V (7) on an interval centered there of length $6\ell+O(1)$, which contains the endpoint of every eligible center. This is the one step where we need RT (12.6) as used in V to control the mean of the collision mass for small centers.

## 5. Summation over the row

Use the coefficient formula of V §6. We give the bound also with any fixed set of additional obstacles $G$ in the base, meaning every arch must avoid every $\gamma\in G$. In the application $G$ has at most two elements. We claim the sum of absolute multiaffine monomials is at most

$$
C_D\exp\left(C_D n/\ell+C z\sum_{\gamma\in G} V_\ell(\gamma)\right),
 \quad z=2|\delta|,\quad
 \ell=\min\{n,\lfloor(c_*/z)^{1/\alpha}\rfloor\}.
 \tag{15}
$$

Here $c_*>0$ is sufficiently small, $z\le c_*$, and take $\ell=n$ at zero. The same applies on any subinterval with original ambient costs $w_i$ and $n$.

Given a marked index set, the coefficient's absolute value is bounded by $2^m$ times the probability every allowed index has an incident conflict, where $m$ is the marked set size. Classify **all** sampled arches of diameter $>\ell$ as large, whether allowed or forbidden. Consider first the remaining small arches. A forbidden small one is charged to one of the following:

* exiting the base, at cost $w_i$;
* hitting an obstacle, at the single-site term of $V_\ell$;
* failing the gap requirement before the next marked site, or before the right sentinel for the last site, at cost $C d^{-p}{\bf1}_{d\le C\ell}$ for the corresponding gap $d$.

The last bound uses both the diameter cap and the PC diameter tail. Every allowed small vertex with a large neighbor can be designated as a leaf of one such large vertex. To keep the remaining cover correct, first take the induced graph on **all allowed small vertices**. Cover every nonisolated vertex of this graph by an inclusion-minimal edge cover of its nontrivial components. Each component of this cover is a star, as in V. Only the isolated allowed small vertices then need assignment to a large vertex. The condition on allowed indices guarantees such a neighbor. Keep the disjoint-interval condition at the small-small edges. For leaves assigned to a large vertex keep only the collision requirement. A large vertex may have no leaves.

Freeze the $k$ sites other than those charged to gaps. Sum gap sites in each interval ending at one of these sites or the sentinel, before summing the other probabilities. The upper bound from their costs and activities, dropping even the length sum restriction, is

$$
\sum_{m\ge0}\left(C z\sum_{1\le d\le C\ell}d^{-p}\right)^m\le 2
$$

by choosing $c_*$ sufficiently small. Thus use activity $2z$ for the remaining sites and a factor 2 outside. Now drop all constraints between distinct groups and any additional conditions on eligibility, retaining only the costs just specified and all diameter conditions. For a fixed large center sum its unordered leaves using the exponential series, allowing zero leaves. The resulting weight including the center is bounded by

$$
2z\,{\mathbb E}[{\bf1}_{\operatorname{diam}\gamma>\ell}e^{2z V_\ell(\gamma)}]\le C z\ell^{-p}
$$

by (12). For a small center sum its unordered leaves using the exponential series **without** its constant term. By (14) the resulting weight is bounded by $C z\ell^{-p}$ as well. Reduce $c_*$ if needed. No multiplicity factor is needed for indistinguishable leaves: the exponential expansion over ordered choices divided by their factorial already counts every subset at least once. Summing unordered centers and singleton sites in the same manner gives

$$
2\exp\left(C z n\ell^{-p}+2z\sum_i w_i
                +2z\sum_{\gamma\in G} V_\ell(\gamma)\right).
$$

Since $z\ell^\alpha\le c_*$, the first term in the exponent costs $C n/\ell$ and the second $C_D(n/\ell)^\alpha$. This proves (15), and $n/\ell\le C(1+n z^{1/\alpha})$ proves (2).


## 6. The remote marked chord

A chord using the new row has a first and last visit to the interface. In increasing order of the interface ports $i<j$ they are the two exterior visits. Indeed row links pair consecutive visits since the outer side of the row is empty, while base links are a noncrossing matching with two defects going to $a,b$, neither of which can be enclosed by such a matching. Before the first defect or after the last, any visits would be matched internally on both sides, producing a closed component. Between the two defects successive base links must pair consecutively, again to avoid a closed component. This is the two-defect variant of the argument following (34) of the strip preprint. The two base arms are ordinary disjoint chords, with assignment to the marks determined by cyclic order.

The row excursion between ports distance $d$ weighs $AU B^{d-1}=\eta\delta B^d$, where $A,U$ now denote the row weights of the strip preprint. Therefore with $i,j$ and the two exterior arms $\gamma_1,\gamma_2$ fixed, the remaining sum is exactly

$$
\eta\delta B\, P_{D;\{\gamma_1,\gamma_2\}}([i+1,j-1];B).
$$

The inner side-to-side row uses the stated subinterval and requires avoidance of both arms. One can verify the factor directly: for inner base arches of lengths $d_1,\ldots,d_m$ the power of $B$ for the full excursions is $j-i-\sum d_r$, one higher than the power for the subinterval partition. For an empty subinterval the latter equals one.

Apply (15), then drop the mutual restrictions between the arms. The two independent positive measures are bounded by (13), after choosing $c_*$ sufficiently small:

$$
|h_+(a,b)-h_D(a,b)|
 \le C_D |\delta| e^{C_D n/\ell}\,
      n^{-2p}(1+n/\ell)^{2\epsilon}.
$$

Absorb the last polynomial in the exponential and use $-2p=-5/4+\alpha$. This is (3). For $|\delta|\ge c_*/2$ on a fixed compact set, the crude exponential bound follows from the same formulas by summing absolute row weights per site, since the total one-sided ordinary arch mass at a fixed port is $1/\eta$. This argument needs no complex weights in the base.

### Scope

The constants above are uniform under the stated geometric hypotheses. No estimate here concerns a rapidity line in the interior, multiple complex rows, or boundedness along fixed rays in the spectral strip. The order $4/3$ in (2)–(3) is an upper bound for growth. It gives no little-oh improvement at that order.
