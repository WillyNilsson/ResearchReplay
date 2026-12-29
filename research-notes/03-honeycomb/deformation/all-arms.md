# Gluing any fixed number of adjacent launches

Working argument. Use the same preprint estimates as in three-survival.md (TS), conditional.md (C), and direct.md (D), together with the proposed packed-cylinder calculation of packs.md (P). The lower-bound induction also requires an exact strip identity (I) below. All contributions from the preprints are treated as imports. This argument concerns orders and positivity. It does not identify a limiting curve law.

## Quantities and claims

Use height in lattice bands, $\alpha=3/4$. For fixed $k\ge1$ set

$$
\Delta_k=k(3k+2)/8,\qquad \sigma_k=\Delta_k-5k/8=3k(k-1)/8.
$$

Let $S_k(t)$ be the probability that $k$ independent upward infinite renewal walks launched at consecutive ports $0,\ldots,k-1$ stay disjoint through their respective first hits of height $t$. Let $G_k(H)$ be the critical mass of disjoint strict bridges with these starts to arbitrary exits on the line at height $H$, and $T_k(H,y)$ the same sum with exits at $y,\ldots,y+k-1$. The horizontal coordinate uses the appropriate stagger at each height. Let $P_k(m,n)$ be the physical half-cylinder mass in P of $k$ disjoint nested walks between two such packs with gaps of $2m,2n$ vacant slots on a circle of $2(m+n+k)$ slots. Write $A_k(H)$ for nested planar arches with this pattern in the half-plane, the packs separated horizontally by $H$.

The proposed orders are

$$
\begin{split}
 S_k(t)&\asymp_k t^{-\sigma_k},\\
 G_k(H)&\asymp_k H^{-\sigma_k-k/4},\\
 T_k(H,y)&\asymp_{k,M}H^{-2\Delta_k}\qquad(|y|\le MH),\\
 P_k(m,n)&\asymp_{k,\delta}(m+n)^{-2\Delta_k}
    \quad\big(\delta<m/(m+n)<1-\delta,\ 4\mid m-n\big).
\end{split}                                                     \tag{1}
$$

The lower comparison for $P_k$ will work at any comparable gaps, and for $A_k(H)$. It gives strict positivity of P's proposed analytic limit, in the indicated residue class. All upper bounds displayed above are independent of (I). The upper bound for $T_k$ holds with no restriction on $y$.

## 1. Localization at polynomially small cost

Write $W(t)$ for the maximum absolute displacement in the horizontal direction from launch through first $t$, and $L(t)$ for the horizontal diameter between first $\lfloor t/4\rfloor$ and first $t$. We need

$$
\mathbf P(W(t)>jt)\le C_p j^{-p},\qquad
 \mathbf E[f\,\mathbf1_{\{L(t)>jt\}}]\le C_p j^{-p}\qquad(1\le j\le t),           \tag{2}
$$

for each finite $p$, with the first bound holding for **all** $j\ge1$. Here $f$ is any normalized nonnegative weight measurable through first $b_t=\lfloor t/100\rfloor$ as in C (trivial when $b_t=0$).

For either event it suffices to visit the intrinsic renewal $U_t\le M_0t$, for an absolute $M_0$. In fact condition on the **whole history through first $t$**. By C §4 at height $4t$, applied to that normalized history and using $U_t\le U_{4t}$, the conditional probability of this restriction is at least $1/2$. Thus we lose a bounded factor even for the rare width event. Append a free bridge of height in $[t,2t]$ after $U_t$. A resulting ordinary bridge of height at most $(M_0+2)t$ has the stop intrinsically determined. Divide the resulting upper bounds by $ct^\alpha$ as in TS §1. Without $f$, the first assertion now follows from the width estimate for ordinary occurrence strings in exponential-row.md (EW) §1, (6).

For the second assertion use the initial peeling of TS §1 with window $[t/8,t/7]$ and cap $t/5$. The entire tested subarc follows the initial marked piece. Here are uniformity details of the tail estimate needed in this use of peeling. For $a\le\lceil\log t\rceil$ nonterminal peels the tail in the normalized collar measure is at most

$$
C^{a+1}(a+1)^{-c a}.
$$

Indeed at the truncated frontier the common spreads are between $ct$ and $Ct$, the sum of the drops is at most $Ct+O(a)$, and close pairs differ by at most $Ct/\sqrt{a+1}+O(a)$. All turn thresholds of scale $ct(a+1)^{-1/100}$ are large, with rounding harmless. Use the close-pair and excess-BB counts in TS §1. The count of frontier records is exponential in $a$ before these gains, since the windows are fixed and each bounded recoding has bounded multiplicity. For clarity about repeated splitting, the retained first piece can be split as an actual weak bridge with the original height projection, doing the local turn recodings once on the final frontier. Equivalently preserve the bounded endpoint records until that time. The old turn tests are needed only to fixed small fractions of the incident spans, and the final initial piece's headroom is a fixed fraction of $t$. On a terminal split with any retreat scale $D$ the extra cost is $C(D/t)^{1-\alpha}$ after including the trial placement, exactly as in TS §1. None of the $a$ large pairs relies on this terminal split. In particular the cost of truncating at $\lceil\log t\rceil$ is $O_p(t^{-p})$.

At each **finished** count $a<\lceil\log t\rceil$ we also have the cruder bound $C_p^{a+1}$ with $(1+L(t)/t)^{2p}$ inserted. Take fixed-fraction thresholds in this bound, retaining the terminal trial gain. To see the effect of the insertion, use the decomposition into stopped strings, tagged bad jumps, and occurrence middles of TS §1. On a string of total jump height at most $Ct$, convexity bounds every moment of the normalized diameter by a constant times one plus

$$
\sum_i (J_i/t)(W_i/J_i)^{2p}
$$

for $2p\ge1$, where $J_i,W_i$ are the jump height and horizontal diameter. For ordinary strings this is EW (5)–(8). For the worker string against the special obstacle $\mu_r$ of C, use precisely the three birth regimes in TS §1, now with the power $2p$ on the tagged worker jump. The tilted ordinary fresh-jump and designated-giant charges remain $C_p s^{-\alpha}$ at jump dyad $s$ by EW (5). The other designated factor there is 1 instead of $r^{-\alpha}$ by C. Thus relative to the same test the sum costs at most

$$
C_p\sum_{s\le Ct}(s/t)^{1-\alpha}(1+\log_+(t/s))=O_p(1).
$$

No diameter test is applied to $\mu_r$ or any string of the marked initial piece. If return tags are required, use the geometric mean with the unmodified tagged bound, using power $4p$ first. This leaves summable return dyads as in TS §1. Summing over the $O(a+1)$ constituent strings with the elementary power inequality costs at most a polynomial in $a+1$, absorbed in $C_p^{a+1}$. The bounded local recodings add at most $O(a+1)$ to the diameter. Applying Cauchy–Schwarz to this moment bound and the count tail and summing $a$ gives (2). Bounded $t$ in the second assertion is harmless.

To use (2), put

$$
B(R)=1+\sup_{1\le s<R} s^{\sigma_k} S_k(s).
$$

For $M\ge4$, the probability of survival to $R$ together with at least one width greater than $4MR$ is at most

$$
C_{k,p} M^{-p} R^{-\sigma_k} B(R)
                 \qquad(p>2\sigma_k+2).                               \tag{3}
$$

Use the successive scales $t=R,\lfloor R/4\rfloor,\ldots,1$, stopping when the next is zero. If all the increments have width at most $jt$ for $j=M\sqrt{R/t}$, their sum is at most $2MR$. For $j\le t$, condition on all individual histories through $b_t$ and retain only survival there. This costs $C_p j^{-p} S_k(b_t)$ for one offending increment, with $S_k(0)=1$. For $j>t$, drop all survival conditions and use the unconditional estimate of order $p+\sigma_k$ on $W(t)$, which costs at most $C_p j^{-p} t^{-\sigma_k}$. Sum the geometric series and the $k$ choices to obtain (3).


## 2. Two packs can be joined in fixed corridors

Use TS §§1–4 and §7. Fix $\epsilon>0$. From independent histories surviving to $R$, with widths bounded by $4MR$, use the same common random level $j\in[R/3,R/2]$, separation $10dR$ and windows of radius $3dR$. Enlarging the width bound by $O(R)$ for harmless local records, let $Z$ be the mass of retained disjoint inputs as in TS §4. Use one fixed choice of $j$, center windows and discrete labels maximizing this mass. The number of choices **apart from** $j$ is bounded in terms of $k,M,\epsilon$. The choice of $j$ is averaged. Thus

$$
S_k(R)\le C_{k,p}M^{-p}R^{-\sigma_k}B(R)
      +\epsilon S_k(\lfloor R/100\rfloor)+ C_{k,\epsilon,M}R^{-k\alpha}Z. \tag{4}
$$

In particular the bound multiplying $\epsilon$ does not depend on $M$. Indeed TS's selection error estimates apply before imposing any width restriction. The retained inputs, after forgetting histories, must fit in a box of horizontal radius $(4M+C)R$, since their original subarcs are before first $R$ with bounded end changes. They are either good prefixes at a single cut or qualified pairs consisting of $A$ and a short worker prefix. All further labels and bins are chosen as in TS. After sorting, the windows are in the order of the starts. One can see this by extending the disjoint inputs in their respective windows to $2R$ as in TS §5, and using planarity. No implicit near-boundary order is needed away from these windows.

Take two copies of these retained ensembles, translating their roots by a distance at least $(10M+C')R$ along the wall, so the boxes are disjoint. They may also be placed at opposite walls of a strip with separation at least $10R$, by a lattice isometry, in either case keeping all distances $O(R)$. In the single-wall case pair the windows across in reverse order, and in the two-wall case in physical left-to-right order. On any side with a qualified input keep TS §5's fixed short arch and freely chosen long arch of mass at least $cR^{-1/4}$. Denote by $g,l$ the counts of good and qualified inputs on **one** pack, $g+l=k$.

From each resulting launch (the cut of a good prefix or the far end of a long arch) require a route first strictly upward in the local orientation, in the same windows as TS. At qualified launches stay in the narrow corridor of radius $m_*$ around the far endpoint up to height $R$ and impose TS's renewal requirement at depths between $e m_*/5$ and $e m_*/3$ from the peak. Here $m_*$ denotes the small macroscopic worker scale called $m$ in TS, and the requirement means a single crossing in the local leg. Use tubes for the central connections of fixed positive relative width. They leave the initial windows only above height $R$ on their own side and cannot return near any launch from the outside. More explicitly take vertical legs until height $2R$, then for the nested case use successively higher roofs, the outer roofs above the inner ones by fixed multiples of $R$. For the strip case join the ordered legs by linear interpolation across the middle third. Allow small open neighborhoods with positive clearance between tubes. Near each end use a local flat cut at that launch, and do not allow any other part of the central connection in its local patch or below that cut in its window. In the single-wall case a return down the other leg occurs at horizontal distance $\gtrsim R$. In the strip the other leg is also a distance $\gtrsim R$ away. In both cases each of the two launch windows has direct access to the exterior in the downward direction of its own side.

For every pair the permitted central connections have total weight $\gtrsim R^{-5/4}$ **without marking** the required renewal(s). Without renewals this is the corridor lemma of trace.md §Connector, uniformly in the chosen endpoints by compactness, with a smaller margin than the window width. To include $s\in\{1,2\}$ required renewals, count one mark in each prescribed interval. At each mark use a free narrow strict bridge of length $\asymp R$ from the launch to this level of mass $\gtrsim R^{-1/4}$, using a smaller window, and the central corridor lemma again from the marked ports. The first moment is at least $cR^{s\alpha-5/4}$. For two marks per end take the lower and then the higher, with intervening bridge cost at most $\sum_{h\le CR}B_h\le C R^\alpha$ including equality. Here and below $B_h$ denotes the ordinary free-end bridge mass. The central chord between the higher marks costs $C R^{-5/4}$ by D, uniformly over the allowed locations. Indeed the remaining chords are in a fixed bounded box with flat supporting patches at the two new marks and exterior access along the two legs. The single crossings before first reaching $R$ ensure the local support there, and the corridor restrictions exclude later visits. Thus the second moment is $O(R^{2s\alpha-5/4})$, proving the claim by Cauchy–Schwarz.

Let $N$ count input representations of the completed disjoint $k$-tuples, with integral under critical weights and no extra marks. Write $V$ for the mass of any ensemble containing these outputs with their planar weights. Then

$$
\int N\ \ge\ c Z^2 R^{-5k/4-l/2},\qquad
 \int N^2\ \le\ C Z^2 R^{-5k/4+2\alpha g+l/2}.                         \tag{5}
$$

For the second bound compare two representations separately at each end of each arc. All the compared launch data are intrinsic to the corresponding prefix through first reaching height $R$. On a good side retain the lower prefix and sum the gap strict bridge to the higher one, at cost $C R^\alpha$. Both cuts are singly crossed on this prefix. On a qualified side the short turn is intrinsic up to bounded records. Read backwards from first $R$ to TS §5's common level at depths in $[em_*/2,2em_*/3]$ throughout the bin. The maximum **after** this visit, reading toward the original root, is at the short turn, because of the required earlier renewal on the far leg. The worker and the long arch stay below that maximum, and so does the retained $A$ beyond it. Retain the lesser worker depth, then the two strict bridges of the same height between the candidate depths, and the long arch at greater depth. The strict bridges follow by the two crossings of each such depth between the short turn and first $R$. Their combined cost with the arch is

$$
C R^{-1/4}\sum_{h\le CR}B_h^2\le C R^{1/4}.
$$

What remains to be charged is the connection from the higher launch of each pair of representations at each end, that is, after the gap on the returning leg in the qualified case. The endpoint positions are fixed by the retained shapes and the gaps. The remaining central chords satisfy the same uniform D bound $C R^{-5/4}$ each. Although the two chosen ends of such a central chord may come from different representations, the local flat restrictions at each still hold, as do the box and exterior-access restrictions. All retained pieces are disjoint across the different arms as in TS §5. They meet the individual conditions and common labels defining $Z$. This proves (5), allowing bounded choices for which representation supplies each input.

It follows that

$$
V\ge c Z^2 R^{-5k/4-2\alpha g-3l/2}
                       = c Z^2 R^{-11k/4}.                              \tag{6}
$$


## 3. Upper orders and positivity transfer

Embed the translated, single-wall construction of §2 in a half-cylinder whose circumference and gaps are fixed multiples of $R$ up to bounded changes, with $m,n$ of P chosen to satisfy the parity and $4\mid m-n$ conditions. This is possible by placing the translated boxes one half-period apart, $m=n$ large enough, with all tubes strictly inside a common fundamental interval. Projection preserves the weights and is injective on the constructed paths. Thus by P and (6)

$$
Z\le C_{k,M,\epsilon} R^{11k/8-\Delta_k}.
$$

Insert into (4). Since $11k/8-k\alpha-\Delta_k=-\sigma_k$, first choosing $M$ sufficiently large and $\epsilon$ sufficiently small yields

$$
R^{\sigma_k} S_k(R)\le\tfrac12 B(R)+C
$$

for all sufficiently large $R$. This proves the upper bound for $S_k$ by induction on the integer scale.

Conversely, for **each** $k$ for which $S_k(R)\ge c_k R^{-\sigma_k}$ has already been shown, (4) with possibly larger $M$ and smaller $\epsilon$ gives $Z\ge c R^{k\alpha-\sigma_k}$. Then (6) gives the claimed lower bound $cR^{-2\Delta_k}$ for the corresponding two-pack masses. For any specified final height $H$ and bounded aspect choose $R$ a sufficiently small fixed multiple of $H$ to fit both ensembles, with constants allowed to depend on this ratio. Likewise use a small multiple of the shorter gap for the half-plane and cylinder conclusions. Only the upper estimate that gave the induction used the residue restriction. Equation (1) for $G_k$ follows directly from TS §7. For its lower bound take the continuation height $2R$ in that paragraph and use $\epsilon$ small compared to the known upper and lower constants. Odd heights follow either by the same continuation to $2R+1$ or by one extra band on each bridge with the same displacement.

## 4. Two marked histories on a single bridge

Let $f,g$ be normalized nonnegative functions of the first-hit history through $b=\lfloor c_* H\rfloor$ in the forward and reversed orientations, respectively, measured relative to the respective initial port in each orientation. Normalizations refer to the corresponding unrestricted infinite renewal laws. For $c_*>0$ sufficiently small we have

$$
\sum_{\gamma:0\to y,\ {\rm strict\ at\ }H}
                  \mathrm{wt}(\gamma) f(\gamma)g(\gamma^\leftarrow)
                \ \le C H^{-5/4}.                                      \tag{7}
$$

With $g=1$ and $y$ free, use $C H^{-1/4}$ instead.

Here are details on the simultaneous use of C. Run TS §7's fixed-depth trial tree with more than 128 disjoint interior triples. Take $c_*$ less than one quarter the minimum outer-leaf scale fraction. The first and last leaves have spans $\gg b$ and carry the two entire histories, untouched by the bounded recodings. The scale of each marked leaf beyond its protected part is comparable to the original leaf scale. In the proof of (2) of D use C on the first and reversed last leaves. Their adjacent pieces are distinct. At either marked leaf with disjoint end probes, the protected stop has mass at most one with its mark, independently of the remote test, and the same residual upper bound applies. For a common jump use C's $\mu_r$ obstacle on that end alone. The special obstacle can enter only its incident turn, either designated in a one-giant test with an ordinary neighbor as worker, or charged fresh after an ordinary earlier test. There is no paired test on a marked obstacle, since the mark itself requires no disjointness with any neighboring piece. At a shared ordinary giant of the neighboring piece the worker toward the marked leaf in a designated test stops before a possible marked obstacle, precisely as in C §2. Thus the original product bound and simultaneous unmarked middle measures are available. The normalized marks are functions of **relative** histories, so the displacement condition does not couple them after all other variables are fixed and an interior middle is varied. Use the same first-success parameter and interior residual as in TS §7 to pay $C H^{-2}$ relative to $O(H^\alpha)$ for the imposed vector, or $C H^{-1}$ for height alone, with the integrable costs of D §4. This proves (7).

In particular, choosing the two functions to be normalized individual history indicators bounds each pair of histories by $CH^{-5/4}$ times the product of their infinite probabilities. Apply this bound independently on each of $k$ arms and then sum over histories disjoint at both ends. This proves

$$
T_k(H,y)\le C H^{-5k/4} S_k(b)^2,
$$

hence the upper assertion uniformly in $y$. It also gives $C H^{-5k/4+2} S_k(b) S_{k-2}(b)$ if the first and last ends on the upper line are summed freely, the other upper positions prescribed and consecutive. Indeed use the free-end estimate on the two arms and require upper disjointness only of the middle $k-2$. Put $S_0=1$.

## 5. Lower induction

For this step assume the following strip input, needed only at one bounded aspect, or even a one-sided comparison with constants. Write $T_H[\mathbf x;\mathbf y]$ for prescribed starts and exits. Then

$$
T_{k-1}(H,y)
 =\sum_{x\le y,\ z\ge y+k-1}
 T_H[0,\ldots,k-1\,;\,x,y+1,\ldots,y+k-2,z].                             \tag{I}
$$

For $k=2$ take the empty inner pack, the two positions straddling a cut as in sa1 §10.1 in the corresponding indexing. For $k=3$ this is three-id.md. For $k\ge4$ this is a separate algebraic input. Bounded shifts of the prescribed positions are harmless provided the packs remain consecutive and the two free ends can be summed as above.

Start with $S_1=1$, so §3 supplies the lower bound for $T_1$ (also immediate from the corridor lemma). Induct using §4 on the right of (I), the upper $S_{k-2}$, and the already established lower $T_{k-1}$ at bounded aspect. We obtain

$$
c H^{-2\Delta_{k-1}}
      \le C H^{-5k/4+2-\sigma_{k-2}} S_k(\lfloor c_* H\rfloor).
$$

Since $2\Delta_{k-1}=5k/4-2+\sigma_{k-2}+\sigma_k$, this proves the required lower bound at all scales, using monotonicity of $S_k$ if necessary. Now §3 transfers it to the other lower assertions at $k$, completing the induction subject to the stated inputs.
