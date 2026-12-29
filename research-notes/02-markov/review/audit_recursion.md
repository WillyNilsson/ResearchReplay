# AI review · the recursive stability estimate and the proposed sharp bound

I checked the 973-line version of **separation.tex** with SHA-256 prefix **92b774e6**, its macros, and the 54-line proposed replacement **sharp.tex** with SHA-256 prefix **90eb7d8d**. Line numbers below are for separation.tex unless marked otherwise. I did not consult external references or other versions.

## Verdict

I found **no substantive gap in the recursive stability proof** in Sections 2, 3, 5 and 6. The maximal estimate works at states with zero original killing, including when both cuts select the same visit. The interval estimate uses the original walk for the martingale isometry, and the proof correctly accounts for the change of law. The powers of the bin count, lifetime scale and truncation threshold give a uniform contraction in the stated order of limits.

The proposed **linear order in sharp.tex is valid**. I recommend it as a replacement for lines 743–762. I give an explicit independent derivation below that shortens the averaging step. The improvements I recommend are local clarifications. The one quantifier worth making more explicit outside the recursion concerns the all-length upper bound in the final construction at line 727.

## The proposed linear bound in sharp.tex

**Lines 13–19.** On the square, the limiting one-step second moment is $S/2$ for $S=\|x\|^2+\|y\|^2$. The two-step moment is $S/2+(\|x+y\|^2+\|x-y\|^2)/4$. Rejected moves at the boundary have a vanishing contribution. This gives exactly the stated $\kappa=2((1+\epsilon)^2-1)$. Substituting $x+y,x-y$ yields the lower parallelogram inequality. For the construction providing the lower bound one can take $c=\log 2/\log(2K_2)$. Then $K_2^{c\epsilon}\le 2^\epsilon\le1+\epsilon$, and the reciprocal gap is $\sigma c\epsilon$ by lines 676–719 of the manuscript.

**Lines 21–32.** The polarization estimate is sound. Both squared norms defining $4L$ lie between $(\|x\|-\|y\|)^2$ and $(\|x\|+\|y\|)^2$, giving $|L(x,y)|\le\|x\|\|y\|$. Write $D(x,y,z)=L(x,y+z)-L(x,y)-L(x,z)$. Direct expansion gives

$$
8D(x,y,z)=Q(x+y,z)-Q(x-y,z)+Q(x+z,y)-Q(x-z,y).
$$

Using $|Q(a,b)|\le2\kappa(\|a\|^2+\|b\|^2)$ and the elementary squared triangle bound gives

$$
|D(x,y,z)|\le 2\kappa(\|x\|^2+\|y\|^2+\|z\|^2).
$$

Symmetry of $L$ gives the same estimate in the first variable. No smoothness or differentiability is used.

**Lines 34–38.** Put $N=4^j$, $V_j=\mathbb E\|Y_j\|^2$, and let $D_i=Y^{(i)}-\widetilde Y^{(i)}$ for independent pairs of copies. Conditional Jensen, conditioning on the first copies, gives $N^2V_j\le\mathbb E\|\sum_iD_i\|^2$, since $Y$ is centered. Each $D_i$ is symmetric with second moment at most $4V$. For independent symmetric blocks $A,B$, the two signs of $B$ give the same expectation, so

$$
\mathbb E\|A+B\|^2\le(1+\kappa)(\mathbb E\|A\|^2+\mathbb E\|B\|^2).
$$

At every round the sums on disjoint blocks are again independent and symmetric. After $2j$ rounds, division by $N^2$ gives $V_j\le4((1+\kappa)^2/4)^jV$. In particular the factor 4 from symmetrization is paid only once.

**Lines 40–49.** The argument as written is valid. In its comparison of four copies with four identical copies of their average, the latter cost is controlled by convexity of the squared norm. There is also a short way to make the factor 2 and the absence of an accumulation of errors explicit. For four independent copies $U_i$ of $Y_j$ put $S_4=\sum_{i=1}^4U_i$. Exact simultaneous homogeneity gives

$$
2 L(x_j/2,S_4/4)=\tfrac18 L(2x_j,S_4).
$$

Apply the preceding defect estimate to the two pairs $U_1,U_2$ and $U_3,U_4$, then to their sums. This gives

$$
\left|L(a,S_4)-\sum_i L(a,U_i)\right|
 \le 6\kappa\left(\|a\|^2+\sum_i\|U_i\|^2\right).
$$

With $a=2x_j$, division by 8 and expectation cost at most $3\kappa(\|x_j\|^2+V_j)$. Replacing each $L(2x_j,U_i)$ by $2L(x_j,U_i)$ costs in total at most $\kappa(2\|x_j\|^2+V_j)$ after the same division. Thus for $A_j=\mathbb E L(x_j,Y_j)$,

$$
|A_j-2A_{j+1}|\le\kappa(5\|x_j\|^2+4V_j).
$$

This derivation uses no assumption of exact homogeneity of $L$ in one variable. For $\kappa\le1/4$ the sum of the right sides weighted by $2^j$ is at most

$$
10\kappa\|x\|^2+
\frac{16\kappa}{1-(1+\kappa)^2/2}V
\le 74\kappa(\|x\|^2+V).
$$

The remaining term $2^j|A_j|\le\|x\|\sqrt{V_j}$ tends to zero. This proves the claimed polarization estimate even for a nonsymmetric centered $Y$. The identity

$$
\mathbb E\|x+Y\|^2=\|x\|^2+V+\tfrac12\mathbb E Q(x,Y)+2\mathbb E L(x,Y)
$$

then gives an upper bound with factor $1+149\kappa$, for example.

**Lines 50–52.** On an atom of the first filtration the first step is fixed and the second is centered. The preceding argument applies to its conditional law. The approximation at manuscript line 715 suffices for arbitrary finite sequences. Grouping and padding yield $\mathfrak t_{2,n}\le \mathfrak t_{2,2}^{\lceil\log_2n\rceil}$. In the selection of a size class, the event that the previous count equals $l-1$ at time $i-1$ is past measurable and forces the preceding selection time to be at most $i-1$. This permits testing the $l$-th selected increment against the preceding stopped sigma algebra. The remaining selection test is even. Each padded group therefore has the stated bound in $L^2$. The geometric series only needs to converge for each strict $r<(1/2+\gamma)^{-1}$. The budget removal on lines 707–715 gives $1/p_{\rm m}-1/2\le\gamma=O(\epsilon)$. Away from zero use the trivial upper bound $1/2$ for the gap.

Minor convention for sharp.tex, line 52. If zero-dimensional spaces are included, dispose of $X=\{0\}$ before taking the logarithm of $\mathfrak t_{2,2}$. The assertion for that space is immediate.

## Basic estimates and changes of walk

**Lines 79–127 and 131–143.** The power $b^{-1/q}$ for a child and Hölder over the at most $b$ visited children give the partition inequality with constant one. At each height the hierarchy partitions the coordinates, and a coordinate vector contributes $d_P^{p(\sigma-1/q)}$ once per height. The branch test on the martingale sum is exactly $d^{1/p}$. In the scalar second moment the lag-$k$ term is $-\langle b,P^{k-1}b\rangle$ by reversal of the incoming edge and conditional independence. Pairing terms proves positivity of the polynomial even at negative spectral values. The odd-part projection is contractive for the symmetric measure $n\pi_iP_{ij}$, including for complex scalar interpolation. This gives the exact constant required later.

**Lines 147–179.** Inserting an occupation mark splits a holding time into two durations with unit Jacobian. Detailed balance reverses the past to an independent killed arm with the current state as its start. The factor at the mark is $m_i$, even when $k_i=0$. In particular the directed jump intensity after integration is $c_{ij}$. For positive killing rates the change of clock preserves the initial mass and all transition and death probabilities of the jump list. Averaging the discrete estimate over independent Poisson ticks up to a rate-one death gives the input cost. For general killing, each finite path mass converges under the positive perturbation, and Fatou applies in the needed direction. In the converse the geometric law has $\mathbb P(G\ge n)\ge e^{-1}$. Conditioning gives exactly the factor $2^{p-1}(1+e)$.

**Lines 204–220.** The finite embedded jump matrix $(q_{ij}/\lambda_i)_{i\ne j}$ is transient by accessible killing in every component. Shrinking jump weights and increasing diagonal parameters preserves convergence of its nonnegative Neumann series. A component with positive source somewhere has $v_i>0$ throughout since $z_{ij}>0$ on each edge. The new conductances are $c_{ij}z_{ij}v_iv_j$, and the rates add to $\lambda_i+\tau_i$. Components with no source have zero contribution. If the entire source vanishes, all resulting integral bounds are immediate.

## The maximal argument with zero killing

**Lines 234–253.** Let $\mu_i$ denote mass reaching the crossing at $i$, with threshold $2t$. Counting occupation after that stopping time gives $\sum_i m_i h_iGf(i)\le\sum_i m_i f_i$ for every $f\ge0$, where $h_i=\mu_i/m_i$. Self-adjointness implies $Gh\le1$ pointwise because all $m_i>0$. On $\Delta\ge4t$, the initial crossing exists and the triangle inequality forces either the entire displacement or the displacement after crossing to have size at least $t$. In the walk with killing $k+\delta h$, retain the extra starts $\delta\mu_i$ and original deaths. Its contribution is bounded by the same input $D$, since conductances are unchanged. The loss of probability from the survival factor is at most $\delta Gh(i)\le\delta$. This works for an arbitrary finite initial mass. The chosen $A,\delta$ give exactly $2\delta\Pi(1)$ in line 253.

**Lines 256–266.** The key normalization can be verified before doing any estimates. Write $P^0_{ij}=q_{ij}/\lambda_i$. For a possible suffix $i=i_0,\ldots,i_d$ whose reverse first crosses at its final state $i$, one has

$$
\left(\prod_{\ell=0}^{d-1}P^0_{i_\ell i_{\ell+1}}\right)
   \frac{k_{i_d}}{\lambda_{i_d}}
 =
 \frac{m_{i_d}k_{i_d}}{m_i\lambda_i}
 \prod_{\ell=0}^{d-1}P^0_{i_{\ell+1}i_\ell}.
$$

Summing in this display gives $h_i/\lambda_i$. The forward prefix contributes $\mu_x=m_xh_x$, since the future from its terminal state dies almost surely. Any pair of such stopped prefixes and any connecting middle list concatenate into a successful list, and first crossing makes the decomposition unique. If the cuts coincide, the factor for the common visit is supplied once by the suffix. The zero-jump middle mass at $i$ is $m_i h_i^2/\lambda_i$. The denominator is positive regardless of $k_i$.

I also checked the factorization with exact rational arithmetic on a four-state example. The masses were $(2,3,5,7)$, killing rates $(2,0,0,3)$, and the pairs of conductance and oriented scalar label for edges $01,02,12,13,23$ were $(3,2),(7,-1),(5,3),(2,-2),(6,5)$. I enumerated all lists of at most nine jumps at thresholds $1,3,5,7$. Grouping by both arm lengths and the middle list, all 5,420 cells matched the products of the corresponding stopped-prefix masses, middle transitions and suffix normalization. Across the four thresholds there were 15,722 successful lists counted with multiplicity, including 1,289 coincident cuts and 13,416 with zero original killing at both cuts. This finite check supplements the identity above.

**Lines 266–281.** Multiplication of the source equation by $m_iv_i$ gives the displayed energy, with a half on the squared gradient and a full sum on the $1-z$ term because both orientations are counted. The transformed input is

$$
D'=\sum_{ij}c_{ij}v_iv_jz_{ij}w(g_{ij})\le\ell^p\Pi'(1)
$$

by $xe^{-x}\le1-e^{-x}$. Thus the weak tail can be reused with the same prescribed cost. On $\{V\le\ell\}$, each jump has size at most $\ell$. Before a crossing all distances from the relevant end are below $s$, and the only possible overshoot is at most $\ell$. The end piece has diameter at most $2s+\ell\le3s$. Overlap would force total diameter at most $6s<u$, and the middle on the event in question has diameter at least $u-6s=4A\ell$. Its weight is at least $e^{-1}$. Since $\Pi'(1)\le\Pi\{\Delta\ge s\}$, integration gives the factor $2e\delta 8^r\le1/2$ for both exponents. In particular one may take $2(16A)^r$ as the moment constant. Finiteness of moments is only required walk by walk and follows from finiteness and absorption.

## The order restriction used by the recursion

**Lines 289–315 and 323–352.** The reflection argument concerns the unflagged order. Stationarity permits shifting finite approximants of an invariant reflection-odd function onto nonnegative indices. Positivity then makes the function vanish. In the rank comparison, strict lower sets are nested even with ties, so a witness and a reflected witness for the same rational threshold cannot coexist. At a flagged origin, bracketed indices with witnesses at bounded index distance lie strictly above the origin far to the right and below it far to the left. The discarded frequencies decrease to zero by conditional monotone convergence. The bracketed class has positive conditional frequency almost surely on a flag.

For killed occupation, conditional on the scale, the root state and root emission, the two weights in line 340 act separately on the two arms. No conditioning on the total lifetime occurs in this positivity argument. The extra selection involving the lifetime only restricts flagging. On each eligible scale there are fewer than $2n$ intervals of length above $K/n$. Trimming and discarding therefore cost at most $2\delta T+2nT/b$. A half-open interval of length $K/n$ contains at most one grid point. Under a unit shift the root weight loses at most $2K/n$ in integrated absolute difference at each scale. Summing up to $T/(2\delta^2)$ and dividing by $Z$ gives the claimed vanishing error. The qualitative result suffices for the contraction, independently of the finite-rate appendix.

## Time scales and the interval estimate

**Lines 356–390.** The base inequality and pointwise domination follow from the partition and child estimates. Scaling the masses leaves the jump law from each state unchanged and scales all three integrated quantities $D,R_g,\mathbb E R_P(Ug)^p$ by the same factor. The subsequent change of clock preserves starts and conductances and gives $\sum_i m_i^{\rm new}=D+1$ and $a^{\rm new}\le1$. Consequently $\Lambda(1)\le2$ although the total mass of paths can be arbitrarily large.

For large jumps, the diagonal is counted once because the lifetime bands are disjoint. For each pair, restrict the second jump to the next $2K$ time units before dropping the lifetime event. The expected sum of its possible contributions given the marked first jump is at most $2h^{1-p}K^{1/p}$, by the new activity bound. For a fixed first jump the dyadic sum over $K<w(g_e)/h^p$ is at most $C_ph^{-p}w(g_e)^{1/p}$. Hölder gives the claimed power $R_g^{1/q}D^{1/p}$. This argument does not assume a Markov future under lifetime conditioning.

**Lines 394–423.** The weighting by $\exp(-W/(\beta K))$ uses the transform with source $k$. Conditional on a path, an eligible interval avoids all new cuts with probability at least $e^{-1}$. The conditional right side in line 412 bounds each candidate, so taking the supremum is legitimate without requiring all candidates to survive simultaneously. Under the tilted measure, starts of pieces at $i$ have total mass $m'_ik'_i+m'_il_i$, where the second term follows by occupation of the tilted walk. Every piece from such a start has rates $q'$ and killing $k'+l$ by memorylessness. This proves the identity of measures counting pieces, which is sufficient for the maximal inequality. The conditional kernel for two jump costs is exactly $\exp(-|W_s-W_t|/(\alpha K))$, including diagonal pairs.

**Lines 423–435.** A useful explicit convention is $\tau_0=0$, $\tau_i=T\wedge\inf\{t:W_t\ge i\alpha K\}$ for $i\ge1$, and $D_i=(\tau_i,\tau_{i+1}]$. These are stopping intervals for the original walk. The continuous cumulative clock may have flat portions, which preserve the bound $\exp(-(|i-j|-1)_+)$ on the pair kernel. The sum of that kernel over index differences is finite. Under the original rates, the compensated count $M=N-B$ is square integrable, and its quadratic variation is the sum of the squares of the jump costs. Applying the stopped isometry to each interval and summing yields

$$
\mathbb E\sum_i(M_{\tau_{i+1}}-M_{\tau_i})^2
  =\mathbb E\sum_i([M]_{\tau_{i+1}}-[M]_{\tau_i})
  =\mathbb E\sum_e w_A(g_e^K)^2,
$$

where the last sum is over jumps on the path. The identity follows first for bounded times, then by the exponential tails. Randomly many intervals cause no difficulty since they eventually have zero length and the terms in the expectations are nonnegative. This step takes place after dropping the exponential weight on the squared martingale increments. No optional-sampling assertion under the tilted law is needed.

**Lines 437–453.** Since $w_A(g_e^K)=w_A(g_e)\mathbf 1_{\{w(g_e)\le h^pK\}}$, the compensator increments are at most the corresponding $W$-increments. Thus their squared sum is at most $\min(W,\alpha K)W$. The surviving $1/K$ after using $\Lambda$ is essential. For $v>0$ the scales below $v/\beta$ cost $O(\alpha)$ by the exponential, the intermediate scales cost $O(\alpha\log(2\beta/\alpha))$, and those above $v/\alpha$ cost $O(\alpha)$ by geometric summation. The jump variance term summed over children costs at most $2h^pD$ before universal factors, by $\sum_A w_A^2\le w^2$ and $\sum_{K\ge w/h^p}K^{-1}\le2h^p/w$ for $w>0$. There is no factor depending on the number of children or on the range of lifetimes.

## Pinning and contraction

**Lines 457–480.** Integrating the two external arms against $e^{-T/K}$ supplies one $u$ at each marked endpoint. The segment between them evolves with an extra killing parameter $K^{-1}$ and terminal density $f_vu$, so the transformed conductances are $c_{ij}y_i^{K,v}y_j^{K,v}$. The scalar input cost applies to each deterministic test. Conditioning at a deterministic time $s$ on survival gives

$$
\sum_v y_i^{K,v}\le\mathbb E_i[T e^{-T/K}].
$$

Since $\sum_K(t/K)e^{-t/K}$ is uniformly bounded, the nonnegative diagonal sum $\sum_{K,v}K^{-2}y_i^{K,v}y_j^{K,v}$ is at most the product of two bounded sums. This handles all scales and all prefixes simultaneously.

**Lines 489–540.** The at most two partial bins each cost $b^{-1/q}$ in $L^p$ by bounding the selected child's $p$-th power by the sum over all children. The retained bins are consecutive, so the discarded jumps on their union are tested by a single level interval at each jump. For the nested intervals, prefix extension gives domination of the measures on every time set. Common quantile values ensure nesting. If the $(j+1)$-st interval is active then all preceding ones are active, by a condition determined by the path alone. The two endpoints of this interval are conditionally independent given the path because they are functions of separate uniforms. Flat portions of a cumulative mass function give no atoms to the inverse quantile law, as the underlying measure is absolutely continuous. The collapsed case contributes zero, including at the final level.

The prefix of length $m_{j+1}$ includes every sign tested in bin $j$. To apply the deterministic pinning estimate, sum its nonnegative upper bounds over *all* prefixes of that length after dropping the selection indicators. No independence of the maximizing branch from the path is needed. The price is $C_p\eta^{-2}R_g$ per bin in $p$-th moment. For either outer tail, keeping the normalization in line 515 gives the stronger bound $C_p b^{-(p-1)}(\eta\log(1/\eta)+h^p)^{1/2}$ in line 521. The weaker printed version also suffices.

**Lines 544–581.** Hölder over bins contributes $(\#B)^{p-1/2}$ to the $p$-th moment. Multiplication by $b^{-p/q}$ leaves $b^{1/2}(\#B/b)^{p-1/2}$, exactly the factor in lines 551–555 after Cauchy–Schwarz. Within a family a discarded jump is counted at most once, even for random selected bins. In the large-activity class the untruncated bound uses distinct children and the $p$-moment maximal estimate. In the second class each selected bin contributes at least $\zeta K/b$ to ordered occupation, since $T\ge K$, and $(\#B/b)^{2p-1}\le\#B/b$. The occupation functions sum over the whole bin and are deterministic. For the last two classes the window parameters satisfy $0<\alpha\le\beta\le2$ as soon as $b\ge1/\zeta$. The factor $b$ on the window bound cancels each $1/b$ outside the truncation error.

For clarity, combining the estimates by Minkowski gives the following single upper bound for the $L^p$ norm, uniformly over the data of line 487, up to $C_p$.

$$
\begin{aligned}
 b^{-1/q}
 &+(\nu+h^{-p}\nu^{1/q})^{1/p}
 + b^{1/p}(\eta\log(1/\eta)+h^p)^{1/(2p)}
 + b(\eta^{-2}\nu)^{1/p} \\
 &+\zeta^{1/q}
 +\left[\frac{\omega_b}{\zeta}
           \left(\frac1\zeta+bh^p\right)\right]^{1/(2p)}
 +\left[\zeta\log(2/\zeta^2)+bh^p\right]^{1/(2p)} .
\end{aligned}
$$

Here the sharper tail normalization just noted was used. Replacing $b^{1/p}$ by $b$ also works. One explicit choice is $h=\nu^{1/(2pq)}$ for $0<\nu<1$. Both $h^p$ and $h^{-p}\nu^{1/q}$ equal $\nu^{1/(2q)}$. First send $\nu$ to zero at fixed $b,\eta,\zeta$, then $\eta$ to zero, then $b$ to infinity at fixed $\zeta$, and finally $\zeta$ to zero. No choice of a small parameter depends on the state space, tree height, or child costs.

**Lines 583 and 184–200.** Once $b$ is fixed sufficiently large, the small-input conclusion with threshold $\nu_0$ holds uniformly for $D=1$. For $R_g>\nu_0$ the base estimate gives $1\le R_g/\nu_0$ as the needed upper bound. Rescaling the masses proves the estimate for arbitrary $D>0$, and the base estimate covers $D=0$. The parent cost dominates the pointwise seminorm power because $C\ge1$. The proof requires no homogeneity of the costs. For example, take

$$
\sigma=\min\{1/(2q),\log 2/(2p\log b)\}.
$$

Then $b^{p\sigma}/2\le1/\sqrt2$. Charging every nonroot node once gives

$$
K_p^p\le \frac{2^{p-1}(1+e)C}{1-b^{p\sigma}/2}
$$

as an available stability constant, independent of all block depths and times.

## Dependencies for the exponent conclusions

**Lines 591–628.** The selected continuation is even in the current array at fixed $m_i$. Its replacement exactly matches the full chosen bin test. At a deviation, the mass available after that transition is at most half the mass before it, including when the next vertex is a dummy. Thus the sum over deviations is bounded by a geometric series and only two partial bins need extra terms. The budget gives the stated Hölder estimate. For fixed $i$ and outcome, the height of the ancestor charged to each descendant $Q$ is forced to be $m_i d_Q$. For the smaller heights, summing restrictions gives at most $C_p(m_i^*)^{p\sigma}H(x_i)^p$. This verifies the absence of a depth factor.

**Lines 632–687.** The minimizing split is unique by strict convexity in the first summand. It is odd and continuous, and each component vanishes on zero input. The change of variable for the odd-label estimate supplies $K_p^{p\theta}$. The outcome-dependent variable change for martingale differences supplies $(m_i^*)^{p\sigma\theta}$ separately for each summand by nonnegativity. The lower branch estimate at height $d_P$ uses $B_d\ge d_P^\sigma R_P$ and $H\ge R_P$. Rounding the height costs at most $b^\sigma$, depending only on $p$.

**Lines 689–715.** The common $m_i$ are even under sign reversal of the whole current difference, which suffices for every projection. The factor from $m_i^{p\rho}$ is bounded by $(2b)^{p\rho}\le(2b)^{p-1}$ after using $p-p\rho r=r$. In the budget removal, any overshoot on $V\le\alpha t$ is at most $\alpha t$, so a later displacement of at least $t/2$ is needed. Conditional on the crossing, retention is even in each later difference. Integrating gives $2^{-r}\mathbb E(M^*)^r$ on the left. Choosing $c_p$ with $C_pc_p^p<2^{-p-1}$ absorbs the last term uniformly in $1<r\le p$. Sampling independent conditional copies of the original differences and projecting the terminal sum onto finite filtrations justify the final approximation. The constants stay uniform in the number of blocks and in the interpolation parameters.

**Lines 719–727.** The growth formula gives the asserted critical exponent and the two choices of attainment. In the open case the sets $\{n:w(n)\le j\}$ are finite. The minimal $b$-power with $d_j^{\Delta_j}\ge j$ has $d_j^{\Delta_j}\le b^\sigma j$. At $r=p$ the finite head can be replaced by $H$ and the tail Markov constants tend to one. In the comparable-growth variant on line 727, “all sufficiently large” can explicitly include the following condition if the same example is meant to satisfy the all-$n$ upper bound with a constant depending only on $p$. Choose $N_0\ge2$ from which the logarithmic quotient is nonincreasing. Start the sequence so late that $N_0^{\Delta_j}\le2$ and $0<\Delta_j\le\sigma(\theta_0-\theta)$ for all retained $j$. This handles $n<N_0$ by $w(n)\ge1$. For later $n$ the printed comparison applies directly. This is feasible because $\Delta_j\to0$.

The recursive proof and the linear reciprocal-gap bound do not need the externally cited sharp monotonicity of Markov constants. For the mere inclusion of smaller Markov exponents in line 719 there is a direct check. At threshold $t>0$, reject all moves whose label distance exceeds $t$ by making them holds. The resulting chain is stationary reversible. Coupling up to the first rejection, using a union bound and then the $p$-moment estimate on the modified chain, yields

$$
\mathbb P(d_n>t)\le n\,\mathbb P(d_1>t)+nM_p^p t^{-p}\mathbb E[d_1^p\mathbf1_{\{d_1\le t\}}],
$$

where $d_i$ is the original displacement at time $i$. Integrating for $1\le s<p$ gives $M_s^s\le1+sM_p^p/(p-s)$, sufficient for the exponent set. The sharp extension assertion in Section 8 uses the stronger cited monotonicity result and is separate from this check.

### Scope of the open Markov endpoint remark

**Lines 729–740.** The argument proves the statement about which endpoints are attained. There is a possible ambiguity if “without retaining its Markov constant assertion” is intended to keep the slow quantitative bound at $r=p$ as well. The unrestricted choices of $D_j$ in the remark need not keep that bound. For instance, for $w(n)=1+\log n$ one can choose each $D_j$ so large that $D_j^{1/u_j-1/p}>j\,w(D_j)$. Independent signs times the basis vectors of that block then violate the desired upper bound at $n=D_j$. This only concerns that stronger reading of the remark.

The stronger conclusion is available with a controlled choice. Take $u_j\uparrow p$, $u_j\ge(1+p)/2$, with $\delta_j=1/u_j-1/p>0$ so small that $n^{\delta_j}\le2$ whenever $w(n)\le j$. Set $n_j=\lceil j^{1/(3\delta_j)}\rceil$ and $D_j=n_j^3$. Then $n_j^{\delta_j}\ge j^{1/3}$ excludes Markov type $p$, while $D_j^{\delta_j}\le 8j$. In fact

$$
\mathfrak t_{p,n}(\ell_{u_j}^{D_j})\le C_p\min(n,D_j)^{\delta_j}.
$$

The dimension estimate follows by comparison with $\ell_p^{D_j}$. For the time estimate, use lines 735–740 at $s=u_j$, with uniform constants on the indicated range of $u_j$. For partial sums $S_i$ put $A=\max_i\|S_i\|_{L^p}$ and $B=(\sum_i\|d_i\|_{L^p}^{u_j})^{1/u_j}$. Taking expectations of the remainder estimate and summing up to the maximizing index gives $A^p\le C_p(A^{p-u_j}B^{u_j}+B^p)$, hence $A\lesssim_p B\le n^{\delta_j}(\sum_i\|d_i\|_{L^p}^p)^{1/p}$ up to the same constant. The $p$-sum keeps the supremum of the block constants, so $\mathfrak t_{p,n}(Z)\lesssim_p w(n)$. The original summand supplies any prescribed lower growth.

## Suggested edits in priority order

1. In sharp.tex lines 40–45, consider displaying the joint-homogeneity identity with four copies and the final remainder bound. This makes the independent averaging proof directly checkable.
2. At lines 258–264, display the suffix reversal identity above. It isolates the only denominator at a cut state and handles zero killing transparently.
3. At lines 423–435, define the stopped times with an explicit cap at death. At line 489 give an example of $h(\nu)$. At line 727 add the finite-initial-range condition above if both rate bounds are desired in the same example.

These edits clarify the proofs and quantifiers. I found no need to change the recursion, the contraction factor, the positivity argument used in it, or the claimed order in sharp.tex.
