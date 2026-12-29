# AI review · order, reversibility and the exponent gap

I checked all 973 lines of *Different critical exponents for Markov type and martingale type*, SHA-256 92b774e6644823a0f6e5f4354aaa6e0cf4479ddd481d593a4f4e24c928e97954, with particular attention to lines 284–352, 482–583 and 854–952. Line numbers below refer to that source. I used the accompanying macros and public literature. I did not consult other manuscript versions or referee notes.

## Judgment

**I find the proof of the strict gap convincing.** My principal attempts to break it were to use a directed component hidden by time reversal, to bias the law by selecting a scale from the lifetime, and to exploit dependence of the chosen branch on the whole trajectory. Each is addressed by a distinct step in the paper. The appendix supplies an independent quantitative proof of the order bound. I found no fatal mathematical error in either proof or in the passage to the recursive estimate. This is a mathematical review, without formal verification.

One peripheral ambiguity deserves attention. Lines 729–740 prove the endpoint assertions of the optional open-Markov-endpoint remark. They do not by themselves guarantee the slow rate at the common missing endpoint. I give a choice preserving the rate below. This has no bearing on the stated theorems at lines 42–62.

## 1. Why the order argument works

**Lines 288–297.** A stationary mixture of an increasing and a decreasing order would defeat an argument based just on reversal symmetry. For example, take a fair sign $D$, order by $x_i=Di$, and flag all sites when $D=1$, none otherwise. This example has a stationary joint law, a reflection-invariant marginal order and flag density $1/2$. The test $F=\operatorname{sgn}(x_1-x_0)$ has $\mathbb E[F(F\circ R)]=-1$. This is a useful illustration to insert before the lemma.

The proof correctly uses positivity on **unflagged** comparisons. If $A$ is invariant modulo null sets, so is $RA$ because reflection conjugates a shift to its inverse. Any cylinder approximant to $f=1_A-1_{RA}$ can be shifted to nonnegative indices at unchanged distance from $f$. Reflection acts isometrically on the marginal $L^2$, so positivity passes to the limit and forces $f=0$. There is no implicit ergodicity assumption.

**Lines 299–307.** For witnesses $i,l$ of the two opposed events, $i\preceq l$ gives inclusion of strict lower sets. Comparing the backward windows then costs at most $2|i-l|/n$, contradicting the strict gap about $c$. In the opposite case the forward windows give the contradiction. Equivalence classes of tied entries do not affect inclusion.

For clarity I would spell out the two limiting frequencies in line 307. Let $B$ denote being below every flag and $H$ being bracketed, both restricted to configurations with a flag. Let $\mathcal I$ be the invariant field of the joint process. On the event $F_0=1$ the forward and backward rank limits are respectively

$$
\mathbb E[1_{B_0}\mid\mathcal I],\qquad
  \mathbb E[1_{B_0}+1_{H_0}\mid\mathcal I].
$$

Indeed, bracketed sites with witnesses within distance $L$ have a known strict comparison to zero outside $[-L,L]$. The two-sided frequencies of the remaining bracketed sites decrease to zero by the pointwise ergodic theorem and monotone convergence. The difference dominates $a=\mathbb E[F_0\mid\mathcal I]$, and $\mathbb P(F_0=1,a=0)=\mathbb E[1_{\{a=0\}}a]=0$. This proves the claimed rational separation even on a mixture of components with arbitrarily small positive flag frequencies.

**Lines 310–318.** Rooting uniformly in the observation window is independent of the labels. Holding the marked configuration fixed and moving the origin one place gives two boundary terms, hence at most $1/n$ error for tests in $[0,1]$. The unflagged order still has its original stationary law. Conditioning on the state and the *single shared emission at zero* gives two independent, identically distributed outward halves, so the positivity expression is a mean square. This also handles periodic or reducible chains. The total-preorder axioms, admissibility of flagged pairs, reflection invariance and each fixed positivity test pass to a subsequential limit of the finite-alphabet comparison process. No compactness of the real labels is required. The symmetric-increment remark is valid for strict increase even with atoms and infinite moments.

## 2. Ordered occupation and the change of law

**Lines 147–155 and 333–344.** Splitting a holding time into the portions on either side of the root gives the product of the two exponential holding factors with unit Jacobian. Detailed balance transports the incoming transition rates to the outgoing orientation and the original starting kill factor to the other terminal kill. This gives mass $m_i$ times two independent killed paths started at $i$. For fixed $K,i$, weighting by $u(s/K)u((T-s)/K)$ therefore replaces each arm law by the same law weighted by $u(T_{\rm arm}/K)$. Conditioning also on the root emission preserves independence. Mixtures over $K,i$ retain reflection positivity. The qualification $T/2<K\le T/\delta$ is used **only to assign flags**. Applying it to the unflagged sample would couple the arms, a real problem that the present proof avoids. I recommend emphasizing that distinction at line 346.

For a fixed path, the supported scales have $T/4\le K\le T/(2\delta^2)$. The qualifying scales are at least $c\log(2/\delta)$ in number. Their root weights are one throughout the central interval of length $(1-2\delta)T$. Thus the normalization has both bounds asserted at line 342. A grid point almost surely misses all jump times and lifetime endpoints by absolute continuity of the root position, so reversing a càdlàg convention on the incoming arm makes no difference.

**Lines 346–351.** More than $K/n$ in length disqualifies fewer than $2n$ disjoint intervals, each charged at most $T/b$. Trimming the rest costs at most $2\delta T$. Half-open intervals of length at most $K/n$ contain at most one grid point. A qualifying scale contributes at least $(A-(2n/b+2\delta)T)_+$ to the integral for a flag at zero. The normalization just computed gives line 348 with an absolute constant.

Here is an explicit check of approximate stationarity. For fixed path and $K$, let $d_K(s)=u(s/K)u((T-s)/K)$, extended by zero to the line. The expected test on the shifted sequence at $s$ equals the expected original test at $s+K/n$ wherever both samples have weight. This equality uses the same absolute intervals and independent emissions on the common grid. The discrepancy is at most

$$
\frac1Z\mathbb E\sum_{K\le T/(2\delta^2)}
       \|d_K(\cdot-K/n)-d_K\|_1
 \le \frac1Z\mathbb E\sum_{K\le T/(2\delta^2)}\frac{2K}{n}
 \lesssim \frac{1}{n\delta^2}.
$$

It holds for the **joint** process, including the path-dependent flags. No number of states, mixing time, total mass of initial paths or number of jumps appears. Taking rational candidate intervals and an arbitrarily accurate selection, or the first near-maximizer with tolerance proportional to $T$, justifies passage to the supremum. Reindexing the functions handles decreasing order.

## 3. Independent check of the finite appendix

**Lines 864–882.** Translation by $k$ sites costs at most $|k|\epsilon$ for any comparison-and-flag test in $[0,1]$. Writing $A=A_0(m), B=A_1(m), C=A_0(2m)$, monotonicity gives $C\ge(A+B)/2$. The identity

$$
(A-B)^2=2A^2+2B^2-4((A+B)/2)^2
$$

and $C^2-((A+B)/2)^2\le2(C-(A+B)/2)$ give exactly the coefficients 4 and 8 in lines 879–880. The dyadic sum of the translation errors is bounded by $2^h\epsilon$. For $16m$ the telescoping uses four end scales, still an absolute bound. The reflected block $S$ is a one-site displacement of the block starting at $-7m$.

**Lines 884–899.** If $i\in J$ is flagged, then $j\in L$ with $F_j=1$ or $B_j(3m)=0$ is strictly below $i$. These cases are disjoint by the self-witness. Witnesses in the $3m$-neighborhood of $R$ have index at least $3m>i$. Witnesses in the $m$-neighborhood of $L\cup S$ have index at most $2m-1<i$, and $i$ lies within $16m$ of all these sites. Those strict endpoint inequalities validate both bounds including ties and $m=1$.

**Lines 903–918.** The fields used for $i\in J$ sit between the centered radii $m$ and $16m$ in the claimed order. For nested posteriors $P,Q$, the concavity deficit $\sqrt P-\mathbb E(\sqrt Q\mid{\rm small})$ is nonnegative, so discarding its multiplier $\sqrt P\le1$ gives the upper estimate. The pattern-law argument controls each translated affinity by $2\sqrt{2|i|\epsilon}$ using the $\ell_1$ changes of the two arrays. This is independent of pattern count and radius. The dyadic sum of $\sqrt{m\epsilon}$ is bounded. This proves the posterior estimate even for adaptive flags.

**Lines 920–950.** The test is a deterministic function of the positive comparisons once the law is fixed. Its reflection evaluates the *same function* on reflected comparisons. It need not be a conditional probability for a reversed flag process. A clarifying sentence to this effect at line 925 would prevent a mistaken symmetry objection. For the lower bound $1_{\{a\in I_i\}}$ is measurable in the smaller field, so conditional Jensen for the concave cap has the required direction. The estimate $f^2/\max(f,\rho)\ge f-\rho/4$ follows by maximizing $f-f^2/\rho$ on $[0,\rho]$.

For the upper bound a nonexceptional witness gives $r_i<a<s_i$, and a reflected nonexceptional witness gives the opposite strict rank inequalities on the very same exterior blocks. Nested strict lower sets exclude this simultaneously. The exceptional indicator uses only $[-7m,7m]$, so replacing the larger posterior $q_i$ by $F_i$ in expectation is legitimate. Doing so with $p_i$ directly would be invalid. The squared difference of square roots at lines 909–918 is what pays for the difference. On an exceptional flagged site $w_i\le4V_m$ and $f\le U_m+4V_m$, which makes the averaged charge quadratic in the summable errors.

Summation gives an integrated product at most $C/\rho$. Positivity for the centered test and Jensen give a lower bound $h(3\rho/8-C/\sqrt h)_+^2$. Either $\rho\lesssim h^{-1/2}$ already or $\rho^3\lesssim1/h$. The substitutions at lines 950–952 work since $n\delta^2\asymp b^{1/4}$ in the occupation argument. The claimed two logarithmic rates follow.

## 4. How the order bound reaches the recursion

**Lines 131–182 and 204–220.** The lag covariance of an odd scalar label at lag $k\ge1$ is $-\langle b,P^{k-1}b\rangle$. Pairing successive terms of the polynomial yields nonnegativity on the entire spectrum, including negative eigenvalues. The odd-part projection is contractive because the edge measure is symmetric. Interpolating on the *full* input space after this projection is justified. Time change to rate-one killing preserves jump-list probabilities, conductances and starting masses. The reverse transfer via the geometric tail uses stationarity, without any monotonicity of the displacement moments. In the general weighted change of law, $c'_{ij}=c_{ij}z_{ij}v_iv_j$, and the starting and terminal factors telescope correctly. If every retained component vanishes the weighted integral is simply zero.

**Lines 224–281.** The crossing law satisfies $Gh\le1$ by self-adjointness and the occupation inequality. The extra-killing argument spends at most $\delta$ survival loss conditionally from each state. For the two cuts, reversal of a stopped prefix from its endpoint contributes precisely $\mu_i/(m_i\lambda_i)$ for the corresponding suffix, since the exit denominators shift by one state. This includes coinciding cut positions and states with zero original killing. Under the middle-list tilt, $x e^{-x}\le1-e^{-x}$ bounds its input by $\ell^p\Pi'(1)$. On the small-jump event each cut-end piece has diameter at most $3s$, and the successful middle must have diameter at least $u-6s=4A\ell$. The rescaled coefficient $2e\delta 8^r$ is at most $1/2$ at both required moments. None of these estimates assumes that the cost is homogeneous.

**Lines 356–453.** After changing the clock, $M=D+1\le2$ and the total activity rate is at most one. For a marked earlier large jump, the bound for all subsequent large jumps is $2h^{1-p}K^{1/p}$ after dropping the lifetime restriction. Its dyadic sum over $K<w(g_e)/h^p$ is $O_p(h^{-p}w(g_e)^{1/p})$. Thus the heavy-jump estimate is uniform. An explicit admissible choice in line 489 is $h=\nu^{(p-1)/(2p^2)}$ for small positive $\nu$.

The window estimate first changes the law by the exponential of *total* activity. Counting pieces under that new law gives initial masses $m'_i(k'_i+l_i)$, exactly the masses required to apply the maximal estimate. Conditional Poisson survival converts the sum of squares into an exponentially damped pair sum. Returning to the original law before using the compensator is essential and is done at line 425. Stopping increments have orthogonal martingale parts. Dropping the exponential only for that variance term leaves the correct compensator factor $\min(W,\alpha K)W e^{-W/(\beta K)}$. The two dyadic sums cost $O(\alpha\log(2\beta/\alpha)W)$ and $O(h^p w)$ respectively. There is no factor counting children.

**Lines 455–535.** The exterior-arm integration in the pinning bound weighs each end of the segment by $f_v(i)\mathbb E_i e^{-T/K}$. Its conductances are $c_{ij}y_i^{K,v}y_j^{K,v}$. The product of the two nonnegative marginal sums bounds the common $(K,v)$ diagonal with its $K^{-2}$ factor. Each marginal is bounded by the dyadic sum of $(T/K)e^{-T/K}$ averaged under the corresponding arm law.

The maximizing prefix itself may depend on all jumps. The prefix functions at fixed depth are deterministic, their sum is at most one, and their selected measures decrease by inclusion. Using common left and right quantiles across bins gives nesting. When active, the two endpoints at a single depth are independent conditional on the path because the activity threshold and signs have already been fixed. Plateaux of the cumulative occupation have zero probability under a continuously sampled level. To bound the selected central interval one drops the selection indicator and sums nonnegative integrals over **all** possible prefixes of length $m_{j+1}$. Each such prefix already fixes the last sign of the preceding bin. The collapsing rule contributes zero to that central test. This is the reason no conditional Markov property for a path-chosen prefix is needed.

**Lines 535–583.** The occupation estimate is applied to the deterministic state functions $a_j^{\rm bin}=\sum_{|v|=m_j}a_{A_{j,v}}$. Applying it only to the selected child instead would leave path dependence in the functions. The two interval families separately have the required order, so the supremum also bounds the extra quantile randomness. Each middle-class bin contributes at least $\zeta K/b$ since $K\le T$. This yields exactly $\int(\#B/b)\,d\Lambda\le\omega_b M/\zeta$. The factors of $b$ in line 555 follow from $b^{1-p}(\#B)^{p-1/2}=\sqrt b\,(\#B/b)^{p-1/2}$. The large-class switch back to untruncated labels charges every heavy jump at most once in each family, by disjointness. The other classes use window estimates with fixed ratios $1$ and $1/\zeta^2$.

At line 581, for fixed $b,\zeta$, the iterated upper limit of the $L^p$ norm as $\nu\downarrow0$ and then $\eta\downarrow0$ is at most

$$
C_p\left(b^{-1/q}+\zeta^{1/q}
     +(\omega_b/\zeta^2)^{1/(2p)}
     +(\zeta\log(2/\zeta^2))^{1/(2p)}\right).
$$

It follows from the displayed class estimates by Minkowski and uses $\Lambda(1)\le2$. Taking $b\to\infty$ before $\zeta\downarrow0$ proves the uniform small-input assertion. This permits $D=1$ normalization by a change of masses, then the split at $\nu_0$ in line 583. Every child has a unique parent, hence the factor $b^{p\sigma}/2<1$ in lines 192–199 is sufficient. The resulting Markov estimate and branch martingale at lines 111–129 already give a strict gap independently of the precise endpoint arguments.

## 5. Remaining assertions and one optional repair

**Lines 591–715.** At any departure from the heaviest successor the remaining descendant mass falls by a factor at least two. Along one branch the sum of the $p$-th roots of the pre-departure masses is bounded by the stated geometric sum even when departures occur far apart. The selected full-bin test of the replacement equals $z_Q$ by $1/p+1/q=1$. The even tie rule preserves oddness. For each outcome and each $m_i$, a descendant $Q$ can be charged only by the ancestor of height $m_i d_Q$. The quotient splits are unique and odd, so both the fixed and random changes of the interpolation variable are legitimate. The pathwise budget is compatible with projection to any block. The post-crossing retention test is even in the current difference and hence preserves conditional symmetry. Auxiliary conditional copies and finite-filtration projection give the stated generality. I find both bounds in line 684 valid.

**Lines 719–727 and 745–762.** The diagonal choice for $w$ works because each sublevel set is finite. For prescribed comparable growth, the monotone logarithmic quotient gives the required lower bound at the neighboring power of $b$. In the constant-one restriction the two-step average is $\frac12(\|x\|^2+\|y\|^2)+\frac14(\|x+y\|^2+\|x-y\|^2)$. The stated dyadic iteration and stopped grouping yield the claimed exponent. A minor convention at line 761 is to set aside $X=\{0\}$ before taking the logarithm of $\mathfrak t_{2,2}$.

**Lines 729–740.** If the intended statement concerns only which endpoints occur, the proof is sufficient. For precision, say explicitly that the assertion there concerns endpoint attainment alone. If the intention is also to retain the slow bound in Theorem 2 when $r=p$, the choice in line 735 needs tuning. For arbitrary choices, the block martingale on $n_j$ distinct coordinates already gives ratio $n_j^{1/u_j-1/p}$, which can outstrip $w(n_j)$.

Here is a short way to preserve the stronger claim. Choose $u_j\in[(1+p)/2,p)$ increasing to $p$ with $\delta_j=1/u_j-1/p>0$ so small that $n^{\delta_j}\le2$ when $w(n)\le j$. Take the least integer $n_j$ with $n_j^{3\delta_j}\ge j$, and $D_j=n_j^3$. Then $n_j^{\delta_j}\ge j^{1/3}$ still excludes Markov type $p$, while $D_j^{\delta_j}\le 2^{3\delta_j}j$. Uniformly over these $u$,

$$
\mathfrak t_{p,n}(\ell_u^D)\lesssim_p
     \min(n,D)^{1/u-1/p}.
$$

The dimension estimate is comparison with $\ell_p^D$. For the length estimate use lines 735–740 with $s=u$, whose scalar remainder constants are uniform on this compact range. Write $A=\|\sum_i d_i\|_{L^p(\ell_u)}$ and $b_i=\|d_i\|_{L^p(\ell_u)}$. Summing the remainder inequality, using the zero conditional means, Hölder and the partial sum bound by $A$, gives

$$
A^p\lesssim_p A^{p-u}\sum_i b_i^u+\sum_i b_i^p.
$$

Thus $A\lesssim_p(\sum_i b_i^u)^{1/u}$, which gives the length estimate. Summing over blocks in $\ell_p$ preserves the uniform bound $C_p w(n)$, and a lower bound from the original summand survives unchanged. This optional addition resolves either reading.

**Lines 766–852.** The box construction is reversible under the product law, including rejected proposals. The leaf trick contributes exactly the factor $(w/(w+1))^2$. The directional marked-jump identity and reversal give the coefficient two for the endpoint energy. With time parameter $1+t$, the resolvent and edge coefficient agree with Mendel–Naor §7. Positive edge weights, convex separation and weak-star compactness suffice for extension. The projected cube cotype obstruction uses the average coordinate error $O((t/m)^{1/q})$, and the last exponent $1/q-\alpha/p$ in the sign-averaged Mazur-map obstruction is negative precisely for $\alpha>p-1$. I found no conflict among these consequences.

## 6. Literature check through 29 December 2026

I found **no existing proof of equality of these two supremal exponents, no prior example separating them, and no theorem contradicting the example** in the sources checked. The search cannot establish priority. I searched public titles and abstracts through arXiv, DataCite, Hexagon, CertXiv, Crossref, zbMATH and MathOverflow. Search families included “Markov type” paired with “martingale type”, “Banach”, “superreflexivity”, “smoothness”, “power type” and “metric”, the dual terms “linear Markov cotype” and “martingale cotype”, and combinations of “increasing subsequence” with “reversible”, “Markov chain” and “random walk”. OpenAlex returned HTTP 429, some broad DataCite requests timed out despite a retry, and some zbMATH entries lacked readable titles. Title and abstract searches can miss a theorem buried in a paper on another subject.

- [Naor, Question 4 and §6](https://arxiv.org/abs/1205.5993) asks the qualitative question and separately discusses the problem of recognizing power-type smoothness metrically. [OpenAI, Theorem 1.1 and Lemma 2.3](https://doi.org/10.83295/8u3k-23gp), checked against the supplied text, establishes the nontriviality criterion and the marked-edge transfer. Its conclusion does not identify the two exponents. [NPSS, Theorem 2.3 and §3](https://arxiv.org/abs/math/0410422) gives the forward power implication and the appropriate Hölder threshold. These support lines 38–40, 789 and 841.
- [Mendel–Naor, Theorem 1.3 and §7](https://arxiv.org/abs/0803.1697) characterizes power convexity via Markov convexity and raises the corresponding smoothness question. Their [spectral calculus paper, Definition 1.2 and §7](https://arxiv.org/abs/1301.3963v2) gives the cotype definitions and implication used here. Markov convexity and linear Markov cotype are distinct tests. No converse theorem identifying their exponents emerged. [Ding–Lee–Peres, Theorems 1.7 and 1.11](https://arxiv.org/abs/1208.6088) concerns threshold embeddings, with an additional hypothesis for the Hilbert-space equivalence.
- [Li, Corollary 2](https://hexagonmath.org/pdf/2612.05145) proves same-constant monotonicity in the fixed-time formulation used in lines 719 and 785. [Li, §1.1](https://hexagonmath.org/pdf/2612.04589) explicitly reports [Ma's quadratic estimate](https://doi.org/10.5281/zenodo.24750963). I checked that attribution in Li and verified the DOI metadata. I did not examine Ma's full proof independently. The manuscript appropriately gives its own argument for the conjugate exponents.
- [Wenzel, Theorem 1 and §5](https://arxiv.org/abs/math/0202073) provides context for submultiplicativity and growth of martingale type constants at line 761. [Talagrand's influence inequality revisited](https://arxiv.org/abs/2010.11583) discusses Rademacher versus martingale type. The [tree decoupling preprint by Z. He](https://doi.org/10.5281/zenodo.24871229) concerns dyadic versus general tangent sums. None of these comparisons supplies the reversible-walk estimate at issue.
- For lines 310–318, [Houdré–Litherland](https://arxiv.org/abs/1110.4570) and [Houdré–Kidonakis](https://arxiv.org/abs/2610.12950) study weakly increasing subsequences of Markovian words on finite alphabets. [Frölich–Starr](https://arxiv.org/abs/1901.08410) treats concentration of a uniform permutation's LIS and Lipschitz observables of a Markov path as separate examples. [Angel–Balka–Peres, Theorem 1](https://arxiv.org/abs/1407.2860) assumes finite positive variance and bounds even weak subsequences. [Pemantle–Peres, Theorems 2.1 and 6.1](https://arxiv.org/abs/1602.02207) supplies the heavy-tail comparisons described in line 318. These cover different regimes from the uniform strict bound here. An optional sentence distinguishing the Markovian-word literature would help readers find this related work.

The main recommendation is to retain both order proofs and explicitly identify the two uses of the unflagged marginal at lines 344–346 and 925–941. The common concern that the flags themselves should be reflection invariant is unwarranted.
