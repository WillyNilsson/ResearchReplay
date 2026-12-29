# AI review · the critical exponents and the dual assertions

I checked `separation.tex` (973 lines, SHA-256 `92b774e6644823a0f6e5f4354aaa6e0cf4479ddd481d593a4f4e24c928e97954`) and, separately, `sharp.tex` (54 lines, SHA-256 `90eb7d8d0cc5ad48e46af7f850e4369a9154c6c13e21c97a2c2e3f2ddab685c2`). Line numbers below are for the former unless stated otherwise.

## Verdict

I found no counterexample or fatal gap in Theorems 1 and 2, the growth estimate in lines 676–715, or the dual and extension bounds. The linear-order strengthening in `sharp.tex` also works. In particular, its independent averaging argument controls the polarization defect for arbitrary centered vector-valued variables. It does not need type two as a hypothesis. I recommend using that strengthening.

The most consequential ambiguity is in the open-Markov-endpoint remark, lines 730–740. The stated construction proves the endpoint pattern. Its unrestricted choices of dimensions and exponents can destroy the prescribed slow rates at the diagonal. I give both a counterexample to that reading and choices preserving the rates below. There are also minor scope issues around the abstract, subquadratic Markov convexity and the quantifiers in the extension statement. These can be addressed locally.

## 1. Independent check of the sharp constant-one estimate

All line numbers in this section refer to `sharp.tex`.

**Lines 3–19.** For the lower bound one may take $c=\log 2/\log(2K_2)$, since $\log(1+\epsilon)\ge\epsilon\log2$ on $[0,1]$. The common parameter $\theta=c\epsilon$ gives gap $\sigma c\epsilon$ by the block estimates. The constants are absolute since the construction is fixed at $p=2$. For the upper bound write $S=\|x\|^2+\|y\|^2$. The two-step moment from the four equiprobable signed choices is

$$
S/2+(\|x+y\|^2+\|x-y\|^2)/4.
$$

The Markov upper bound is $(1+\epsilon)^2 S$. The boundary approximation by a stationary reversible square walk is valid for fixed $x,y$. The two-step moment is bounded uniformly in the square size. Substitution of $x+y,x-y$ gives the claimed reverse inequality. If some choices coincide, interpret the four choices with multiplicity or retain the square model directly.

**Lines 21–32.** The reverse triangle inequality gives $|L(x,y)|\le\|x\|\|y\|$ by bounding each squared norm between $(\|x\|-\|y\|)^2$ and $(\|x\|+\|y\|)^2$. The two parallelogram estimates imply $|Q(x,y)|\le2\kappa(\|x\|^2+\|y\|^2)$. Expanding the terms gives exactly

$$
4\big(L(x,y+z)+L(x,y-z)-2L(x,y)\big)=Q(x+y,z)-Q(x-y,z).
$$

After interchanging $y,z$ and adding, oddness in the second variable cancels the middle terms. Symmetry of $L$ gives the identical defect estimate in its first variable. No homogeneity in one variable at a time has been assumed.

**Lines 34–38.** Put $N=4^j$. For independent copies $Y_i$ of the centered variable and an independent second list $Y'_i$, Jensen gives

$$
\mathbb E\left\|\sum_{i=1}^{N}Y_i\right\|^2
 \le \mathbb E\left\|\sum_{i=1}^{N}(Y_i-Y_i')\right\|^2.
$$

Each difference has second moment at most $4V$. The sum of any block of the differences is symmetric, and disjoint blocks are independent. If $A,B$ are such disjoint block sums, the norms of $A+B$ and $A-B$ have the same second moment, so the approximate parallelogram law costs a factor $1+\kappa$ per pairing round. There are $2j$ rounds. Division by $N^2$ gives $V_j=\mathbb E\|Y_j\|^2\le4((1+\kappa)^2/4)^j V$. This step works before any martingale type conclusion is known.

**Lines 40–50.** To check the delicate factor of two, let $Z_1,\ldots,Z_4$ be independent copies of $Y_j$, $W=\sum Z_i/4$, and $A_j=\|x_j\|^2$. Repeated use of the additive defect gives

$$
\left|\sum_i L(x_j,Z_i)-L(x_j,4W)\right|
 \le C\kappa(A_j+\textstyle\sum_i\|Z_i\|^2),
 \qquad
 |L(x_j,4W)-4L(x_j,W)|\le C\kappa(A_j+\|W\|^2).
$$

The partial sums have squared norms bounded by $4\sum_i\|Z_i\|^2$ and $\mathbb E\|W\|^2\le V_j$ by Jensen. Dividing by four in expectation compares $\mathbb E L(x_j,Y_j)$ with $\mathbb E L(x_j,Y_{j+1})$ at cost $C\kappa(A_j+V_j)$. Splitting $x_j=x_{j+1}+x_{j+1}$ now gives lines 42–43. In particular there is no use of an exact identity $L(x,4W)=4L(x,W)$.

After multiplication by $2^j$, the sums of errors have ratios $1/2$ and $(1+\kappa)^2/2$. The terminal term is bounded by

$$
2^j|\mathbb E L(x_j,Y_j)|
 \le 2\|x\|\sqrt V\,((1+\kappa)/2)^j.
$$

For instance, take $\kappa\le1/4$. This makes both series uniformly summable and the terminal term vanishing. Finally

$$
\|x+Y\|^2=\|x\|^2+\|Y\|^2+Q(x,Y)/2+2L(x,Y)
$$

gives the claimed centered two-step bound. On each atom of the first-step field the first difference is fixed and the second is centered. Approximation as in the main manuscript's line 715 handles general filtrations. A short displayed version of the two four-term inequalities above would make this unusually efficient argument easier to verify.

**Line 52.** Blocking gives $\mathfrak t_{2,mn}\le\mathfrak t_{2,m}\mathfrak t_{2,n}$ because each block sum has zero conditional mean at the preceding block boundary. Padding to powers of two gives the polynomial bound. The selected differences in a dyadic size group need not be predictably selected. If $\tau_k$ is the time of the $k$-th selection, then on $\{\tau_k=i\}$ the count of earlier selections is determined by $\mathcal F_{i-1}$, and the last membership test on $x_i$ is even. For any event in the preceding stopped field, its intersection with $\{\tau_{k-1}<i\}$ belongs to $\mathcal F_{i-1}$. Summing at the possible $i$ therefore gives conditional mean zero, including zero padding. The group has at most $\lceil 2^{(j+1)r}\rceil$ entries, each at most $2^{-j}$. Its $L^2$ norm is at most $C_r 2^{-j(1-r(1/2+\gamma))}$. The series converges for each strictly subcritical $r$. The budget removal and symmetrization checked below apply, giving $1/p_{\rm m}\le1/2+\gamma$. For larger $\epsilon$, the trivial gap bound $1/2$ suffices. Exclude the zero space before taking $\log_2\mathfrak t_{2,2}$, or state that it has gap zero. The same harmless convention applies to line 761 of the main file.

The original weaker proof at lines 745–762 is also sound. In its notation one has $D(2t)\le2D(t)+2\kappa(\|f+tg\|^2+t^2\|g\|^2)\le2D(t)+6\kappa S$, and iteration from a dyadic $t\asymp\sqrt\kappa$ gives the indicated square-root bound.

## 2. Tree structure and the variable-length martingale estimate

**Lines 79–94, 103–129, 192–199.** At every hierarchy height the supports partition the coordinates. Each smaller subtree has a unique ancestor at any available larger hierarchy height. A branch visits exactly one child per bin. The normalization changes by $b^{-1/q}$ and Hölder cancels the factor $b^{1/q}$ in the sum, proving the partition inequality. A coordinate contributes once per height with size $L^{p(\sigma-1/q)}$, summable since $\sigma<1/q$. The cost absorption needs $b^{p\sigma}<2$, which is compatible with this strict bound and $\sigma>0$. Along the independent-sign martingale branch, the signed sum before normalization is the height, giving exactly $d^{1/p}$ in the root seminorm. The sign cube with fixed time followed by dimension tending to infinity excludes every larger Markov exponent. Disjoint coordinate signs do the same for martingale type. The embeddings actually used are linear isometries.

**Lines 131–143.** For lag $k$, conditioning at departure and arrival gives the covariance $-\langle b,P^{k-1}b\rangle$ up to the harmless order of the complex inner product. The alternating polynomial at a negative spectral value $-u$, $0\le u\le1$, has consecutive pairs $u^{2a}((n-2a-1)-(n-2a-2)u)\ge0$, and any final unpaired term is nonnegative. Contractivity of the odd projection uses symmetry of the input measure. Interpolation uses the same measure $n\pi_iP_{ij}$ at both endpoints. Thus the scalar constant is exactly one.

**Lines 591–614.** It is essential that the joint conditional law of $(x_i,m_i)$ be invariant under $(x_i,m_i)\mapsto(-x_i,m_i)$. The manuscript states this stronger condition and respects it. Neither independence of $m_i$ from the current difference nor predictability is required. For $L\ge m_i$, both powers of $b$, the subtrees of height $L/m_i$ are exactly the relevant descendants. A chosen successor depends on even masses, with a fixed tie-breaking rule including the zero-mass final successors. Conditional on the past, the replacement changes sign under simultaneous sign reversal of the current array at fixed $m_i$. For $L<m_i$ it is just restriction, also odd. These are martingale differences in the original filtration. No enlarged field revealing a possibly asymmetric choice has been used.

**Lines 616–628.** The normalized full-bin test of the replacement on the chosen extension is $\ell^{-1/q}\ell\ell^{-1/p} z_Q=z_Q$. On any other test its absolute contribution before the outer bin normalization is at most $H(y|_Q)=|z_Q|\le R_Q(x_i)$. Write $M(Q)$ for the descendant mass including $Q$. At a deviation from the preferred successor the actual successor $Q'$ satisfies $2M(Q')\le M(Q)-R_Q(x_i)^p$. Between deviations descendant mass never increases. Thus the $a$-th deviation costs at most $2^{-(a-1)/p}U_{i,P}$ in the unscaled child norm. The at most two partial bins add at most $2U_{i,P}$ to this sum, even if a partial bin also deviates. This proof includes a one-bin partition and the dummy successors. The comparison is pathwise for every test of $P$, so different partitions for different $i$ pose no problem.

Hölder uses the sum of $1/m_i$ only over nonzero inputs, and the coordinate martingale type estimate applies to the single sequence of replacement arrays for each fixed $P$. For clarity, after that estimate the bookkeeping for one fixed $i$ and outcome is

$$
\sum_{P:\,L\ge m_i} L^{p\sigma} U_{i,P}^p
 =m_i^{p\sigma}\sum_{Q:\,d_Q\le d/m_i} d_Q^{p\sigma}R_Q(x_i)^p
 \quad(m_i\le d).
$$

When $m_i>d$ the left side is zero. At the remaining heights, one sums $L^{p\sigma}H(x_i)^p$ over powers of $b$ below $m_i$ and at most $d$. This yields the truncated factor $(m_i^*)^{p\sigma}$. The constant depends only on the fixed choices made for $p$. There is no logarithmic loss.

**Lines 632–672.** Strict convexity of the first summand in the split, coercivity and finite dimension give a unique continuous odd minimizer for each positive scale. The quotient and the integral define norms by the quotient construction and Minkowski. The lower bound $2^{1-p}\min(1,a d_P^{p\sigma})R_P(x)^p$ holds inside the infimum for every hierarchy subtree, since $H\ge R_P$ and $B_d\ge d_P^\sigma R_P$. The normalization integral is correct. The odd-label split at $aK_p^p$ and the difference split at $a(m_i^*)^{p\sigma}$ lead to the two stated powers by changing variables after taking the estimates. The split parts vanish on a zero difference, so they still respect the pathwise budget. Tonelli and a separate substitution for each input and outcome are valid. The endpoint $\theta=1$ is treated separately. The case $r=p$ in the later open-endpoint construction never requires a block with $\theta_j=0$.

## 3. Growth for every claimed exponent, including both endpoints

**Lines 676–687.** The formula is asserted for $1<r\le p$ and nonempty sums of blocks, exactly the range needed. In a block with positive growth exponent use a subtree of height at least $\min(n,d_j)/b$. The branch ratio is bounded below by $c_p d_P^{\sigma\theta_j-\rho}$, since each input norm is uniformly bounded. For zero or negative exponents take a one-step example padded by zeros. The loss from the height rounding is at most $b^\sigma$, uniformly in $r$. No extrapolation of this formula to $r>p$ is needed. The isometric $\ell_p$ in the infinite examples already excludes those exponents.

**Lines 689–705.** The choice of $u_i$ gives $0<u_i\le1$, $\sum u_i\le1$ and $1/u_i\le m_i\le b/u_i$. With $a_j=\sigma\theta_j$,

$$
\min(m_i,d_j)^{a_j}
 \le m_i^\rho\big(2b\min(n,d_j)\big)^{(a_j-\rho)_+}.
$$

This handles both sides of the critical value $a_j=\rho$. A simultaneous flip of the whole difference leaves every $m_i$ unchanged and negates every projected difference. This gives the required joint symmetry in each block, even if the projected difference alone does not determine $m_i$. The sum of the block estimates is an exact $p$-power sum. For nonzero inputs, $m_i\le2b\|x_i\|^{-r}$, and $p-p\rho r=r$. Since $p\rho\le p-1$, these constants are uniform in $r$. Inputs equal to zero contribute nothing.

**Lines 707–715.** At the first crossing of $t$, on $V\le\alpha t$ the norm is at most $(1+\alpha)t$. To cross $2t$ later requires a subsequent displacement greater than $(1-\alpha)t$. Conditional on the crossing atom, the future sequence stopped before exceeding its fresh budget has symmetric conditional laws. The inclusion of its next term depends only on the past and its current norm. Future terms after the first rejection are zero. Applying the normalized budget estimate, padding to length $n$, then applying Doob and Markov gives the displayed probability inequality. Integrating gives

$$
(2^{-r}-C_p(\alpha G_r(n))^p)\,\mathbb E(M^*)^r
 \le \alpha^{-r}\mathbb E V^r .
$$

The choice $\alpha=c_p/G_r(n)$ works uniformly because $2^{-r}\ge 2^{-p}$. This yields the correct strong estimate without a loss at $r=p$.

The auxiliary copy sampled at step $i$ depends on the original preceding atom and fresh independent randomness. Earlier samples reveal no further information about the original $x_i$ conditional on the original past. Thus the difference of the two samples is conditionally symmetric in the enlarged filtration. Given the entire original path each auxiliary sample has mean zero, which is exactly the Jensen direction required on the output. The input factor is at most two. For general filtrations, if $s_i$ approximates the original partial sum $S_i$ and $\mathcal G_i\subseteq\mathcal F_i$ is generated by the approximants up to time $i$, then

$$
\|\mathbb E[S_n\mid\mathcal G_i]-S_i\|_{L^r}
 \le 2\|s_i-S_i\|_{L^r}.
$$

This follows by the tower property and conditional contractivity. The initial conditional expectation is zero. Coordinate truncations are contractive. These arguments justify the full quantifiers in the definition of martingale type.

**Lines 719–727.** The threshold $r_0$ lies strictly between 1 and $p$ since $\sigma<1/q$. A common $\theta$ gives exact martingale type at the corresponding threshold. In the varying case the obstruction at $r$ has size at least $j$ at $d_j$, and the exponents in the growth formula are only larger at any $s>r$ up to $p$. For $s<r$, all sufficiently late blocks contribute 1 and the finite initial contribution is bounded. The finite threshold sets $\{n:w(n)\le j\}$ allow the positive $\Delta_j$ to be chosen successively decreasing to zero. Rounding up gives $d_j^{\Delta_j}\le b^\sigma j$. The bound by $C_p w(n)$ holds for every $n$. At $r=p$ the tails have Markov constants tending to one and replacing the finite head by the coordinate norms does give equivalent norms. This is an infimum statement. It does not say the infimum is attained.

For the comparable-growth variant in line 727, suppose the quotient $\log w(n)/\log n$ is nonincreasing from $N\ge2$ onward. Choose the first retained $j$ so large that all $d_j\ge N$, $0<\Delta_j\le\sigma(\theta_0-\theta)$ and $N^{\Delta_j}\le2$. This last harmless condition spells out why the original all-$n$ upper bound survives arbitrary early values of $w$. For $n\ge N$ the upper comparison is immediate from the two monotonicities. For $d_j\le n<bd_j$, the lower comparison follows from $w(n)\le b^{\Delta_j}w(d_j)$. Flat intervals of the quotient do not cause any difficulty.

## 4. Scope of the endpoint statements and a repair for the rates

**Lines 23, 43–48 and 51.** The proof gives the prescribed upper bound $M_p\le1+\epsilon$. I would say “with Markov type constant at most $1+\epsilon$ for arbitrarily small $\epsilon>0$” in the abstract. If exact prescription is intended, it too is possible. Choose $m$ so large that $M_p(\ell_1^m)>1+\epsilon$ by the cube test. The function $u\mapsto M_p(\ell_u^m)$ on $[1,p]$ is continuous by comparison of norms with distortion at most $m^{|1/u-1/v|}$, and equals 1 at $u=p$. Adjoin one suitably chosen finite-dimensional block by an $\ell_p$ sum to obtain equality without changing the critical indices. No such refinement is needed for Theorem 1.

**Lines 64 and 729–740.** The proposed summand $Z$ works for the endpoint pattern. The chance of a collision in the coordinate-flip test is at most $n_j(n_j-1)/(2D_j)=o(1)$. For a fixed $1<s<p$, the expansion in line 740 is uniform for $u\in[s,p]$. For small $y$, first expand $H(z)=\|z\|_u^u$ with error $C_{p,s}\|y\|_u^u$, then expand $H^{p/u}$. The second remainder is bounded by $C_{p,s}\|z\|_u^{p-2}\|y\|_u^2$, and both remainders are absorbed by the mixed term in line 738. For large $y$ use the triangle inequality and the derivative bound $p\|z\|_u^{p-1}$. Summing is legitimate first for finite support and then by density. Each tail has martingale type $s$, and any finite head has it as well. A finite direct sum preserves this property by equivalence of its outer norms.

**Qualification needed if line 730 is meant to preserve the rate in Theorem 2.** The choices as written do not by themselves imply that preservation. For instance, take $w(n)=\log(n+2)$, $1/u_j=1/p+1/j$ for large $j$, $n_j=2^{j^2}$ and $D_j=n_j^3$. All the stated conditions hold. Independent signs on $n_j$ distinct coordinates give $\mathfrak t_{p,n_j}(Z)\ge2^j$, far larger than $w(n_j)$. A minimal clarification would be “This remark concerns endpoint attainment only.” There is also a way to retain the rates, as follows.

For $(p+1)/2\le u<p$, $a=1/u-1/p$, the finite block satisfies

$$
\mathfrak t_{p,n}(\ell_u^D)\le C_p\min(n,D)^a .
$$

For the dimension bound compare with $\ell_p^D$. For the length bound use the very same remainder estimate as in this remark with $s=u$, whose constant is uniform since $u\ge(p+1)/2$. For martingale sums $S_i$ put $A=\mathbb E\|S_n\|_u^p$, $B=\sum_i\mathbb E\|x_i\|_u^p$. Taking expectations eliminates the linear term. By Hölder and $\mathbb E\|S_{i-1}\|_u^p\le A$,

$$
A\le C_p\left(A^{1-u/p}n^{1-u/p}B^{u/p}+B\right).
$$

Absorption yields $A\le C'_p n^{p/u-1}B$. The outer $\ell_p$ sum preserves the supremum of the block constants at exponent $p$. Choose $a_j=1/u_j-1/p\downarrow0$ so that $u_j\ge(p+1)/2$ and $n^{a_j}\le2$ when $w(n)\le j$. Let $n_j$ be the least integer with $n_j^{a_j}\ge j^{1/3}$, and set $D_j=n_j^3$. Then $D_j^{a_j}\le C_p j$, hence $\mathfrak t_{p,n}(Z)\le C_p w(n)$ for all $n$. The Markov obstruction still diverges. The other summand preserves any desired lower comparison. For $r<p$, one can take every $u_j\ge\max(r,(p+1)/2)$ so that $Z$ has martingale type $r$ directly. These choices remove the ambiguity if the stronger version is wanted.

## 5. Duality, extension and the range of exponents

**Lines 766–785.** The product bound is in the indicated direction from $M$ to $Y^*$. The choice $r=\alpha q\le p$ gives exactly the power $M_p(M)^\alpha$ after taking the $q$-th root. The symbol $r$ has different roles in Sections 7 and 8. Using a different letter for $\alpha q$ would help readers. For $r<1$ subadditivity along a chain suffices since $M_p(M)\ge1$ for nontrivial spaces. At $r=p$ no monotonicity result is needed. The fixed-time same-constant version of monotonicity at $1\le r<p$ is the correct one.

**Lines 789–803.** The auxiliary integer box lift preserves detailed balance. The interior event is independent of the original path and has probability tending to one for any fixed length. Self-loops have zero label. The transfer from a fixed-time bound to killed walks retains the constant. In the leaf argument a leaf has outgoing rate 1 and killing rate $w$, so the initial factor is $m_i k_i w/(w+1)$, the interior path has exactly the original jump-and-death law, and the final probability is $w/(w+1)$. The two orientations of each new edge give exactly the coefficient 2 in the cost. The factors on the left tend to one. No limit of a signed integrand is being taken.

**Lines 805–815.** Conditional on a marked jump $i\to j$, the conditional means at the original start and end are $V_i$ and $V_j$. Reversal also gives

$$
\mathbb E\langle b_{X_0}-b_{X_{T-}},f(X_{T-})-f(X_0)\rangle
 =2\sum_i m_i k_i\langle b_i,V_i-f_i\rangle.
$$

The dual of the weighted finite $\ell_p(Y)$ product gives the stated $q$-sum. On the antisymmetric edge part one can take opposite near-norming vectors in each pair of orientations, so there is no factor-of-two loss and no need for attainment by functionals on the unit ball of $Y$.

For generator $t(P-I)$ and killing 1 the terminal matrix is

$$
G_{1+t}=(I+t(I-P))^{-1}
 =\frac1{1+t}\sum_{k\ge0}\left(\frac t{1+t}\right)^kP^k.
$$

The zero-time diagonal disappears in the energy on the right, leaving precisely $B_{1+t}$ from Mendel–Naor §7. The coefficient on the edge term is $t$. The deviation term has coefficient 2, which can be reduced to the required 1. This proves at least the quoted linear inequality for all reversible matrices. The source's linear definition literally says “symmetric stochastic matrix.” The present upper bound covers all reversible matrices and the lower-bound cube is symmetric. Thus that textual restriction in the source does not affect either claim.

For a short self-contained passage to the metric version, write $a(k)=\mathbb E d(f(Z_0),f(Z_k))^s$ and $A_h=h^{-1}\sum_{j=1}^h a(j)$. For $0\le k\le h$, triangle and stationarity through time $j$ give $a(k)\le2^{s-1}(a(j)+a(|j-k|))$, whence $a(k)\le3\cdot2^{s-1}A_h$ by averaging. Splitting longer paths into lengths at most $h$ gives $a(k)\le C_s\lceil k/h\rceil^s A_h$. For the geometric time $G$ of mean $h$, the moments of $\lceil G/h\rceil$ are uniformly bounded in $h\ge1$. Hence $\mathbb E a(G)\le C_s A_h$. Use $t=h$ in the resolvent and take the auxiliary values $V$ themselves. This proves metric Markov cotype in the desired normalization and also applies to the symmetric cube in the lower-bound direction.

**Lines 819–827.** The endpoint estimate at exponent $r$ concerns distances in a metric space. Uniformization averages the usual fixed-time estimates over an independent number of ticks after positive killing is imposed. If some killing rates vanish, use the same positive perturbation and Fatou on lists as in line 173. Dummy values away from $A$ disappear from the original endpoint energy. The convex hull of finitely many vectors is compact even in an infinite-dimensional dual. For fixed graph and positive weights, the chance of dying before jumping tends to one at each point of $A$. Compactness gives a simultaneous extension for those weights, and approximation permits zero weights. The image of the family of extensions under the distance-power map is compact, and its upper closure is convex by taking convex combinations of values and using convexity of the powers. Thus nonnegative separating coefficients suffice. Directed weights count each unordered pair twice on both sides. For arbitrary data, one fixed data point bounds each unknown in a weak-star compact translated ball. All pair constraints are closed, and each finite list of constraints can include the fixed data point. This proves the claimed finite intersection property. Empty or constant data extend constantly.

**Lines 769, 774 and 831.** The constructed $X$ is reflexive as a countable $\ell_p$ sum of finite-dimensional spaces. The standard renorming equivalences give precisely the conjugate critical index $r/(r-1)$. The decreasing conjugacy bijection takes a supremum to an infimum and preserves endpoint attainment. The usual martingale cotype range starts at 2. If one allows moments below 2 the scalar independent-sign test already excludes them. For the last sentence of the corollary, a less ambiguous formulation is “For $p=2$, as the examples vary, $e_1(X,X^*)$ can be arbitrarily close to one.” The proof estimates this direction of extension only. It gives no claim about $e_1(X^*,X)$, or loss tending to one on a single fixed example.

**Qualification concerning Markov convexity, lines 769 and 831.** Mendel–Naor define Markov convexity for all positive exponents, but their definition of power-type convex renormability starts at 2. Their Theorem 1.3 suffices in the latter range. For a completely explicit exclusion of every $0<s<2$, the following scalar test avoids any question about the scope of the theorem.

Take $N=2^m$. At steps $1,\ldots,N$ move on a line by the sum of $m$ independent signs, one at each scale $k=0,\ldots,m-1$. A scale-$k$ sign is renewed independently at the beginning of each aligned block of $2^k$ steps and kept until that block ends. Include the clock, active signs and position in the Markov state. Make the displayed position zero before the walk and constant after it, using a deterministic time coordinate if a homogeneous chain indexed by all integers is desired. The step-energy sum is at most $Nm^{s/2}$ by the second moment. At a time $t$ in the last half of a scale-$k$ block, the sign for this block was generated strictly after $t-2^k$. When compared with a conditionally independent continuation from $t-2^k$, this sign enters the position difference with coefficient at least $2^{k-1}$. Conditional on all other signs, at least one of its two values yields absolute difference at least that coefficient. This happens for at least $N/2$ times per scale. The Markov convexity sum, after division by $2^{ks}$ on each scale, is at least $c_s mN$, contradicting a uniform estimate for $s<2$. Every nonzero normed space contains a line. Alternatively one may specify explicitly that the infimum in the corollary is taken over exponents at least 2.

**Lines 833–839.** Choosing unit vectors and norming functionals blockwise gives contractive retractions onto the indicated linear copies of $\ell_p$ and $\ell_q$. For the cube in the latter, each $k\le t$ has cost at most $2^s t^{s/q}$. The mean absolute discrepancy in a uniform coordinate is at most $m^{-1/q}(\mathbb E\|x-y\|_q^s)^{1/s}$ by Hölder. The same estimate at the flipped point follows by the measure-preserving map $(\varepsilon,i)\mapsto(\varepsilon^{(i)},i)$. With $m=t^2$ the edge term is therefore at least $t(2-o(1))^s$. This contradicts the upper bound for every $1\le s<q$, including $s=1$.

**Lines 841–851.** The scalar Mazur map is $\beta$-Hölder with constant $2^{1-\beta}$, so the vector estimate uses exactly $\beta q=p$. On the separated set, $d^{\beta-\alpha}\le\delta^{\beta-\alpha}$ has the stated direction. A uniform extension factor gives the uniform error by the net property. Averaging over signs preserves the error because the original Mazur map is equivariant. Flipping coordinate $i$ at the flat vector gives the indicated factor $2^{\alpha-1}$, and $1/q-\alpha/p<0$. Choosing the mesh before the dimension proves the contradiction. At $p=2$ the asserted failure range is empty.

A further independent check of line 831 is available by finite martingale duality. If $C_{r',n}(X^*)$ denotes the least constant for the reverse moment inequality at the conjugate exponent, then

$$
\tfrac12\mathfrak t_{r,n}(X)\le C_{r',n}(X^*)\le 2\mathfrak t_{r,n}(X).
$$

In a finite filtration test an adapted dual difference sequence $d_i^*$ against adapted $u_i\in X$ with combined $\ell_r(L^r)$ norm one. The latter can approximate the dual norm arbitrarily well atom by atom. Center each $u_i$ by its preceding conditional mean, losing at most a factor two. Cross terms vanish, so the sum of pairings equals the pairing of the two sums. This gives the upper bound. In the other direction, test the terminal sum of $X$-valued differences against a terminal $X^*$-valued function of $L^{r'}$ norm one. Pair each input with the corresponding difference of its conditional expectations. Their sum has norm at most two, and cotype bounds their combined $\ell_{r'}(L^{r'})$ norm. Finite approximation suffices as before. Thus even the finite growth and missing-endpoint rates transfer to martingale cotype. The standard renorming equivalences are still useful for the Markov convexity conclusion.

## 6. Check of dependencies in the Markov-type proof

I also traced the proof of the Markov estimate used by Section 7 back to its scalar input. I found no circular appeal to a martingale bound for the new block norms.

* **Lines 147–179 and 204–220.** Splitting a holding time at the marked integration time gives two holding-time variables with Jacobian one. Reversal of the incoming factors leaves the mass $m_i$ and the two independent arms. The product of masses and rates is invariant under the stated time change, so Poisson uniformization gives the killed estimate with no loss. The converse uses the geometric tail at the mean, at least $e^{-1}$, exactly once. Conjugation by the positive solution of the transformed finite system gives the claimed list density. Components with zero terminal weight can be discarded. If all path mass vanishes all bounds there are trivial.
* **Lines 234–281.** The crossing measure has potential at most one by the occupation comparison applied after the stopping time and the self-adjointness of the Green operator. Extra killing therefore costs at most $\delta$ in the conditional success probability. In the two-cut argument the terminal suffix from state $i$ indeed has total probability $\mu_i/(m_i\lambda_i)$, with the one denominator at the shared state also correct if the two cuts coincide. Each eligible list has a unique decomposition, so the tilt on its middle introduces no multiplicity. The quadratic identity in lines 268–272 has both orientations in the last sum and the factor one half only on the Dirichlet term. The condition $V\le\ell$ bounds every jump and leaves a middle diameter at least $u-6s=u/4$. Integration gives the stated absorption even at $2p$.
* **Lines 289–351.** Approximate invariant events by shifted cylinders in the unflagged order. Reflection positivity then kills the reversal-odd invariant part. The rational rank-split events and their reflections are disjoint by nesting of strict lower sets. At a flagged origin, bracketed sites with bounded-distance witnesses eventually lie strictly on the appropriate side, and conditional monotone convergence controls the omitted frequencies. A uniform random root in a finite flag window costs at most one boundary term on tests in $[0,1]$. In the killed-walk argument the root weight factors between the arms before conditioning on either length. Conditioning on the full lifetime here would be invalid, and line 344 correctly avoids it. For each fixed path the interval choices and scale retention are independent of the root location. Translating that location only incurs the stated interval-boundary loss. The dyadic normalization is uniform even for very short or long lifetimes.
* **Lines 356–390.** Scaling the path measure avoids any homogeneity assumption on the child costs. The new clock has total expected lifetime $D+1$. For a marked earlier large jump, the bound for a later one is $2h^{1-p}K^{1/p}$ in the next $2K$ time units. Summing over the dyadic range $K<w(g_e)/h^p$ costs $C_ph^{-p}w(g_e)^{1/p}$, as required. The use of the future jump law comes after dropping the lifetime restriction.
* **Lines 394–453.** The exponential weighting and independent Poisson cuts give a killed walk for the expected sum over pieces, including their correct total starting masses. The interval supremum is bounded conditionally before averaging cuts, since each candidate interval has the same lower bound on survival. One may discard the exponential weight on the nonnegative squared martingale errors before taking expectations, and keep it for the compensators. This is the correct order. The stopped-interval isometry then uses only the original walk and its continuous compensator. The dyadic sum of the compensator bound is $O(\alpha\log(2\beta/\alpha))$ after splitting at $W/\beta,W/\alpha$. The diagonal jump sum is bounded by the geometric series starting at $w/h^p$. No conditioning on the lifetime is used in the isometry.
* **Lines 457–480 and 493–540.** The two exterior arms give the two factors $f_v u$ in the segment integral. Summing $y_i^{K,v}/K$ first in $v$, then in $K$, is uniformly bounded because $\sum_K(t/K)e^{-t/K}$ is bounded. Products of these nonnegative sums control exactly the terms with the same scale and prefix. The maximizing branch is selected before the two independent quantile variables. For a fixed noncollapsed level, its two endpoints are functions of separate uniforms and of the path, even though those uniforms are shared across levels. The prefix through the end of the bin specifies the whole scalar test. The potential dependence of this prefix on the path is harmless after enlargement to all prefixes at that fixed length. All the remaining intervals are ordered separately on each side.
* **Lines 544–583.** In the set bound the net power of $b$ is $b^{-(p-1)}$, as obtained by Hölder at $2p$ and then Cauchy–Schwarz. The large-activity class permits replacing the actual tests by their untruncated versions since the intervals in each family are disjoint. The remaining two classes have exactly the pathwise total and interval bounds required in the window estimate. The order of limits first removes the heavy jumps at fixed $b,\zeta,\eta$, then the tails at fixed $b,\zeta$, then uses $\omega_b\to0$, and finally sends $\zeta$ to zero. This supplies a uniform fixed $b$ and positive threshold, as needed for the contraction.
* **Lines 854–952.** The appendix gives an independent route to the order bound. The adjacent-block telescoping errors sum because $\sum_m m\epsilon\le1$. For the posterior comparison, the smaller centered window lies in $[0,7m]$ and the larger one contains $[-7m,7m]$. Translation incurs $O(\sqrt{m\epsilon})$ after the square-root inequality, still summable. The two opposite nonexceptional rank tests cannot coexist since the lower sets of two labels are nested even with ties. Replacing the larger-field posterior by the actual flag only after multiplication by a larger-field measurable coefficient is legitimate. The last Jensen estimate implies $\rho^3\lesssim1/h$, including the case $\rho\lesssim h^{-1/2}$. The main theorem does not require the numerical rate.

## 7. Source checks and limits of this review

* Lines 38–40, 101 and 789 agree with Naor, *An introduction to the Ribe program*, arXiv:1205.5993v1, Question 4, and OpenAI, *Nontrivial Markov Type Forces Superreflexivity*, Theorem 1.1 and Lemma 2.3. The latter lemma covers the more general setting of marked edges.
* Lines 38 and 841 agree with Naor–Peres–Schramm–Sheffield, arXiv:math/0410422v1, Theorem 2.3 and §3, including the threshold $p/q$ in the range $p\le2\le q$. Their Theorem 4.2 records the uniform smoothness to martingale type implication. The actual threshold obstruction here is proved directly. Lines 318 and 956, 969 are consistent with the results of Angel–Balka–Peres and Pemantle–Peres in the supplied texts.
* Lines 719 and 785 use exactly Li, Hexagon 2612.05145v1, Corollary 2. Its proof by removing large transitions and restoring their mass on the diagonal gives the same fixed-time constant, which matters in Section 8. Lines 779 and 960 match the attribution and qualifications in Li, Hexagon 2612.04589v2, §1.1. I checked Ma's statements through that source, as the manuscript itself does.
* Lines 766, 815 and 839 agree with Mendel–Naor, arXiv:1301.3963v2, Definition 1.2, equation (2), and §7, equations (127), (129) and Lemma 7.1. Lines 769 and 831 agree in the natural Banach convexity range with Mendel–Naor, arXiv:0803.1697v2, Definition 1.2, Theorems 1.3 and 2.4, and the duality statement in §7. The subquadratic qualification and a separate proof appear above.
* This was a mathematical reading of the supplied sources and manuscript. I did not directly inspect the full original works of Pisier, Ball, Ohta–Pichot, Ma, or the OpenAI paper on metric Markov cotype of $\ell_1$. The manuscript proves the constant-one rigidity, the extension estimate and the relevant obstruction independently. The statement about $\ell_1$ in line 777 supplies context only. I made no priority determination and performed no formal verification.
