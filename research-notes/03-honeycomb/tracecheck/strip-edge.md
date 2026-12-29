# Hyper-Airy edge and the open-strip normalization

This uses the positive-root construction and the estimates in ../deformation/angular.md, including the explicit phase equations, counting-function identity and uniqueness proof. Only the case $\sigma=0$ of that note is needed. The $5/48$ power below is for the **square** of the open-strip normalization of sa10.

Write $\lambda=\pi/8,\ C=\cos\lambda,\ c=\cos(3\lambda),\ s=4/3,\ \nu=2s,\ \eta=\sqrt2-1$. Take $a_i=\cos(2x_i),\ |x_i|\le\lambda/2$ real, $X=(x_i)_{i\le n}$ and write $p(X)$ for $p_n(a_1,\ldots,a_n)$ of sa10. Define $V(a)=\cos(s\arccos a)$, $W=\sum_i V(a_i)/V(C)$, comparable to $n$, and $\tau=s^{-1}\log W$. The normalization factors are exactly those of ../deformation/open.md:

$$
b(x)=\frac{(\cos(2x)+1/\sqrt2)\tan(\nu x/2)}{\sin x},\quad
 b(0)=\tfrac43(1+1/\sqrt2),
$$


$$
D_b(t)=\frac{b(2\lambda t)}{3\cos(2\lambda t)}
       \exp\left[2\int_0^\infty g(u) j_0(u)\cosh(ut)\,\frac{du}u\right],
\quad
 {\cal D}(X)=\prod_i D_b(x_i/\lambda)\prod_{i<j}
    \frac{b(x_i+x_j)^2 b(x_i-x_j)^2}{4},
$$

with $g(u)=\sinh u/\cosh(3u/2)$,
$j_0(u)=\sinh(2u)/\sinh(4u)-\sinh(u/2)/\sinh(2u)$.
The claim, uniform over the indicated lists, is

$$
\boxed{
 p(X)^2/{\cal D}(X)=C_{\rm st} W^{5/48}(1+O(n^{-\delta})),\qquad
 m(X)\sim L W^{3/4},\quad
 L=\frac{2\eta\sqrt\pi}{\Gamma(1/4)}(2/\sqrt3)^{3/4},
 }                                                            \tag{1}
$$

where $C_{\rm st},\delta>0$. In particular the asymptotic constant $L$ of angular.md is explicit, and the same holds for the bridge mass through that note. The method is to identify the universal edge function there, obtain its first correction by steepest descent, and use that term in the insertion formula for $p$.

## 1. A real-rooted approximation

Consider

$$
{\cal P}(t)=\sqrt\pi\sum_{k\ge0}\frac{t^k}{k!\Gamma(1/2-k/4)} .
$$

This is entire of order at most $4/3$, by the reflection formula and Stirling. We prove that all zeros are positive. Take $N$ large, $M=3N+1$, and

$$
P_N(t)=\sum_{k=0}^{4N+1}{4N+1\choose k}
                      \prod_{j=0}^{N-1}\left(1-\frac{k}{4j+2}\right)t^k .
$$

This is the unique polynomial of degree at most $4N+1$ with constant one, divisible by $(1+t)^M$, and missing all powers $4j+2$. Indeed the deletion multipliers are first-order operators $1-t\partial_t/(4j+2)$ applied to $(1+t)^{4N+1}$. The $M$ conditions at $-1$ on the $M$ free coefficients have the Vandermonde determinant on the allowed nonzero exponents, times signs.

We use a two-sided variant of the phase proof in ../deformation/zero.md. For trial positive roots $b_j$ let $x_j^*=1/b_j$, $P(t)=(1+t)^M\prod_j(1-t x_j^*)$. On ordered logarithms $\ell_j=\log x_j^*$ impose

$$
\sum_j e^{\ell_j}\le M,\qquad \sum_j e^{-\ell_j}\le M .
$$

This is a nonempty compact convex domain. For $t>0$ put

$$
\phi(t)=M\arctan t-\sum_j\arctan(t x_j^*),\qquad
 \alpha(t)=\arcsin\!\big[P(-t)/(2|P(it)|)\big].
$$

The phase increases strictly from zero to $(N+1/2)\pi$: use
$x/(1+x^2t^2)\le(x+x^{-1}t^2)/(1+t^2)^2$,
with equality only for $x=1$. For $0<t\le1$, the absolute ratio before division by two is bounded by
$\exp(-Mt+\sum x_j^*t)\le1$, using $(1-t)/\sqrt{1+t^2}\le e^{-t}$ and $(1+v)/\sqrt{1+v^2}\le e^v$. For $t\ge1$ use the reciprocal trial roots and $1/t$. At $t=b_j$ in the former range, retaining the exact value of this factor gives

$$
0\le \alpha(b_j)\le\arcsin(1/(e\sqrt2))<7\pi/80 .
$$


Take $b_j$ increasing ($\ell_j$ decreasing) and send them to the uniquely defined roots

$$
\phi(\widetilde b_j)=(j-1/2)\pi-(-1)^{j-1}\alpha(b_j).
$$

Project the new vector $\widetilde\ell_j=-\log\widetilde b_j$ in Euclidean norm onto the two sum constraints. This preserves order, by permutation symmetry and the strict order of the new vector. By Brouwer there is a fixed point. At it, the projection equations give

$$
\widetilde\ell_j-\ell_j=\gamma e^{\ell_j}-\beta e^{-\ell_j}
$$

with nonnegative multipliers supported on the two active constraints respectively (ordinary convex projection, with strict feasibility at the origin). In particular all $\ell_j$ are distinct.

If both multipliers are zero, $P(t)+P(-t)-P(it)-P(-it)$ vanishes at every $b_j$. As this polynomial is $t^2$ times a polynomial of degree at most $N-1$ in $t^4$, it vanishes identically; hence $P=P_N$. We rule out nonzero multipliers.

When $\gamma\ge\beta$ and $\gamma>0$, take $r_j=x_j^*$. Otherwise take $r_j=b_j$, assuming $\beta>0$ is larger. Then $\sum r_j=M$, $\sum r_j^{-1}\le M$, and at all $r_j\ge1$ we have $\widetilde r_j\ge r_j$ in the corresponding choice of orientation. For all real $y$ put $t=e^{-y}$ and

$$
d(y)=\pi^{-1}\big[M\arctan t-\sum_j\arctan(r_jt)\big],\quad
 N_*(y)=\#\{j:\log r_j>y\},\quad e_*(y)=N_*(y)-d(y).
$$

Thus $d$ decreases strictly to zero, with $d=O(e^{-3y})$ at $+\infty$. In the first orientation the thresholds at $\log r_j\ge0$, indexed from the largest by $m=0,1,\ldots$, satisfy
$d\ge m+1/2-(-1)^m\alpha(b_j)/\pi$.
In the other orientation $d(y)=N+1/2-\phi(e^y)/\pi$, so the analogous lower thresholds are at least $m+5/6$. Therefore for $y\ge0$ the count is bounded above by the staircase increasing by one at $m+h_0$ for even $m$ and at $m+1/2$ for odd $m$, in variable $d$, where $h_0=33/80$.

On the other hand

$$
s\int_{\mathbb R}e^{sy}e_*(y)\,dy=M.                      \tag{2}
$$

Indeed $e_*'=-\mu_*-K*\mu_*+M K$ for $\mu_*=\sum\delta_{\log r_j}$, $K(y)=1/(2\pi\cosh y)$. Continue the Fourier identity to $\xi=is$ as in zero.md, using $\widehat K(is)=-1$; the pole at $i$ is removable for the full expression. The Fourier convention in this note is $\widehat f(\xi)=\int e^{-i\xi y}f(y)\,dy$.

The part of the left side in (2) with $y<0$ is at most $N$. On $0\le y\le Y$ it is at most a constant depending on fixed $Y$ by the staircase upper bound. On $y>Y$, for large absolute $Y$, it is nonpositive. We give details of the weight check needed for the latter assertion. In the increasing variable $d$ the weight is $W_*(d)=\pi t^{-s-1}/F(t)$, where

$$
F(t)=\pi\,\frac{dd}{dt}=\frac{t^2}{(1+t^2)^2}
 \left[M-\sum_j r_j^{-1}
        +\sum_j \frac{(r_j-r_j^{-1})(r_j^2-1)}{1+r_j^2 t^2}\right].
$$

This is a nonnegative mixture of $f=t^2/((1+t^2)^2(1+r^2t^2))$, $r\ge0$. With $a=t^2/(1+t^2),\ b=r^2t^2/(1+r^2t^2)$,

$$
(s+1+t f'/f)\frac{\int_0^t f}{tf}
   \ \ge\ \frac{13/3-4a-2b}{3(1-2b/5)}\ \ge\ 1+2/11
$$

for sufficiently small $t$, uniformly in $b$. For the first bound discard the first denominator ratio after scaling the integral to $u\in[0,1]$, then use Jensen under density $3u^2$ on $1/(1-b+bu^2)$. Both left factors are averaged with the same weights in the mixture, so Cauchy–Schwarz gives the bound for $F$. This is exactly that $W_*(d)d^{1+2/11}$ is nonincreasing.


Consequently the weighted integral over any initial interval $0<d<d_*\le d(Y)$ of the stated upper staircase minus $d$ is nonpositive. To recall the short estimate, write $r=2/11$ and divide by $W_*(h_0)h_0^{1+r}$ if $d_*\ge h_0$. The first unit contributes at most

$$
(h_0^{-r}-1)/r-1/(1-r)
$$

by bounding the positive part up to one and using the reversed weight bound on the negative part before $h_0$. If the interval ends before $h_0$ the sign is immediate. Later ordinary midpoint steps have nonpositive integral on every unit or initial part thereof by monotonicity of the weight. The extra steps contribute at most
$(1/2-h_0) 2^{-1-r}(1+1/r)$.
The sum is negative as in zero.md. This proves the claimed tail sign, contradicting (2) for large $N$.

Finally $P_N(t/(4N^{3/4}))\to {\cal P}(t)$ locally uniformly. Indeed the deletion factor is

$$
\frac{\Gamma(N+1/2-k/4)\Gamma(1/2)}
      {\Gamma(N+1/2)\Gamma(1/2-k/4)}.
$$

Use the ordinary gamma ratio limit at each fixed $k$; a uniform summable majorant follows because the first gamma ratio is $\le(C_1/N)^{k/4}$ throughout the range, by convexity of log gamma between $k=0$ and $4N+1$ and Stirling. The negative roots of the approximants escape to infinity. Thus Hurwitz proves that all zeros of ${\cal P}$ are positive.

## 2. Identification of the universal edge

Put

$$
A_*=4(2/\sqrt3)^{3/4},\qquad P_*(t)={\cal P}(A_* t),\qquad
 D_*=P_*'(0)=A_*\sqrt\pi/\Gamma(1/4).
$$

The following large-$z$ estimate uses $-\pi/2\le\arg z\le0,\ l=(z/4)^{4/3}$:

$$
{\cal P}(-z)=\sqrt{2/3}\,e^{-3l}
                    \big(1+\tfrac5{144}l^{-1}+O(|l|^{-2})\big).     \tag{3}
$$

Indeed the reciprocal gamma contour with the fourth-root substitution gives

$$
{\cal P}(-z)=\frac{4\sqrt\pi}{2\pi i}
        \int_{\arg t=-\pi/4}^{\arg t=\pi/4} t\,e^{t^4-zt}\,dt
$$

from infinity back to infinity. Here are details ensuring a uniform saddle estimate. Scale $t=|z/4|^{1/3}u$, put $\theta=(\arg z)/3$, and deform through $u_0=e^{i\theta}$. Use the outward ray of argument $-\pi/3$ from $u_0$ on the lower side. The real phase increment divided by $|l|$ at distance $v$ along this ray is

$$
6v^2\cos(2\theta-2\pi/3)+4v^3\cos(\theta-\pi)+v^4\cos(-4\pi/3)
        \le -3v^2-v^4/2 .
$$

On the upper side go vertically to $(1+i)\cos\theta$, then out on the diagonal ray. The vertical increment is
$v^2[v^2+4v\sin\theta-6\cos2\theta]\le-v^2$
as $v\le\cos\theta-\sin\theta$. Beyond that the real phase decreases strictly with quartic tails. On a small fixed disk use the steepest tangent through the saddle, joining the two straight segments on a small circle within their quadratic decay cones; the angle bounds above give a uniform decay there. With
$t=(z/4)^{1/3}(1+i v/\sqrt{12l})$
on this tangent, the exponent is
$-3l-v^2/2-4iv^3/(12^{3/2}\sqrt l)+v^4/(144l)$.
Expand with the linear prefactor $1+i v/\sqrt{12l}$ through the cubic power of $l^{-1/2}$. Odd terms integrate to zero, and the coefficient at $1/l$ is $3/144+12/144-120/1728=5/144$. The remainder is bounded after integration by $O(|l|^{-2})$, e.g. restricting the expansion to $|v|\le|l|^{1/20}$ and using Gaussian tails elsewhere. This proves (3). The contour inequalities persist in a slightly larger closed sector, so the estimate also applies after a fixed number of logarithmic derivatives of the remainder by Cauchy's estimate.


Write the positive zeros of $P_*$ as $e^{-z_m}$, increasing in size. Its genus-one Hadamard product is

$$
P_*(t)=e^{D_*t}\prod_m(1-t e^{z_m})e^{t e^{z_m}} .
$$

For $t=e^{-z}$ define

$$
\pi d_*(z)=\Im\log P_*(it),\qquad
 R_*(z)=\log P_*(-t)-\Re\log P_*(it)
$$

with logarithms continued from $t=0$. Thus with $r_m=e^{z_m-z}$,

$$
\pi d_*=D_* e^{-z}+\sum_m\psi(r_m),\qquad
 -R_*=D_* e^{-z}+\sum_m f(r_m)
$$

for the functions $\psi(r)=r-\arctan r,\ f(r)=r-\log((1+r)/\sqrt{1+r^2})$ of angular.md (10). The missing powers in $P_*$ give

$$
P_*(t)=|P_*(it)|(2\cos(\pi d_*)-e^{R_*}).
$$

As in angular.md, $-d_*'\ge d_*,\ -R_*\ge\pi d_*,\
0\le R_*'\le 2(-R_*)$ by the displayed sums. Hence the zeros are simple, exactly one at each

$$
d_*(z_m)=m+1/2-(-1)^m\alpha_*(z_m)/\pi,\qquad
 \alpha_*=\arcsin(e^{R_*}/2),\quad m\ge0.
$$

Indeed within the corresponding phase intervals of half-width $1/6$ in $d_*$, the phase $\pi d_*$ has derivative of magnitude at least $\pi/3$, while $|\alpha_*'|\le2/(e\sqrt3)$.
By (3),

$$
d_*(z)=L_0(z)+\frac{5}{192\pi} e^{sz}+O(e^{2sz}),\qquad
 L_0(z)=\frac3\pi e^{-sz}\qquad (z\to-\infty).                     \tag{4}
$$

The continuous log in (3) is fixed on the positive $z$-axis of that formula and continued across the indicated sector, so the phase in (4) has no additive integer. In particular $N_*(z)=\#\{m:z_m>z\}$ differs from $L_0$ by a bounded amount and $z_m=-s^{-1}\log(m+1)+O(1)$.

This candidate is the universal limit in angular.md. To check explicitly the one point in applying that uniqueness argument to an externally constructed function, subtract the displayed series from the corresponding series of any limit there. With $P=\delta N$ the difference of the counts, integration by parts gives

$$
\pi\,\delta d(z)=e^{-z}\Big(\delta D+\int e^w P(w)\,dw\Big)
                       -\pi(K*P)(z).
$$

Here $P$ is bounded and zero sufficiently far to the right; the formula uses $r\psi'(r)=r-r/(1+r^2)$. Boundedness on the left forces the parenthesis to vanish. The second difference identity of angular.md (11) then follows by the same subtraction of $R+\pi d$. All hypotheses of the energy comparison there hold, so the solution agrees. Consequently

$$
e_\infty=N_*-d_*,\qquad d_*=L_0-\mathcal R*e_\infty,        \tag{5}
$$

where $\mathcal R$ is the resolvent of angular.md, by translating its counting equation. Also $2e^{-\tau}(C+m(X)/\eta)\to D_*$, proving the second claim of (1).


## 3. Quantitative comparison near the edge

Here we give the modest exponential-in-$\tau$ error needed to sum the insertion asymptotics. We use $N,d,e=N-d,U_X,H_0$ of angular.md at finite size, all with odd extensions as there, and for this section put a tilde on a function to mean translation by $\tau$, i.e. evaluation at $y=\tau+z$. Write

$$
P=(I-\mathcal R)*( \widetilde e-e_\infty),\qquad
 A=\widetilde U_X+\widetilde H_0-L_0 .
$$

Thus $P$ is bounded everywhere and

$$
\widetilde N-N_*=P+A,\qquad
   \widetilde d-d_*=-K*P+A .
$$

Fix a small absolute $\gamma>0$, e.g. $1/10$. For $z\ge-\gamma\tau$, the estimates of angular.md (5)–(7) give, with some $c_1>0$,

$$
|A(z)|\le C_1[n e^{-2y}+e^{-y}]
            \le C_2 e^{-c_1\tau}e^{-(z+\gamma\tau)} .              \tag{6}
$$

Indeed $H_0$ decays at least as $e^{-y}$ by its definition and the $e^{-s|y|}$ tail of $\mathcal R$.

Use $R_N(y)$ for the logarithm inside the finite threshold $\arcsin(e^{R_N}/2)$, **including** the factor $\tanh y$ in angular.md (3). For $z\ge-\gamma\tau$ we claim

$$
\widetilde R_N(z)-R_*(z)=\int G(w-z)P(w)\,dw+O(e^{-c_2\tau}),\quad
 G(v)=\tfrac12(\tanh(v/2)-\tanh v).                                 \tag{7}
$$

In fact write $t=\sinh y$, $b_j=\cosh y_j$ for the finite polynomial roots in angular.md, and $T_0$ for its source multiset. Then

$$
\pi d(y)=\sum_{a\in T_0}\arctan(a/t)-\sum_j\arctan(b_j/t).
$$

In $R_N+\pi d$ each source contributes $O(e^{-2y})$. Each root contributes
$\psi(e^{y_j-y})-f(e^{y_j-y})+O(e^{-2y})$.
Indeed the logarithm of $(\cosh y+b_j)/\sqrt{t^2+b_j^2}$ can use $t$ instead of $\cosh y$ at this cost. The derivative of $\psi(e^v)-f(e^v)$ is
$G(v)-\pi K(v)=O(\min(e^{2v},1))$;
hence replacing $b_j/t$ by $e^{y_j-y}$, a relative change $O(e^{-2y_j}+e^{-2y})$, costs the same uniformly. Integration by parts therefore gives the convolution against $G(w-z)-\pi K(w-z)$ of the translated finite count, extended as $n$ to $w<-\tau$, with error $O(ne^{-2y})$. For the limit the identical formula with $N_*$ is exact. In their difference, replace the count difference by $P$. The error satisfies (6)'s first bound when $w+\tau\ge1$ (using $y=w+\tau$), and is $O(n+L_0(w))$ to the left. The $O(e^{2(w-z)})$ decay there bounds the integrated error by $O((1+y)ne^{-2y}+e^{-y})$. This proves (7).


On the same range the finite comparison inequalities needed below are

$$
-d'\ge d-O(e^{-c_2\tau}),\quad
 -R_N\ge\pi d-O(e^{-c_2\tau}),\quad
 -O(e^{-c_2\tau})\le R_N'\le 2(-R_N)+O(e^{-c_2\tau}).
$$

To see this retain $b_j/t$ in the sums and expand the sources:
$\pi d=D_X/t+\sum\psi(b_j/t)+O(ne^{-3y})$,
$-R_N=D_X/t+\sum f(b_j/t)+O(ne^{-2y})$,
where $D_X=\sum_{T_0}a-\sum b_j>0$. The errors allow one derivative by the same expansions. Use the inequalities from §2 for the summands, with the factor $\coth y=1+O(e^{-2y})$ from differentiation (the sums are $O(n)$).

Fix $\epsilon>0$ sufficiently small and put

$$
E=\int e^{\epsilon z}P(z)(K*P)(z)\,dz .
$$

This is finite since $\widetilde N,N_*$ vanish for $z>C_3$ and (6) applies there. Plancherel as in angular.md (12) gives

$$
E\ge0,\quad |(K*P)(z)|\le C\sqrt E\,e^{-\epsilon z/2},\qquad
 \left|\int G(w-z)P(w)\,dw\right|\le\sqrt{2E}\,e^{-\epsilon z/2}.
$$

It follows from (6) and boundedness of $P$ that

$$
E=-\int_{-\gamma\tau}^{\infty}
    e^{\epsilon z}(\widetilde N-N_*)(\widetilde d-d_*)\,dz
                      +O(e^{-c_3\tau})                           \tag{8}
$$

for some $c_3>0$; the omitted left tail costs $O(e^{-\epsilon\gamma\tau})$.

For each rank $m\ge0$ for which both thresholds lie in this range, denote their smaller location by $l_m$ and their distance by $\Delta_m$, with rank zero at the largest location. On the interval between them use $+$ for the later curve and $-$ for the other. The bounded discrepancy from $L_0$ gives $\Delta_m\le C/(m+1)$, using also the fixed bound on the right endpoints for small $m$. Intervals cut at $-\gamma\tau$ can be dropped at exponentially small cost: there are $O(1)$ such ranks by the bounded difference of counts there, and the portions inside have length $O(e^{-s\gamma\tau})$ by the same discrepancy bound. For large $n$, the ranks occurring here are all less than $n$.


Put $q_m=m+1/3$. On the interval the later phase function $d_+$ is at least $q_m$, so its negative derivative is at least $q_m-O(e^{-c_2\tau})$. The earlier one is decreasing. As in the proof of angular.md (12), the threshold displacement $\alpha$ along one curve has Lipschitz bound $2/(e\sqrt3)+O(e^{-c_2\tau})$. At $l_m$ the difference of the two $\alpha$'s is at most

$$
\frac{e^{-\pi q_m+O(e^{-c_2\tau})}}{\sqrt3}
     \left(\sqrt{2E}\,e^{-\epsilon l_m/2}+O(e^{-c_2\tau})\right)
$$

by (7), since both phases there are at least $q_m$. Consequently

$$
d_+(z)-d_-(z)
 \ge (q_m-O(e^{-c_2\tau}))(l_m+\Delta_m-z)
   -\big(2/(\pi e\sqrt3)+O(e^{-c_2\tau})\big)\Delta_m
   -\frac{e^{-\pi q_m+O(e^{-c_2\tau})}}{\pi\sqrt3}
        \left(\sqrt{2E}\,e^{-\epsilon l_m/2}+O(e^{-c_2\tau})\right).
$$

Integrate and sum in (8) with $S=\sum e^{\epsilon l_m}\Delta_m^2$. At the lower bound on the positive term use $e^{\epsilon l_m}$, and at the subtracted terms multiply this by $b=\sup e^{\epsilon\Delta_m}$, arbitrarily close to one for sufficiently small fixed $\epsilon$. Cauchy–Schwarz gives

$$
E+(1/6-2b/(\pi e\sqrt3)-o(1))S\le
 \frac{b\sqrt2(1+o(1))}{\pi\sqrt3}
 \left(\frac{e^{-2\pi/3}}{1-e^{-2\pi}}\right)^{1/2}\sqrt{ES}
             +O(e^{-c_4\tau}).
$$

Thus $E+S=O(e^{-c_4\tau})$ for some $c_4>0$, since the coefficient on $S$ exceeds $0.03$, the one on $\sqrt{ES}$ is below $0.10$. In particular there is a small $a_0>0$ such that, setting $A_0=a_0\tau$,

$$
\int_{-A_0}^{A_0}|\widetilde e-e_\infty|\,dz
                         =O(e^{-2s A_0}).                        \tag{9}
$$

Indeed the phase difference is bounded by (6) and the displayed estimate of $K*P$, while the count difference integrates to at most the sum of lengths for $O(e^{s A_0})$ ranks with $l_m\ge-A_0-O(1)$. Cauchy–Schwarz bounds this by $O(\sqrt S e^{(s+\epsilon)A_0/2})$; decrease $a_0<\gamma$ if necessary.


## 4. Inserting a row

For $a=\cos v,\ 0\le v\le\lambda$, write $w_a(y)=\sinh y/(a+\cosh y)$. Use $g_X(a)=p(X,v/2)/p(X)$ and the exact flat specialization $g_X(c)=\prod_i(a_i+C)$. Integration over the counting function gives

$$
\log g_X(a)=\sum_i\log(a_i+C)+n\log\frac{a+1}{c+1}
             +\int_0^\infty(w_a-w_c)N\,dy .                     \tag{10}
$$

Insert $N=U_X+H_0+(I-\mathcal R)*e$ from angular.md. By odd extensions the last discrepancy term in (10) equals
$\int_0^\infty h_a(y)e(y)\,dy$, where $h_a=(I-\mathcal R)*(w_a-w_c)$. Its transform and tail are

$$
\widehat h_a(\xi)=-2\pi i
 \frac{\cosh(v\xi)-\cosh(3\lambda\xi)}
      {\sinh(4\lambda\xi)(2\cosh(4\lambda\xi)+1)},\qquad
 h_a(y)=-\tfrac83 V(a)e^{-sy}+O(e^{-(s+1/3)y})\quad(y\ge0).          \tag{11}
$$

Indeed differentiate $\log[(a+\cosh y)/(c+\cosh y)]$ in $y$ and use the sine transform from angular.md (integrate in $v$). This gives the numerator divided by $\sinh(\pi\xi)$ before applying $I-\mathcal R$. The first remaining pole is at $is$ with the indicated coefficient, and a shift to $i(s+1/3)+\mathbb R$ gives the error including two derivatives.

We claim

$$
\int_0^\infty h_a(y)e(y)\,dy=
           \frac{5}{96}\frac{V(a)}{V(C)\,W}+O(W^{-1-\delta}).      \tag{12}
$$

Here is the regularization behind this claim. Take a smooth cutoff $\chi$ zero on $(-\infty,0]$ and one on $[1,\infty)$. On $0\le y\le\tau-A_0+1$ the finite discrepancy equals the periodic mean-zero function
$\mathfrak e(d)=\lfloor d+1/2\rfloor-d$ at $d(y)$, except at exponentially tiny shifts of thresholds. More precisely, the shifts in phase are $O((2/e)^m)$ for ranks $m\gtrsim e^{s A_0}$ by angular.md (3),(8), and contribute $O(\exp(-c_5 e^{s A_0}))$ to integrals against bounded tests. On this interval

$$
|d'|\asymp We^{-s y},\qquad |d''|+|d'''|\lesssim We^{-s y},
$$

from angular.md (8), allowing one more derivative by the same representation (the kernels there permit arbitrary fixed orders).


Consequently the part of (12) with test $f=h_a[1-\chi(y-\tau+A_0)]$ is $O(W^{-1}e^{-s A_0})$. Indeed integrate by parts twice with bounded periodic primitives, the first chosen of mean zero. The first boundary term at zero vanishes by $h_a(0)=0$, the second is $O(W^{-2})$, and the integral is bounded by

$$
C W^{-2}\int_0^{\tau-A_0+1}
             (|f|+|f'|+|f''|) e^{2s y}\,dy .
$$

This gives the stated error by (11).

For the remaining test use $y=\tau+z$ and (11), followed by (9). The right tail $z>A_0$ is harmless by boundedness of the discrepancies. Decreasing $a_0$ if necessary, (12)'s left side becomes

$$
-\tfrac83 V(a)W^{-1}
       \int_{\mathbb R}\chi(z+A_0)e^{-s z}e_\infty(z)\,dz
         +O(W^{-1-\delta}).
$$

To evaluate the regularized moment, use (5) at $-3A$ for $A\to\infty$. The portion in $\mathcal R*e_\infty(-3A)$ with weight $1-\chi(z+A)$ is $O(e^{-4sA})$. This is the same twice-integrated bound, now using (4) with derivatives as $z\to-\infty$, and exponentially small shifts from $-R_*\ge\pi d_*$. The bound on the integral is

$$
C\int_{-\infty}^{-A+1} e^{-s|z+3A|}e^{2s z}\,dz=O(e^{-4sA}) .
$$

In the complementary portion use
$\mathcal R(3A+z)=2e^{-s(3A+z)}/(\pi\sqrt3)+O(e^{-2s(3A+z)})$,
whose integrated error is also $O(e^{-4sA})$. Comparing with (4),(5) proves

$$
\int\chi(z+A)e^{-s z}e_\infty(z)\,dz
        =-5\sqrt3/384+O(e^{-sA}).
$$

This gives (12) since $V(C)=\sqrt3/2$.


## 5. Evaluating the bulk and boundary factors

The contribution of a single $a_i=\cos w$, $w=2|x_i|$, from $U_X$ and the elementary terms in (10) is

$$
\log(a_i+C)+\int_0^\infty
             \log\frac{a+\cosh y}{c+\cosh y}\ \nu_w(y)\,dy
    =\log\frac{b((v+w)/2)b((v-w)/2)}{2}.                         \tag{13}
$$

The left formula follows by integrating by parts, using $U_w(0+)=1$ and notation (5) in angular.md. For the equality, differentiate in $v$. The derivative on the left is

$$
-\int_0^\infty \frac{\sinh(v\xi)\cosh(w\xi)}{\sinh(\pi\xi)}
                      \frac{2\cosh(\lambda\xi)}{\cosh(3\lambda\xi)}
                      \,d\xi .
$$

This follows by the same sine transform, using
$(1+2\cosh(2u))/(\cosh(4u)+1/2)=2\cosh u/\cosh(3u)$.
For the right side use

$$
\frac{d}{dv}\log b(v/2)
  =-\frac{\sin v}{\cos v+1/\sqrt2}+\frac{s}{\sin(sv)}
           -\tfrac12\cot(v/2)
  =-\int_0^\infty \sinh(v\xi)\frac{\cosh(\lambda\xi)}
              {\cosh(3\lambda\xi)\sinh(8\lambda\xi)}\,d\xi .
$$

The last equality follows from the elementary fractions

$$
\frac{\cosh u}{\cosh(3u)\sinh(8u)}
   =\frac{2\cosh(2u)}{\sinh(8u)}
        -\frac{2}{e^{6u}+1}-\frac{2}{e^{16u}-1}
$$

and geometric series, or the tangent partial fractions. These formulas extend to the needed interval $|v|\le4\lambda$ by continuity. At $v=3\lambda$ (13) is immediate by the two tangent factors being reciprocal and
$(\cos(3\lambda+w)+1/\sqrt2)(\cos(3\lambda-w)+1/\sqrt2)
   =(\cos w-c)(\cos w+C)$.
This proves (13).

Likewise

$$
\int_0^\infty (w_a-w_c)H_0\,dy=\tfrac12\log D_b(v/(2\lambda)).    \tag{14}
$$

Indeed differentiate in $v$ and integrate by parts on the full real line using odd extensions. The distributional derivative of $H_0$ has Fourier transform $2(\cosh(4u)-\cosh u)/(2\cosh(4u)+1)$, $u=\lambda\xi$, including the atom at zero. Thus the left derivative is the integral against $\sinh(v\xi)d\xi$ on the positive half-line with density

$$
\frac{2(\cosh4u-\cosh u)}{(2\cosh4u+1)\sinh(8u)}
 =-\frac{\cosh(u/2)}{2\cosh(3u/2)\sinh(4u)}
             +\frac1{2\sinh(4u)}+g(2u)j_0(2u).
$$

The identity follows by hyperbolic addition. The three terms give the derivative of (14)'s right side, by the previous log derivative, the elementary tangent transform, and change of variable. At $v=3\lambda$, $b(3\lambda)=3c$ by continuity and the integral in $D_b(3/2)$ is zero: the factor $\cosh(3u/2)$ cancels and the two terms agree by dilation by two. This yields (14).


Combining (10), (12)–(14), the function

$$
\log p(X)-\tfrac12\log{\cal D}(X)-\tfrac5{96}\log W
$$

changes by $O(n^{-1-\delta})$ on adjoining any admissible row, decreasing $\delta$ to at most one if needed. Here $\log(1+V(a)/(V(C)W))=V(a)/(V(C)W)+O(n^{-2})$. Positivity needed for the real logarithms follows from angular.md. For any two lists of large size, compare both with their concatenation and use symmetry in the rows. The difference is $O(\min(n_1,n_2)^{-\delta})$. Thus there is one finite limiting constant for all these lists with the claimed error, proving (1).
