# Real-rootedness of the homogeneous open-strip normalizer with one varied site

Working note, 29 December 2026. No claim of priority. This finite identity supports analytic continuation and does not prove a scaling-limit theorem.

Let $\lambda=\pi/8$, $C=\cos\lambda$, $c=\cos(3\lambda)$, $h=b^2(1-b^2)$, $n\ge1$. By [OpenAI, Critical strip-crossing mass on the honeycomb lattice](https://github.com/openai/math/blob/main/preprints/Critical-strip-crossing-mass-on-the-honeycomb-lattice-September-26-2026/main.pdf), (28) and Lemmas 5.1–5.2, the monic degree $n$ polynomial

$$
g(b)=p_{n+1}(b,C,\ldots,C)/p_n(C,\ldots,C)
$$

is the unique monic polynomial of degree $n$ for which

$$
Q(b)=(b-C)^{2n+1}(b-c)^n g(b)
 =P_0(h)+b P_1(h)+b^2 P_2(h).
$$

Here the statement about $g$ can be taken as its definition. The nonvanishing of each $p_n(C,\ldots,C)$ also follows inductively. Namely the generic polynomial identity $p_{n+1}(b,X)=p_n(X)g_X(b)$ passes to the limit by continuity of the monic linear system, starting at $p_1=1$ and using the zeros proved below.

**Claim.** All $n$ zeros are distinct and in $(-\infty,-1)$. Equivalently, on changing variable to $B=(b-c)/(b+C)$ the polynomial $(1-B)^n g((c+CB)/(1-B))$ has all zeros simple in $(1,(1+c)/(1-C))$.

## Phase fixed point

Write $M=(2n+1)C+nc$. On the nonempty compact convex polytope of tuples $1\le b_1\le \cdots\le b_n,\ \sum b_j\le M$, form the trial $g(b)=\prod_j(b+b_j)$ and its $Q$. Put

$$
\phi(t)=(2n+1)\arctan(t/C)+n\arctan(t/c)-\sum_j\arctan(t/b_j).
$$

It increases strictly from zero to $(n+\tfrac12)\pi$, since each positive term in its derivative has denominator strictly less than $t^2+1$, each negative term has denominator at least that large, and the sum of positive numerators is at least the sum of negative magnitudes. At $t\ge0$, $b=\sqrt{1+t^2}$, we have

$$
0<Q(b)/|Q(it)|\le 1 .
$$

Indeed each trial factor has ratio $(b+b_j)/\sqrt{b^2+b_j^2-1}\le\exp(b_j/b)$. With $u=1/b$, the ratio for a $C$-factor is $(1-Cu)/\sqrt{1-c^2u^2}\le\exp(-Cu)$ since $c\le C$ and $\operatorname{arctanh}(Cu)\ge Cu$. The combined ratio for one $c$ and one $C$ is $\exp(-\operatorname{arctanh}(cu)-\operatorname{arctanh}(Cu))$.

For $t_j=\sqrt{b_j^2-1}$ let

$$
\alpha_j=\arcsin\!\left[\frac{t_j Q(b_j)}{2b_j|Q(it_j)|}\right]\in[0,\pi/6].
$$

At its own $b=b_j$, keep the ratio for this one factor exact and bound all others as above. This gives

$$
\sin\alpha_j\le e^{-1}\frac{t_j}{\sqrt{2t_j^2+1}}\le\frac{1}{e\sqrt2}<\sin(7\pi/80),
$$

where the last comparison follows, for instance, from $\sin u\ge u-u^3/6$ near zero.
Form $\widetilde b_j=\sqrt{1+\widetilde t_j^2}$ with

$$
\phi(\widetilde t_j)=j\pi+(-1)^{n-j}\alpha_j.
$$

These values are continuous and strictly ordered, with all $\widetilde b_j>1$. If their sum exceeds $M$, project by multiplying $(\widetilde b_j-1)_{j=1}^n$ by $(M-n)/(\sum \widetilde b_j-n)$ and adding back the ones. Brouwer's theorem supplies a fixed point with distinct coordinates $>1$.

Assume momentarily that projection is inactive. Since $\Im Q(it)=(-1)^n |Q(it)|\sin\phi(t)$, at a fixed point

$$
\frac{Q(b_j)-Q(-b_j)}{2b_j}=\frac{\Im Q(it_j)}{t_j}.
$$

In the general decomposition $Q=\sum_{k=0}^3 b^k P_k(h)$, obtained using $b^4=b^2-h$, the difference of these two quotients is $(b_j^2+t_j^2)P_3(-b_j^2t_j^2)$. The degree of $P_3$ is at most $n-1$, so its $n$ distinct zeros imply the claimed missing harmonic. Uniqueness gives the desired $g$.

## Excluding a fixed point on the clipping face

It suffices to rule out $\sum b_j=M$ when the output before projection satisfies $\widetilde b_j\ge b_j$ for every $j$. Set

$$
s=\frac43,\quad y_j=\operatorname{arcosh} b_j,\quad
 d(y)=n+\tfrac12-\phi(\sinh y)/\pi,\quad
 N(y)=\#\{j:y_j>y\}\quad(y>0).
$$

Then $d(y)>0$ decreases strictly to zero, with $d(y)=O(e^{-3y})$ by the equality of sums and the expansion of arctangent at infinity. Continue $e(y)=N(y)-d(y)$ oddly from $y>0$. Its distributional derivative is

$$
e'=-\delta_0-\mu-K*\mu+\frac{(2n+1)A_C+n A_c}{\pi},\quad
 \mu=\sum_j(\delta_{y_j}+\delta_{-y_j}),
$$

where $A_a(y)=a\cosh y/(\sinh^2 y+a^2)$ and $K(y)=1/(2\pi\cosh y)$. This follows from
$A_{\cosh v}(y)=(\operatorname{sech}(y-v)+\operatorname{sech}(y+v))/2$.
The unit atom at zero accounts for $e(0+)=-1/2$.

With Fourier convention $\hat f(\xi)=\int e^{-i\xi y}f(y)\,dy$, $\widehat{\operatorname{sech}}=\pi/\cosh(\pi\xi/2)$. Taking $v=i\lambda,3i\lambda$ in the formula for $A$, contour shifting inside the pole-free strip gives

$$
\widehat{e'}=-1-\left(1+\frac{1}{2\cosh(\pi\xi/2)}\right)\widehat\mu
 +\frac{(2n+1)\cosh(\lambda\xi)+n\cosh(3\lambda\xi)}{\cosh(\pi\xi/2)}.
$$

The left side extends holomorphically to $|\Im\xi|<3$ by decay and integration by parts. Continue the right side meromorphically. At $\xi=is$ the coefficient of $\widehat\mu$ vanishes, and

$$
-2s\int_0^\infty \sinh(s y)e(y)\,dy= -1-(2n+1)\sqrt3<0. \tag{1}
$$

The same integral has the opposite sign by a quantization estimate. At $y_j$, writing $m=n-j$,

$$
d(y_j)\ge m+\tfrac12-(-1)^m\alpha_j/\pi.
$$

Thus as a function of $d$ the staircase $N$ is bounded above by the staircase increasing from zero by one at every $m+h_0$ with $h_0=33/80$ for even $m\ge0$ and every $m+1/2$ for odd $m\ge1$. Let $E(d)$ denote this upper staircase minus $d$. Define the positive change-of-variable weight $W(d)=\sinh(s y)|dy/dd|$ and $r=2/11$. The elementary estimate proved below says $W(d)d^{1+r}$ is nonincreasing. Consequently

$$
\int_0^1 W(d) E(d)\,dd
 \le W(h_0)h_0^{1+r}
 \left(\frac{h_0^{-r}-1}{r}-\frac1{1-r}\right)
$$

by the signs of $E$ on either side of $h_0$. Beyond one, the ordinary midpoint staircase minus $d$ has nonpositive weighted integral on every unit interval and every initial part of it, since $W$ is decreasing. The even intervals have an extra step on $(2k+h_0,2k+1/2)$, which contributes altogether at most

$$
W(h_0)h_0^{1+r}(\tfrac12-h_0)2^{-1-r}\sum_{k\ge1} k^{-1-r}
 \le W(h_0)h_0^{1+r}(\tfrac12-h_0)2^{-1-r}(1+1/r).
$$

The two constants in parentheses, with their factors, add to a negative number. Indeed $(80/33)^{2/11}<1.175$ and $2^{-13/11}<0.441$ by raising to the eleventh power, giving a sum $<-0.008$. This contradicts (1).

## Elementary weight estimate

Put $F(t)=\phi'(t)$, $\Delta(t)=\pi d(\operatorname{arsinh}t)=\int_t^\infty F(v)\,dv$. At equality of sums $F$ is a positive linear combination of

$$
f_{a,b}(t)=\frac{1}{(t^2+a^2)(t^2+b^2)},\qquad 0<a<1\le b.
$$

Indeed couple positive and negative derivative numerators with the same total mass and subtract each pair of reciprocal denominators. With $y=\operatorname{arsinh} t$, write $w=s\tanh y\coth(s y)-\tanh^2 y$. Differentiating $\log(Wd^{1+r})$ in $\log t$, the desired sign is equivalent to

$$
(w-t F'/F)\frac{\Delta}{tF}\ge 1+r.
$$

It suffices to prove this for each $f_{a,b}$. Both factors for $F$ are averages of the corresponding factors for $f_{a,b}$, with the same weights proportional to its contribution to $F$. Use Cauchy–Schwarz on the positive factors.

Write $x=t^2/(t^2+a^2)$, $z=t^2/(t^2+b^2)$, and $q=(x+z)/2$. By concavity of $\tanh$ and $\coth(s y)>1$,

$$
w\ge \max(1,s\tanh y)-\tanh^2 y\ge1/3.
$$

Thus $w-t f'/f\ge1/3+4q$. By arithmetic-geometric mean,

$$
\frac{\int_t^\infty f(v)\,dv}{tf(t)}
 =\int_1^\infty \frac{du}{(1+x(u^2-1))(1+z(u^2-1))}
 \ge\int_1^\infty\frac{du}{(1+q(u^2-1))^2}.
$$

Putting $u_0=\sqrt{q^{-1}-1}$, this last integral equals

$$
\frac{(1+u_0^2)^2}{2u_0^3}
 \left(\arctan u_0-\frac{u_0}{1+u_0^2}\right).
$$

Its product with $1/3+4q$ is at least $13/11$. Indeed

$$
\arctan u-\frac{u}{1+u^2}-\frac{78u^3}{11(1+u^2)(13+u^2)}
$$

vanishes at zero and has derivative $4u^2(5u^2-13)^2/[11(1+u^2)^2(13+u^2)^2]$. This proves the estimate.
