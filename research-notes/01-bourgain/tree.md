# A two-dimensional tree estimate

Proof for checking. This deals with the laminate strategy. No corresponding decomposition of the plane has been established.


## Relation to the scalar case

[Dilworth, Kutzarova, Ostrovskii and Speckhofer](https://arxiv.org/abs/2609.31542) prove cotype $2$ for the quotient of $L_1$ by the closed span of a subsequence of the Haar system, with an application to diamond graphs. The calculation here permits changing two-dimensional directions along the tree. It only obtains exponents strictly greater than $2$.

## Matrix lemma

Fix $1<p<2$. Norms of scalar signals below are $L^p$ on an arbitrary finite probability space of labels. A state $X$ is a pair of signals, written as two rows. Let $X_+,X_-$ be child states and $U_+,U_-$ real two-by-two matrices with

$$
\sum_j U_j^\top U_j=I,\qquad X=\sum_j U_j^\top X_j.
$$

There is a nonnegative function $F(X)\lesssim_p \|\,|X|_2\,\|_p^2$ such that

$$
\sum_j F(X_j)-F(X)\gtrsim_p
  \sum_j\|\,|X_j-U_j X|_2\,\|_p^2. \tag{1}
$$

All constants are independent of the labels and the matrices. For $X=(x,y)$, define

$$
S=\max_{|v|_2=1}\|v^\top X\|_p^2,\quad
 W=\|x\wedge y\|_p,\quad R= W^2/S+W^4/S^3,
 \qquad F=S+c_p R .
$$

Here $(x\wedge y)(s,t)=x(s)y(t)-y(s)x(t)$ with product probability on the two labels. Put $R(0)=0$. Rotation of the two rows preserves both quantities. Since $W\le2S$, the upper bound follows. We use a sufficiently small positive $c_p$.

Write $\|u\|$ for $\|u\|_p$ and $j(u)$ for the derivative of $\|u\|^2/2$, with $j(0)=0$. We use

$$
\|u+v\|^2\ge\|u\|^2+2j(u)v+(p-1)\|v\|^2.\tag{2}
$$

This follows by twice differentiating the squared norm along a line. The nonnegative outer term can be dropped, and Hölder gives
$\|u\|^{2-p}\mathbb E |u|^{p-2}|v|^2\ge\|v\|^2$.
Integrate on the finitely many smooth intervals and use continuity of the first derivative.

The case $X=0$ of (1) is immediate. Rescale to $S=1$, rotate so that $\|x\|=1$, and set $l=j(x)$. Then $l(x)=1$, $\|l\|=1$, $l(y)=0$ by the optimizing angle, and $\|y\|\le1$. Rotate each child's rows independently to write

$$
U_j=\begin{pmatrix}\alpha_j&\beta_j\\0&\gamma_j\end{pmatrix},
 \quad \alpha_j\ge0,\quad
 \sum\alpha_j^2=1,\quad \sum\alpha_j\beta_j=0,\quad \sum(\beta_j^2+\gamma_j^2)=1.
$$

All sums are over the two children. Put

$$
a_j=\sqrt{S(X_j)},\quad \eta^2=\sum a_j^2-1,\quad
 e_j=x_j-\alpha_j x,\quad E_j=x_j-a_j x .
$$

We have $\sum\alpha_j x_j=x$, hence $1\le\sum\alpha_j a_j$ and $\eta^2\ge0$. By (2) at $\alpha_j x$, the linear terms cancel, so

$$
(p-1)\sum\|e_j\|^2\le\eta^2,\quad
 \sum(a_j-\alpha_j)^2\le\eta^2,\quad
 \Big\|\sum\alpha_j E_j\Big\|=\sum\alpha_j a_j-1\le\eta^2/2.
$$

Also $|l x_j|^2+|l y_j|^2\le a_j^2$ and $\sum |l x_j|^2\ge1$. Consequently

$$
\sum(\|E_j\|^2+|l y_j|^2)\lesssim_p\eta^2.\tag{3}
$$


Define

$$
z=x\wedge y,\quad r=\|z\|,\quad z_j=x_j\wedge y_j/a_j,\quad
 Z_j=z_j-\gamma_j z,\quad d_j=y_j-\gamma_j y,\quad
 H_j=(\|z_j\|^2-a_j^2r^2)/a_j .
$$

Any quotient with zero denominator here is set to zero. Applying $l$ to the first tensor coordinate contracts $L^p$, by Hölder. Hence $\|y\|\le r\le2\|y\|$ and

$$
\|d_j\|\le \|Z_j\|+2\|E_j\|+|l y_j|.
 \tag{4}
$$

Indeed $Z_j=x\wedge d_j+(E_j/a_j)\wedge y_j$ and $\|y_j\|\le a_j$. Set

$$
D^2=\sum\big(\|Z_j\|^2+H_j^2+\beta_j^2r^2\big).
$$


We claim

$$
r\Big\|\sum\gamma_j z_j-z\Big\|\lesssim_p\eta^2+\eta D. \tag{5}
$$

From $y=\sum(\beta_j x_j+\gamma_j y_j)$, the difference inside (5) equals

$$
-x\wedge\sum\beta_j e_j+
  \sum\alpha_j E_j\wedge y+
  \sum E_j\wedge(\gamma_j y_j/a_j-\alpha_j y).
$$

The first two terms satisfy the bound already. For the third, we show

$$
r\|\gamma_j y_j/a_j-\alpha_j y\|
 \lesssim \|d_j\|+|a_j-\alpha_j|+|H_j|+\|Z_j\|. \tag{6}
$$

If $|\gamma_j|\|y\|>2 a_j$, then $\|d_j\|\ge|\gamma_j|\|y\|/2>a_j$. The claimed estimate follows by the triangle inequality and $\alpha_j\le a_j+|a_j-\alpha_j|$. If $a_j=0$, the left side is at most $2\alpha_j$. In the remaining case use

$$
r\|\gamma_j y_j/a_j-\alpha_j y\|\le
 4\|d_j\|+2|a_j-\alpha_j|+
 |\gamma_j^2-a_j^2|r^2/a_j .
$$

The last summand is at most $|H_j|+6\|Z_j\|$ since $\|z_j\|\le2a_j$ and $|\gamma_j|r\le4a_j$. This proves (6). Cauchy–Schwarz with (3), (4) proves (5).

By (2) at $\gamma_j z$, using $j(\gamma_j z)=\gamma_j j(z)$,

$$
L=\sum\|z_j\|^2-r^2
 \ge r^2\sum\beta_j^2+(p-1)\sum\|Z_j\|^2
 +2 j(z)\Big(\sum\gamma_j z_j-z\Big).
$$

The exact fourth-power expansion gives

$$
\sum R(X_j)-R(X)=(1+2r^2)L+\sum H_j^2-r^4\eta^2
 \gtrsim_p D^2-O_p(\eta^2)
$$

by (5), absorbing the mixed product. Thus for small enough $c_p>0$, the gain in $F$ controls $\eta^2+D^2$. Finally the residual rows are $e_j-\beta_j y,d_j$, controlled by (3), (4) and the earlier estimates. This proves (1).

## Why this applies to the Haar quotients

Use a finite binary probability tree with positive leaf masses. Let $Y\subset L^1(\Omega;\mathbb R^2)$ consist of all linear combinations of Haar differences with the coefficient at each internal node confined to a prescribed linear subspace of the plane. An arbitrary constant subspace can be included. Equip leaf space with weighted Hilbert norm $\int |f|^2/w$ for any strictly positive weight. Let $P$ be the orthogonal projection off $Y$.

There is an orthogonal two-channel tree representation. At each leaf the entire two-dimensional space is the core. Inductively in the four-dimensional direct sum of the two child cores, project the current node's allowed Haar differences, calling their image $Z$. The parent core is obtained by projecting the two-dimensional constant-on-node functions first into the child cores, then off $Z$. The unused orthogonal complement of the parent core and $Z$ in the four-dimensional space is $W$.

Indeed by induction all descendant Haar subspaces span the orthogonal sum of their corresponding $Z$'s, and constants restricted to either child lie in that child's core plus its descendant Haar subspaces. This proves the corresponding claims at the parent, since a parent Haar difference restricts to constants on each child. The parent core has dimension two because a constant in the descendant and node Haar span has unweighted integral zero. Thus $P$ retains all the $W$'s and the root core, with any allowed projected constant subspace removed from the latter.

Take any family of input functions indexed by labels. Let $X$ at each node be their core coefficients in orthonormal coordinates. The parent core embeds isometrically into the child cores by blocks $U_j$, hence (1) applies. The residual is exactly the component in $Z\oplus W$. If the projected outputs are Rademacher-linear in the labels and the label law satisfies a uniform lower $L^p$ Khintchine estimate, then every scalar coordinate of the retained $W$'s and root core has the form $\sum s_i b_i$, with $\sum b_i^2\lesssim_p \|\sum s_i b_i\|_p^2$. Summing (1) and using $S\le F$ for the root gives

$$
\sum_i\|P x_i\|_{L^2(1/w)}^2
 \lesssim_p \int \big(\mathbb E_s |f_s|^p\big)^{2/p}/w
 \tag{7}
$$

whenever $P f_s=\sum s_i P x_i$. The square root of the leaf probability divided by $\sqrt{w}$ is the leaf coefficient normalization.

For $n$ coordinates one can choose $m=O(n\log(2n))$ signs satisfying the lower estimate. Independent fair signs have a fixed positive probability of giving $|\sum s_i b_i|\ge1/2$ on any fixed Euclidean unit vector, by the second and fourth moments. Chernoff and a $1/(4\sqrt n)$-net give the conclusion since each sign has norm $\sqrt n$. Suppose an $\ell_\infty^n$ copy has lower bound one and upper bound $K$. Choose label representatives $f_s$ of cost at most $K$, and take $w=\mathbb E_s|f_s|+\eta$, $\eta>0$. Each basis representative has cost at least one, so Cauchy–Schwarz and (7) give

$$
n\le (\int w)\sum_i\|P x_i\|_{L^2(1/w)}^2
 \lesssim_p (K+\eta)K m^{2-2/p}.
$$

At $p=4/3$ this rules out uniform copies. In fact this gives uniform cotype for every $q>2$.

To see this, set $A=\mathbb E_s\|\sum s_i(x_i+Y)\|$ under the full fair-sign law, and order the norms $u_i=\|x_i+Y\|$ decreasingly. For the first $k$ coordinates the same expectation is at most $A$ by convexity. Sample signs conditioned on $\|\sum_{i\le k}s_i(x_i+Y)\|\le C A$. For sufficiently large absolute $C$, Markov's inequality removes less than half the universal small-ball probability above, so the same net argument supplies $m=O(k\log(2k))$ labels with the lower Khintchine bound. Repeat (7) and the weight argument on those labels. Sending $\eta$ to zero yields

$$
k u_k^2\le \sum_{i\le k}u_i^2
 \lesssim_p A^2(k\log(2k))^{2-2/p}.
$$

Choosing $1<p<2$ sufficiently close to one makes $q(1/p-1/2)>1$, so summation yields the asserted cotype inequality.
