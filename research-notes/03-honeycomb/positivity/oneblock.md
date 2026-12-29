# Exact one-block moment and folded determinant

This uses the notation of ../deformation/folded.md except that $a=1/\sqrt2$ below; $d=\sqrt2=2a$. Write $D_N=p_{2N}(z_1,z_1^{-1},\ldots,z_N,z_N^{-1})$, $x_j=(z_j+z_j^{-1})/2$, $D(x,y)=x^2+2axy+y^2-1/2$, and

$$
G(x,y)=\frac{y+a x}{D(x,y)},\qquad J(X)=\mathbf 1^\top G_X^{-1}\mathbf1,\qquad
 G_X=(G(x_i,x_j))_{i,j=1}^N.
$$

Use generic points first, then rational continuation. Empty lists have $J=0$. One has

$$
\boxed{\quad C(X\mid\varnothing)/D_N=4(1+d)\sum_j x_j-2J(X).\quad}     \tag{1}
$$

Moreover $J(X)$ **is exactly** the inverse pairing on the right of sa7 (3.1), at the $2N$ paired spectral variables. Thus its homogeneous evaluation uses the same moment problem as sa7 (4.1).

### Folding and degree

Put $Z=(z_1,z_1^{-1},\ldots,z_N,z_N^{-1})^\top$. For the unpaired matrix $\mathscr C_{ij}=1/(Z_i+qZ_j)$ and the skew matrix $H_{ij}=(Z_j^2-Z_i^2)/(Z_j^2+2a Z_iZ_j+Z_i^2)$ of sa7 §5.2,

$$
\mathscr C^\top+q\mathscr C=(H+\mathbf1\mathbf1^\top)\operatorname{diag}(Z)^{-1}.
$$

Since $\mathbf1^\top H^{-1}\mathbf1=0$, the inverse pairing is $Z^\top H^{-1}\mathbf1$. Mirror exchange $z_i\leftrightarrow z_i^{-1}$ simultaneously negates $H$, so $H^{-1}\mathbf1=(b_1,-b_1,\ldots,b_N,-b_N)^\top$. Direct subtraction gives

$$
H(z_i,z_j)-H(z_i,z_j^{-1})=(z_j-z_j^{-1})G(x_i,x_j).
$$

Thus $G_X$ times the vector $((z_j-z_j^{-1})b_j)_j$ is $\mathbf1$, proving the claim about $J$. The same odd/even block decomposition of $H$ and its Pfaffian prefactor in sa7 (5.3) yields the convenient form

$$
D_N=4^{N(N-1)/2}\left(\frac{2}{1+a}\right)^N
 \frac{\prod_{i,j} D(x_i,x_j)}{\prod_{i<j}(x_i-x_j)^2}\det G_X .
$$

Indeed in the ordered orthonormal basis of symmetric/antisymmetric pairs, the only nonzero block above the diagonal is $G_X\operatorname{diag}(z_j-z_j^{-1})$. Reordering the blocks back gives $\operatorname{Pf} H=(-1)^N\prod_j(z_j-z_j^{-1})\det G_X$. For each pair $z,z^{-1}$ its own prefactor after canceling the sign and difference is $4x^2-2+2a=2D(x,x)/(1+a)$. The four cross factors for $i<j$ multiply to $4D(x_i,x_j)^2/(x_i-x_j)^2$.

Also $D_N J$ is polynomial of individual degree at most $2N$ in the $x_j$. Before pairing, add $\epsilon(\mathbf1Z^\top-Z\mathbf1^\top)$ to the Pfaffian matrix. Its linear coefficient is $\operatorname{Pf}(H) Z^\top H^{-1}\mathbf1$ by the Pfaffian derivative. Clearing the same prefactor and alternant as for $p$, one additional degree at most per variable is used. Pairing $z_j,z_j^{-1}$ gives Laurent powers between $-2N$ and $2N$, symmetric under inversion. This proves polynomiality and degree.

### Invariance of $J$

Under single deletion $x_i=\pm c$, $G(x_i,x_i)$ has a pole with the other entries of its row and column regular generically. Under double deletion $D(x_i,x_j)=0$, the two reciprocal off-diagonal entries have poles. Block inversion therefore deletes the specified variables in $J$.

For merging take $u^2+v^2=1,\ w=a(u+v)$. Put

$$
t_x=8x^4-8x^2+1,\quad P(x)=(1,x,x^3),\quad
 Q(y)=8(y^3-y/2,-a(y^2+1/2),a)^\top .
$$

Direct multiplication gives $P(x)Q(y)=(t_x+t_y)G(x,y)$. Here $t_u=t_v=A=-t_w$. Since $D(u,w),D(v,w)\ne0$ generically, $P(u),P(v)$ kill $Q(w)$, and $P(w)$ kills $Q(u),Q(v)$. Therefore with $E=Q(w)(P(w)Q(w))^{-1}P(w)$ one has $Q_{uv}G_{uv}^{-1}P_{uv}=2A(I-E)$, by complementary ranks. Denote Schur-conditioned kernel by
$G^{[Z]}(x,y)=G(x,y)-G(x,Z)G_Z^{-1}G(Z,y)$. Substituting these identities gives

$$
G^{[u,v]}(x,y)=
 \frac{t_x-A}{t_x+A}\frac{t_y-A}{t_y+A} G^{[w]}(x,y).
$$

Conditioning further on any spectator list preserves both exterior multipliers by Schur complementation. As $x=y\to\infty$, $G(x,x)=1/(2x)+O(x^{-3})$ and

$$
G(x,x)-G^{[Z]}(x,x)=a J(Z)x^{-2}+O(x^{-3}).
$$

Both exterior multipliers are $1+O(x^{-4})$. Comparing therefore proves $J(Z,u,v)=J(Z,w)$.

### Matching the scalar gas

Write $\theta_h(r)=\cos(2r-2h\lambda)$. In the notation of folded.md, $W(h,z)=2d(x+\theta_h)$. Thus

$$
W(h,z)-4(1+d)x=2d(\theta_h-(1+d)x).
$$

At either single deletion the surviving label is $h=-1$, and $\theta_h=(1+d)x$. At double deletion $r,r+3\lambda$ the surviving $(-,+)$ have
$\theta_-+\theta_+=(1+d)(x_1+x_2)$. At merge $r,r+2\lambda$ each surviving $(h,k)=(-,0),(-,+),(0,+)$ satisfies

$$
\theta_h(r)+\theta_k(r+2\lambda)-\theta_{h+k}(r+\lambda)
  =(1+d)(x_1+x_2-\cos(2r+2\lambda)),
$$

by elementary cosines. Since the unmarked gas is $D_N$, it follows that $C/D_N-4(1+d)\sum x_j$ follows the same deletion and merging rules as $J$.

Finally $C$ has individual degree at most $2N$, with $C/D_N=4d\,x+O(1)$ as the last variable $x\to\infty$, from the leading vacant label in folded.md. Block inversion gives $J=2x+O(1)$. So the discrepancy after clearing $D_N$ has degree at most $2N-1$ in each variable. Induct on $N$ starting from zero. The same-group reductions at a first discrepancy would give $4N-2>2N-1$ distinct generic roots in each variable. This proves (1).

In particular for two blocks the signed gas moment determining $S$ has the exact form

$$
C(X\mid Y)/D_N=
 4(1+d)\sum_{j=1}^N x_j-2J(X,Y)-\frac{d}{\cos\lambda}S(X\mid Y).
$$
