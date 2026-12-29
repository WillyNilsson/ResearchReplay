# Exact collision marginal identities

Use sa0 (12.5) on the flat half-plane. Write $d=\sqrt2,\ u=d-1,\ \eta=2\cos(3\pi/8)$, $p_k=\eta h_k$, $X_n=\sum_{k>n}p_k$ so $X_0=1$. On four distinct ordered roots with successive gaps $a,b,c\ge1$, denote by Y the collision mass for two separated arches and Z the collision mass for the nested arches, both with the product probabilities $p$ (multiply the corresponding deficits of sa0 by $\eta^2$). Thus Y has interval lengths $a,c$ and gap b. Z has inner length b and outer length $a+b+c$. Both are symmetric in $a,c$. For any label $\phi(a,b,c)$, use $Y_\phi(k)$ for the sum in which $\phi=k$; use $\Sigma=a+b+c$. Put

$$
F(z)=1-\sum_{k\ge1}p_k z^k,\quad J_n=[z^n]F(z)^2/(1-z),\quad
 G_n=X_n-\sum_{j\ge1}p_j X_{n+j}=\sum_{k\ge1}p_{n+k}X_{k-1}.
$$

Thus on the unit circle

$$
|F(z)|^2=2\Re\left[(1-z)\sum_{n\ge0} G_n z^n\right]
$$

by Fourier coefficients, with Abel limits if necessary. The following are exact for $k\ge1$:

$$
\begin{split}
 Y_{a+b}(k)+p_k &=u(Y_b(k)-Y_a(k)),\\
 G_k+Z_a(k)&=dY_a(k)+Y_b(k),\\
 J_{k-1}&=Y_\Sigma(k)+uY_b(k)+2Y_a(k)+(2+d)p_k,\\
 J_{k-1}-dG_k&=Y_\Sigma(k)-Y_b(k)+d Z_a(k)+(2+d)p_k.             \tag{1}
\end{split}
$$


## Proof

Take roots $0,n,n+m$, $n,m\ge1$, and use $D_j^\pm$ of sa0 with normalization $\eta^2$ above. Write $L(n,m)=\sum_c Y(n,m,c)$. Then $D_{n+m}^+=L(n,m),\ D_0^-=L(m,n)$. Solving the two root recurrences gives

$$
D_n^+=D_{n+m}^-=dL(n,m)+L(m,n).
$$

Separate the partners in these two deficit sums to obtain

$$
\begin{split}
 dL(n,m)+L(m,n)
 &=p_{n+m}X_{m-1}+\sum_{j=1}^{m-1} Z(n,j,m-j)\\
 &=p_n(X_{m-1}-X_{m+n})+\sum_{j=1}^{m-1}Y(n,j,m-j)
                         +\sum_{j=1}^\infty Z(j,n,m).            \tag{2}
\end{split}
$$

The free product terms count coincident or interlaced endpoints. The other sums count all remaining collisions. Finiteness for fixed n after summing m follows from sa0 (12.6) for the first L, and the explicit second line before summation for the remaining quantities as detailed below.

At fixed $m=k$, summing the first equality in (2) over n gives

$$
dY_b+Y_a=X_k X_{k-1}+Z_{a+b};
$$

this is finite because $Z_{a+b}$ has a bounded inner marginal length and a summable outer length. At fixed $n=k$ summing the first equality in (2) over m gives $dY_a+Y_b=G_k+Z_a$. At fixed $m=k$ summing the second equality over n gives
$dY_b+Y_a=p_k+G_k+Y_{a+b}+Z_a$, proving the first relation of (1). At fixed $n+m=k$ summing the second equality gives

$$
(d+1)Y_{a+b}=\sum_{n=1}^{k-1}p_n(X_{k-n-1}-X_k)+Y_\Sigma+Z_{a+b}.
$$

Subtract this from the fixed-$m=k$ first equality. The difference of the free terms on the right is $X_k-\sum_{n<k}p_n X_{k-1-n}=J_{k-1}-p_k$. Use $(d+1)Y_{a+b}=Y_b-Y_a-(d+1)p_k$ to obtain the third formula of (1). The last follows immediately.

Two further variants from the remaining summations are

$$
\begin{split}
 uY_a+Y_b&=p_k\sum_{j=0}^k X_j+Z_b,\\
 (d+1)Y_{a+b}&=p_k\sum_{j=0}^{k-2} X_j+Z_\Sigma \quad(k\ge2).
 \end{split}
$$

The first uses $\sum_{m\ge1}(X_{m-1}-X_{m+k})=\sum_{j=0}^k X_j$, the second uses the first equality at fixed $n+m=k$.
