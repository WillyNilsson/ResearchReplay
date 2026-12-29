# A single cylinder arch between two folded blocks

Finite exact proof using the scalar gas of centers.md and the large-site spin expansions of ../positivity/qcross.md and delta.md. The unsquared cross table was suggested by the hybrid construction in ../tracecheck/hybrid.md.

Use exactly the two blocks $X,Y$ of centers.md, centered at $0,\delta$, and add two **unpaired** sites $u,v$ in cyclic order $X,u,Y,v$. Write $D_{uv}$ for the centered Pfaffian on all $2N+2$ slots, $D$ on the paired slots alone. Put

$$
H_{uv}=q^{-1}\langle P_0(X),+,P_0(Y),-\mid\Psi(X,u,Y,v)\rangle.
$$

At homogeneous parameters this is the two-lift cylinder arch partition for the prescribed sites. Define

$$
g_c(w)=\begin{pmatrix}
 1&p_5&p_5p_6\\
 p_3&p_4&p_5\\
 p_2p_3&p_3&1
 \end{pmatrix}\!(w),\quad
 R_j(h;r,t)=g_{c,h,j}(t-r)\,g_{c,-h,j}(t+r).
$$

Here $p_k(w)=2\sin(w-k\lambda)$ and the label order is $-,0,+$. Let $p_i=0,\delta$ denote the two centers and $\varepsilon_i=-1,+1$ according as $i\in X,Y$. Then

$$
\boxed{
 D_{uv} H_{uv}=\mu\sum_{\mathbf h}\Phi(\mathbf h)
  \prod_{i=1}^{N}R_{\varepsilon_i}(h_i;r_i,u-p_i)
                   R_{-\varepsilon_i}(h_i;r_i,v-p_i).
 }                                                        \tag{1}
$$


Here $\Phi$ is the two-center gas, with the shifted cross table $g_1^\delta$ in the $X,Y$ interactions. In particular (1) requires no summation over the terminal positions. The left side may also use swapped endpoint signs with $q$ in place of $q^{-1}$, by the one surviving arc interpretation.

## Proof

Use unpaired variables $U=e^{2iu},\ V=e^{2iv}$. For fixed generic paired slots both sides of (1) are Laurent polynomials in $U,V$, with powers between $-N,N$ separately. On the left this follows from sa7 (5.4) since each new slot is occupied. On the right each $R$ uses two sine factors. Both expressions are even in each paired angle and invariant under permutations within each block, by folded.md (2) and the displayed gas weights. They are unchanged upon cycling the two blocks with their following unpaired slots, and upon reversing and negating the whole list with endpoint signs chosen for the new order. For the last symmetry the unpaired arguments negate, the signs $\varepsilon$ in their factors reverse upon exchanging the roles of the unpaired slots, and $R_{-j}(h;r,-t)=R_j(h;r,t)$ by the unsquared table. A common shift of all physical angles has no effect, with the two paired centers shifted together.

Induct on $N$, starting with $D_{uv} H_{uv}=\mu$ at size zero by the two-slot formula. We give first the $2N$ interpolation points in $U$, then the corresponding points in $V$. For any pair in X arrange it last in its block, with angle $r$. Set $u=b-r$, using also the value given by replacing $r$ by $-r$.


The ascending difference from $-r$ to $u$ is $b$. Inserting the cup and contracting the bra gives $k_r=\sin r/\sin(b-r)$ times the same expression with the pair removed and the new active site $u'=r$. The scalar Pfaffian multiplier is
$\mu\prod_{w}p_5(w+r)p_6(w+r)$ over the untouched individual slots $w$, including $r$ and $v$.

The gas reduction is identical. In $R_-(h;r,b-r)$ only $h=+$ survives. Then

$$
f_+(r)p_2(b-2r)p_3(b-2r)= k_r\mu p_5(2r)p_6(2r),\qquad
 R_+(+;r,v)=p_5(v+r)p_6(v+r).
$$

For $P(t)=p_5(t)p_6(t)$ the remaining spectators obey

$$
\begin{split}
 J_0(k,+;t,r)R_-(k;t,b-r)
   &=P(r+t)P(r-t)R_-(k;t,r),\\
 J_1^\delta(+,k;r,t)R_+(k;t,b-r-\delta)
   &=P(r+\delta+t)P(r+\delta-t)R_+(k;t,r-\delta).
\end{split}
$$

These identities are by cancellation in the tables for $k=-,0,+$, using $p_j(-x)=p_{8-j}(x)$ with $p_8=-p_0$. Thus (1) holds at each of the X specializations. By the symmetries it holds also for $u=\delta-b\pm r$ on every Y pair. These are $2N$ distinct generic roots in $U$. Similarly $v=\delta+b\pm r$ on Y and $v=-b\pm r$ on X give $2N$ distinct roots in $V$.


After multiplying the difference by $(UV)^N$, these tests leave at most a constant times the product of the two monic root polynomials. To determine it, take $U,V\to\infty$ in fixed generic nonzero ratio. The Pfaffian clustering argument of delta.md §4 gives

$$
D_{uv}/(UV)^N
    =e^{-2i\sum_{w} w}\,2\cos(u-v)D+o(1),
$$

now summing over the $2N$ old slots. Indeed the large pair contributes $U+V$ and its cross prefactors give $(UV)^{2N}$ before centering. Use the sign choice negative at $u$. Formula (2) of qcross.md transports this site past the Y block at error $O(|U|^{-1/2})$ in the bra. All normalized spin entries are bounded in this limit, by the same exchange and the adjacent two-site expansion of delta.md §1. That expansion then gives
$H_{uv}=\mu/(2\cos(u-v))+o(1)$,
since only the old vacuum survives the cap contractions. On the right each pair of $R$'s has leading term $UV e^{-4ip_i}$ regardless of its label. Using $\sum\Phi=D$ gives the same leading coefficient, proving the required vanishing. The identities extend to all regular specializations by continuation.
