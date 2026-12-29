# Mixed folded and unfolded boundaries

Use the notation of ../deformation/folded.md, including the sign convention for rapidities there. Assume sa7 §§5.1–5.3 (disk vector, Pfaffian, and gas identities). This finite statement uses neither the two-block interpolation's exceptional cluster coefficient nor any asymptotic. The code hybrid-cert.py uses ../deformation/folded-cert.py to check the extra algebra in the cyclotomic field exactly.

## 1. Identity

Take folded angles $X=(r_1,\ldots,r_m)$, unpaired angles $Y=(v_1,\ldots,v_n)$, and let

$$
V=(r_1,-r_1,\ldots,r_m,-r_m,v_1,\ldots,v_n),\quad
 \mathcal D=P(V)P(Y)
$$

using the centered vacuum Pfaffian $P$ of sa7 §5.3. As usual $b=3\lambda,\ d=\sqrt2,\ q=e^{2i\lambda},\ \mu=2\cos b=2\sin\lambda,\ \lambda=\pi/8$. Write $c_r=\cos(2r)$, $k_r=\sin r/\sin(b-r)$. Use the same $K_0,K_+,K_-$ and cup $\omega$ as in folded.md. Define

$$
M(r)=2c_rK_0(r)-\mu\left[
 k_r\langle00|+q^{-1}(1-2k_rc_r/\mu)\langle+-|
       +d k_r\sin(2r-\lambda)\omega^\top\right].
$$

Define $P_2(X)$ as the sum of tensor products with exactly one $M$, other entries $K_0$, plus $-\mu/q$ times the sum over $i<j$ with $K_+,K_-$ at $i,j$ and $K_0$ elsewhere. Set

$$
\mathcal L(X;Y)=(P_2(X)\otimes\Psi(-Y)^\top)\Psi(V)
$$

using normalized disk vectors and ordinary transpose.

At homogeneity glue the upper infinite half-cylinder of circumference $2m+n$ to a lower infinite half-cylinder of circumference $n$, along just the $n$ ports $Y$, closing its own circle in the lower half. If $n=0$, take only the upper cylinder. Denote by $H(i,j)$ the ordinary critical single-path mass connecting two of the remaining $2m$ ports, with all other remaining ports vacant. Then

$$
\mathcal L(0^m;0^n)=2m-\mu\sum_{1\le i<j\le 2m}H(i,j).       \tag{1}
$$

Indeed $K_0(0)$ imposes vacancies, $M(0)=2\langle00|-\mu q^{-1}\langle+-|$. The two different-site insertions supply the same coefficient for pairs in different sites. Gluing pairs of disk diagrams gives zero for every closed loop, while a connection oriented with first sign $+$ gives $q$. These are diagram identities, or follow by the cup contraction with all interior marked ends of the half-cylinders forgotten. Physical cylinder interpretations here require ordinary admissible circumferences as in sa7.

For an angle argument $w$ put $p_j(w)=2\sin(w-j\lambda)$, and take the entrywise square root of the cross table of folded.md with these signs:

$$
g_c=\begin{pmatrix}
 1&p_5&p_5p_6\\
 p_3&p_4&p_5\\
 p_2p_3&p_3&1
 \end{pmatrix}.
$$

Retain the one-body $f$, same-block $g_0,J_0$, and $W$ of folded.md. Sum over labels $h_i$ for $X$ and $a_j$ for $Y$, all in $\{-1,0,1\}$, subject only to $\sum_j a_j=0$. The weights are

$$
\begin{split}
 \Phi={}&\prod_i f_{h_i}(r_i)\prod_{i<i'}J_0(h_i,h_{i'};r_i,r_{i'})
 \prod_j\mu^{|a_j|}\prod_{j<j'}g_{0,a_j,a_{j'}}(v_{j'}-v_j)\\
 &{}\ \cdot\prod_{i,j}
 g_{c,h_i,a_j}(v_j-r_i)\,g_{c,-h_i,a_j}(v_j+r_i).
\end{split}
$$

The two identities are

$$
\boxed{\quad \sum\Phi=\mathcal D,\qquad
 \sum\Phi\sum_i\left(2(1+d)c_{r_i}-W(h_i,e^{2ir_i})/2\right)
       =\mathcal D\,\mathcal L(X;Y).\quad}                      \tag{2}
$$

The fold–unfold coupling uses a single copy of each sine in the cross table. This is possible because each of the two kinds of label has a distinct role. Naive assignment of cross tables to all edges of three folded blocks already fails for the scalar in size $(1,1,1)$.


## 2. Interpolation

The spin checks in hybrid-cert.py model the upper triangular matrix of bras

$$
\begin{pmatrix}
  K_0&K_+&M\\
  0&K_0&-\mu q^{-1}K_-\\
  0&0&K_0
  \end{pmatrix}.
$$

Multiply in site order and tensor on the physical slots. Its $13$ entry on the full product is $P_2$. The matrix satisfies the reflection, pair swap, double deletion and merge identities (2), (3) and the $C_*$-identity in §2 of folded.md, with $C_*^\top$ in the last one multiplied by the identity matrix. The new $13$ entries are exactly those checked in spin2(). For deletion of one folded site the special values $r=-b/2,(\pi-b)/2$ give $2c_r=\pm\mu$ and its inserted state is $|00\rangle\pm\omega$. Then $M$ kills the state by $2c_r-\mu k_r\mp(\mu-2k_rc_r)=0$, as do $K_\pm$. Thus $\mathcal L$ is symmetric and even in the folded angles and satisfies the same normalized rules of §2 of folded.md there. On the unfolded sites symmetry follows from exchanging by inverse braids on the two disk vectors; at separation $3\lambda,2\lambda$ reduce by insertion and transpose reduction on the two vectors. Thus $\mathcal L$ deletes or merges to the midpoint, respectively. As $e^{2iv_j}\to0,\infty$, both disk vectors reduce to deletion of the vacant site. These rules also hold trivially for the unmarked contraction, which equals one by disk planar loop cancellation.

The gas sums follow the same rules upon division by $\mathcal D$. Explicitly, the spectator identities of §3 of folded.md hold for $g_c$ with the right sides $p_5^2p_6^2,p_5^2$ replaced by $p_5p_6,p_5$, respectively (function gs()). Reversal holds directly on the displayed table. Hence at a folded double deletion or merge, the two mirrored copies give the two single Pfaffian spectator factors, including cancellation of both minus signs in a merge. At a single deletion $r=-b/2$ the two copies become one $3\lambda$ spectator identity per unfolded site. Shifting the second partner by $\pi$ in the other single deletion produces the sign $(-1)^{n-\sum_j a_j}=(-1)^n$, as required with $f_-=-\mu$ and the centered Pfaffian sign under that shift. For an unfolded reduction, each folded spectator contributes its two ordinary centered Pfaffian factors. The weights and scalars within the two separate lists are those checked in folded.md §3 and sa7 §5.3. Neutrality of the unfolded labels is preserved by each permitted lift. The marked increment coincides on the cancelling residue pairs and adds no deletion or merge correction, by the trigonometric identities in ../positivity/oneblock.md under “Matching the scalar gas” (or substitute $W=2d(c_r+\cos(2r-2h\lambda))$). In particular at the pole $r,r+\lambda$ the two possible pairs $(-,+),(0,0)$ simply exchange their shifted cosine values. The cross factors introduce no new poles, and the same spectator identities give all the old residue cancellations.

Here are degree details. Write $z_i=e^{2ir_i},w_j=e^{2iv_j}$, $N=2m+n$.
* As functions of $w_j$ both sides are Laurent of degrees between $\pm(m+n-1)$ with removable poles away from zero and infinity. For the spin side this uses (5.4) of sa7, $P(-Y)=P(Y)$, and equal occupancies at glued slots, so the two half-powers give integral powers. For the gas the within-$Y$ product has upper degree $n-1-a_j^2$ by neutrality, and each incident cross pair gives one more power, at either end. At $w_j\to0,\infty$ the leading term comes from $a_j=0$, the scalar at each incident cross pair is one, and that of the other unfolded sites is one after multiplying by neutrality, as in sa7. Thus the leading coefficient is deletion on both sides.
* In $c_{r_i}$ the unmarked degree is at most $N-1$, and the marked one at most $N$. Sign symmetry and the angle period suffice to pass to polynomials, with apparent spin poles at $\sin(b-r_i)=0$ removed by using the reflected representative. For spin coefficients use the occupied-site degree savings of sa7 (5.4). The factors of $K_\pm$ cost one power of $e^{\pm ir_i}$ on a slot pair with one occupied site. The terms of $M$ involving two occupied sites cost at most two such powers. In the gas every cross pair is $O(z_i)$ at infinity, while any same-list pair is $O(z_i^2)$; $f_0\sim z_i,\ f_\pm=O(1)$. Hence only $h_i=0$ can supply the top degree of the marked sum, and there the factor $2(1+d)c_{r_i}-W/2=2c_{r_i}$ occurs. Likewise the spin top degree can only arise on the vacant pair of $M$, with factor $2c_{r_i}+O(1)$. Consequently once the unmarked identity holds, the marked difference also has degree at most $N-1$.

Prove the two assertions of (2) in order, inducting on size in each case. At a first discrepancy with $n>m$, deletion at zero and infinity reduces the degree bounds in $w_j$ to $\pm(m+n-2)$. The $4(n-1)$ distinct generic roots from the unfolded reductions thus force the discrepancy to vanish. If $m\ge n$ and $m>0$, a folded variable has $4m-2$ distinct generic roots from the folded reductions, exceeding $2m+n-1$ except when $m=n=1$.

At the exceptional size, write $u=2\cos(2r),\ y=e^{iv},\ Q=e^{i\lambda},\ z=e^{ir}$. Then

$$
\mathcal D=(u+y^2)(u+y^{-2})+2d-3,\quad
 \mathcal D\,H_{12}=\mu(y^2+y^{-2}-z^2Q^{-6}-z^{-2}Q^6).
$$

Here $H_{12}$ is the disk coordinate pairing the two folded slots. The first formula is $p_3$ of sa7. The second follows from the Laurent degree one in $y^2$, the leading coefficient by deletion and $p_2$, and the two zeros when the unfolded slot pairs by $3\lambda$ with either neighbor (cyclic order). Hence $\mathcal D\,\mathcal L=(u-\mu k_r)\mathcal D-(\mu-u k_r)\mathcal D\,H_{12}$. The function base() checks both gas identities by substitution at three distinct values of $y^2$ over the rational function field in $z$, sufficient by degree. Size zero is immediate. This proves (2).
