# Explicit obstruction to finite Ptolemy

In the width-two triangular strip of sa10, columns $0,\ldots,m+1$, keep the bottom ports at $0,1,m,m+1$. With $s=\rho$, $e=(0,1)^t$, the same-wall chord partition for $i<j$ is

$$
h_{ij}=e^\top R_t Q^{j-i-1} R_s P^i e,\quad
 P=\begin{pmatrix}s^4&s^3\\0&1\end{pmatrix},\
 Q=\begin{pmatrix}s^2&s^4\\s^2&s^2\end{pmatrix},\
 R_s=\begin{pmatrix}s^3&s^4\\s^3&s^2\end{pmatrix},\
 R_t=\begin{pmatrix}0&s^4\\s^3&s\end{pmatrix}.
$$

Order the paired cut states as both paired, both vacant, and the defect states as upper, lower. The entries follow by enumerating the four vertices in a column in that order. On the right $e^\top P=e^\top$, so columns beyond the second port contribute no extra factor.

Put $r=s^2(1+s), t=s^2(1-s), u=t/r, D_{ij}=h_{ij}^{-4/5}$. Then $h_{i,i+k}=A_i r^{k-1}+B_i t^{k-1}$, with $A_i=(s+s^4)(y_i+x_i/s)/2,\ B_i=(s-s^4)(y_i-x_i/s)/2$, where $(x_i,y_i)=R_sP^ie$. At $i=0,1$ these two entries are $s^4+is^6,s^2+is^6$. The asymptotic

$$
D_{0,m}D_{1,m+1}-D_{0,m+1}D_{1,m}
 \sim (A_0 A_1)^{-4/5}\cdot(4/5)(1-u)
     \left[\frac{B_1}{u A_1}-\frac{B_0}{A_0}\right]
     (ur^{-8/5})^{m-1}
$$

follows by first-order expansion. The bracket exceeds $0.30$ and $ur^{-8/5}>1.06$ by elementary interval arithmetic. Meanwhile $D_{0,1}D_{m,m+1}\le D_{0,1}^2<17$. Thus Ptolemy fails for all sufficiently large finite $m$. At $m=32$ the left side is approximately $23.49$ in high precision. This obstruction uses diverging aspect ratios and does not apply to a fixed smooth scaling limit.
