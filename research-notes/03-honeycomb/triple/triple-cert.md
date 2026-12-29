# Exact check of the pointwise triple-strip algebra

Use the notation of three-id.md. In [triple-cert.py](triple-cert.py) the single letter $Y$ represents the **normalized** current $(JE-F)/(z^{-1}-iz)$, so $YL=L_1$. Otherwise the letters agree. Set $z=Q^3,\ t=\sqrt2-1,\ v=1-q^{-1}$. The symbol $v$ in this note is a scalar unrelated to angles. Products act on columns from right to left.

For clarity the matrix in the script uses input order (south,west), output order (north,east), with unit factor $\sin(2\lambda+u)\sin(3\lambda+u)$ cleared. Consequently the two terms in the intertwining identity after applying $R$ are ordered $I\otimes a_g g_{\rm loc}+g_{\rm loc}\otimes K_g$. The check covers all angles $u$. Each entry of the cleared matrix is a Laurent polynomial in $e^{iu}$ with exponents between $-2$ and $2$. The site factors of a generator are constant or of degree one, so testing $e^{iu}=Q^j$ for $0\le j<7$ suffices including at any cleared poles.

Use

$$
U=c(q^3 E^2J+q^{-3}HF^2-2cz\,EHFJ+q\,EJEHJ).
$$

The following identities have no vacuum restriction, with the input charge indicated.

$$
J U J=0\quad(4),\qquad J[U,A]=0\quad(2).
$$

In particular $U$ preserves the image of $J$ and commutes with $A$ modulo that image at charge two. For input charge $m=1,2,3,4$,

$$
[A,X]=r_{m-1} C+J(ik^{m-1} z^{-1}b-B),\qquad
 [X,C]=J(D-ik^{m-2}A).
$$


Take $R_2=JEJE-vFJE+FF$, $R_3=(JE-q F)R_2$, $R_1=(i/t) H R_3,\ R_0=-H R_2/v$. Direct term expansion gives

$$
(1-A)R_2L=0,
$$

hence $R_2L=0$ by nonzero charge, and all four operators kill the vacuum. Write

$$
\chi=r_2^{-1} X B^3+B^3Y+DBB+BDB+BBD,\qquad
 V_0=aAB+iBAa-AaB-iABa-t(aB+iBa),\quad V_1=aBB+iBaB-BBa.
$$

The only lengthy expansion in the certificate checks the following finite identity,

$$
\{J(U\chi-(1-A)B^2)+2ic^2Q V_0 R_0+ctz V_1 R_1+cz B^3 R_3\}L=0 .
$$

Thus $U\chi L=(1-A)B^2L$ modulo ${\rm im}\,J$, using $\ker J={\rm im}\,J$ on charge two. No condition involving $H\chi L$ is assumed.

For the other end use

$$
L_+=(E+qHF)/(1+q),\quad R_2^+=HFHF+(q-1)EHF+EE,
 \quad U^*=c(q^3 E^2J+q^{-3}HF^2-2cz\,HEJF+k\,HJFHF).
$$

Here $L_+$ denotes the operator so the corresponding state is $L_+L$. The formula for $U^*$ is on input charge two, taking conjugate transpose and reversing the site list, as in the main proof. The reversed rapidities remain real and the corresponding calculation works for any list.


The certificate checks

$$
(1-A)L_+ L=B L,\qquad(1-A)R_2^+ L=0,\qquad
 \{U^* B^2-B^2-(BA-AB)L_+-c(kaB+k^{-1}Ba)R_2^+\}L=0.
$$

Again $R_2^+L=0$. Since $(BA-AB)L_+L=(1-A)B L_+L-B^2L$, the last formula gives $U^* B^2L=(1-A) B L_+L$. Taking the reversed adjoint gives the required row equation $PC^2 U=P_1 C(1-A)$.

## How to verify

Run Python 3 with assertions enabled and SymPy installed. The script uses exact arithmetic in the cyclotomic field $\mathbb Q(Q)$ throughout. The checks expand products using (2) to move $E,F,J,H$ to the right of all column entries. Then (3) moves $F,H$ to the left of $E,J$ within each remaining generator word. In vacuum identities $JL=HL=0$ and $AL=L$ allow two further simplifications. An $H$ followed only by $E,J$ is commuted across that suffix by (3). A last column $A$ followed by a generator word $W$ is removed by $AWL=WL-[W,A]L$, expanding each $[g,A]$ via (2). All rearrangements are individual equalities. Completeness or uniqueness of the chosen reductions is unnecessary because the resulting collected expressions vanish term by term.

Finally the displacement assumption can be removed at *all* heights. Add a row of parameter $u=0$ in the $R$-matrix convention of this script, above the strip. Since $R(0)$ is a permutation this shifts every top endpoint one column to the right. Repeating gives a displacement at least three. In a long rectangle these extra rows delay the top symbols by a fixed number of columns. Once the number of columns exceeds that delay, the initial register has had to be empty and only the last finitely many columns can affect the final register. Thus the same rank-one limit argument applies directly.
