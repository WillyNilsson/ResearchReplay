# Closing open strands and the coherent boundary transfer

Working note. Use the normalization in the strip paper (sa10), and the spin and double-row notation in the cylinder paper (sa11), §2. Write $\lambda=\pi/8,\, b=3\lambda,\,\gamma=b/2,\,q=e^{2i\lambda},\,\kappa=e^{6i\lambda}$. For this note $\kappa$ is a phase. The honeycomb step weight is called $\rho$. The claims concern finite width and identities of rational functions, with all cited strip results taken as inputs.

## 1. Link spaces and a complex of open strands

Let $L_N^j$ have basis the noncrossing partial matchings on $N$ ordered sites with exactly $j$ additional unpaired occupied sites, called strands. Unoccupied sites are allowed. A strand cannot be under an arch. Order strands from first to last. An ordinary planar matching operator with no external source acts by gluing, with zero output on an occupancy mismatch, closed loop, or joining two strands. Equivalently it must pass every incoming strand to an outgoing site. The dimension is

$$
\dim L_N^j=
 \sum_{m=j,\ m-j\ {\rm even}}^N\binom Nm
 \left\{\binom m{(m-j)/2}-\binom m{(m-j)/2-1}\right\}
$$

by the ballot count. Indeed read the left ends of arches and the strands as upward steps, and the right ends as downward steps. Matching successive downward steps with the latest unpaired upward step gives the inverse.

Let $L_N^{0,+}$ denote the subspace omitting the empty matching. The following sequence is exact:

$$
\cdots \xrightarrow{d_8}L_N^6\xrightarrow{d_6}L_N^4
 \xrightarrow{d_4} L_N^2\xrightarrow{d_2}L_N^{0,+}\longrightarrow0 .
$$

Here $d_{2r}$ sums the $r$ ways of joining the strands numbered $2j-1,2j$, with signs $(-1)^{j-1}$. For each basis state close **all** these pairs. The resulting nonempty matching $P$ has a set $E(P)$ of outermost arches. The original state is recovered by specifying the $r$ elements of $E(P)$ to reopen. Grouping by $P$ therefore gives the augmented simplex complex on $E(P)$. Explicitly, fix its first element $a$; add $a$ to a subset not containing it and use zero on subsets containing it. This map $h$ satisfies $dh+hd=I$. In particular

$$
\dim\ker d_2=\dim L_N^2-\dim L_N^0+1,
 \qquad \ker d_2=\operatorname{im}d_4.
$$

At four sites the state with four open strands maps to the difference between closing the first two and closing the last two.

Every $d_{2r}$ commutes with every ordinary planar matching operator, using its corresponding sector. To verify this, trace all components after gluing. A mismatch or loop involving no incoming strand is unaffected. If all incoming strands survive, their order is unchanged, so each closure gives the indicated closure on output. If at least two strand pairs die, even first making one closure cannot leave $2r-2$ strands. If exactly one pair dies, the two strands involved are consecutive by planarity. If they are $2j-1,2j$, that closure produces a forbidden loop and all other closures still lose the pair. If they are $2j,2j+1$, the two potentially surviving closures, at $j,j+1$, yield identical output with opposite signs. This proves the assertion. Consequently the complex works for free single rows, zero-source double rows and any other linear combinations of such diagrams, without requiring semisimplicity.


## 2. Spin realization

Use site order in which the horizontal auxiliary spin meets sites $1,\ldots,N$ in order, renumbering the site labels in sa11 if needed. The right auxiliary boundary is the south boundary of sa10, and the argument of the physical column in this convention is $x_i=b-u_i$. Put

$$
\omega=q|+,-\rangle+q^{-1}|-,+\rangle.
$$

Encode each paired arc by $\omega$ on its ordered endpoints. Encode vacancies by $0$ and all strands by $+$ (or all by $-$ for the other source orientation). This is injective. For $+$ strands use the distinguished component orienting every arc $+,-$, which is the maximal lexicographic spin word at fixed occupancy under $+>-$; these components are distinct by the ballot reconstruction. For $-$ strands use the reflected order and the corresponding triangular argument.

The local checked matrix, with output order interchanged so that the auxiliary exits last, is precisely the diagram expansion. On the occupied pair the cup-cap part is $d\,\omega\omega^t$ and the straight part is $cI$, with the coefficients $c,d$ of sa11 (not angle cosines). Creation and annihilation are $h\omega,h\omega^t$, and the through and vacancy entries use the corresponding $a,v,1$. This follows by interchanging the output arrows in the displayed $R$ of sa11 §2.1. The identities $\omega^t\omega=0$ and the two snake contractions $I$ implement loop cancellation and planar composition. The cap $\omega^t$ joining two equal free strands gives zero. At an exterior double-row end the zero-source cap is $|00\rangle + k(t)\omega$ or its transpose, in the order of the adjacent slots. Thus the spin double-row $T_0(t)$ preserves the link images, induces ordinary planar matching operators there, and exactly intertwines the maps in §1.

Use the auxiliary input source $e$ corresponding to $+$ strands, and set the output source to zero. With $l(t),D_e(t),K_e(t)$ as in sa11, extend to ordinary $e$ by adding the term

$$
e^2 q\,m(t)E_{+,-}\quad\text{to }D_e(t),\qquad
 m(t)= l(t)\frac{\sin(t-\lambda/2)}{\sin\lambda}.
$$

It adds $e^2 m(t)|++\rangle$ to $K_e(t)$, so in particular
$K_e(\gamma)=(|0\rangle+e|+\rangle)^{\otimes2}$.
The reflection and crossing verifications are recorded in §6 below. In the single-row notation $A=U_{0,0}(\gamma)$, $B=U_{0,+}(\gamma)$, let

$$
H_0=P,\qquad (I-A)H_j=B H_{j-1}\quad(j\ge1)
$$

where $A$ in each equation acts in the appropriate sector. These are precisely the integrated one-sided source sums. This uses the free boundary spin $+$ at every occupied auxiliary input and a vacant auxiliary output at every step. Thus no extra phases occur on the external sources. The source solution exists on an open set near physical weights by the finite-width decay in sa10 or sa11, and is rational. The same proof for more than one strand uses the product bound for finitely many crossing paths. At infinite width no uniform gap is asserted.

Write $H(e)=\sum_{j=0}^N e^j H_j$. Then $(A+eB)H(e)=H(e)$ and $T_e(\gamma)=(A+eB)^2$. For all $t$, the commutation of $T_e(t)$ with $T_e(\gamma)$ gives $T_e(t)H(e)=H(e)$. Indeed the simple eigenline at eigenvalue 1 is unique near zero source by sa11 §2.3; its eigenvalue for $T_e(t)$ is 1 at source zero, and no positive source degree can contribute to the charge-zero component. Continue rationally. In particular with $T_e(t)=T_0(t)+e T_1(t)+e^2 T_2(t)$,

$$
(I-T_0(t)) H_j=T_1(t)H_{j-1}+T_2(t)H_{j-2}.\tag{1}
$$

The right side uses zero for negative indices. The other boundary orientation follows by reflection and the corresponding source phase convention, or by reflecting the geometric strip before this entire construction. More explicitly, when using a **top source** as in the main three-bridge argument, keep the auxiliary input vacant and take the coherent auxiliary output $\langle0|+e\langle+|$. In this case $B=U_{+,0}(\gamma)$, and a link state with $j$ open strands is encoded by the preceding rule with negative strands and the additional common factor $q^{-j}$. Indeed adjoining a free positive outgoing spin exposes the other end of its arc with weight $q^{-1}$, since this slot is last in the ordered outgoing tensor. For several sources the same argument applies one at a time, and two source legs ending on each other have zero weight. Equivalently include the full cups to the output slots and then contract those slots. The common factor is crucial in interpreting the spin vector, and does not change the sector restrictions of the source-free operators.

For (1) at $j=2$ it also suffices to do the calculation modulo $e^3$.


## 3. Identifying $d_2 H_2$ by an added vacuum row

For this calculation add an outer strip on the **source** side. Geometric reflection permits using sa10 (24), (25), (31) with its north source. Write $d=\sin(2\lambda)$, $c=\cos(3\lambda)$, $C=\cos\lambda$, $a(y)=\cos(2y-b)$, $z=a(y)$, $B_y=(z-c)/(z+C)$, $A_y=2d\sin(b-y)/(z+C)$, $U_y=2d\sin y/(z+C)$. Then $A_yU_y=2c B_y(1-B_y)$. For the extended vacuum the parts with last slot vacant or occupied satisfy

$$
P_v=A P_v+A_y J P_o,\qquad P_o=B_y A P_o+U_y B P_v.
$$

Here $J\colon L_N^1\to L_N^0$ attaches that end of the source-side boundary column to the exposed input strand, and the notation $A,B$ on the base still denotes the single-row operators of §2. By sa10 §4,
$P_v=P+O(1/z)$ and $P_o/U_y\to H_1$.
Consequently with $W=[z^{-1}]P_v$,

$$
(I-A)W=2c(C+c)JH_1,\qquad W_{\varnothing}=0.
$$

On the other hand $JH_1=d_2 B H_1$ by planar composition, including the zero weight for a component that would close on itself. By the intertwining in §1 and uniqueness of the solution with zero empty component,

$$
W=2c(C+c)d_2 H_2. \tag{2}
$$

Since $P_v$ is the ratio of the two degree-$N$ polynomials of sa10 Lemmas 3.1–3.2 and the denominator has leading coefficient $p_N$, it follows that $p_N^2 d_2H_2$ is Laurent polynomial in the $e^{iu_i}$. The same results give Laurent polynomiality of $p_N H_1$ and $p_N P$.

## 4. Pole obstruction and its reduction to four strands

Suppose $p_N^2 H_2$ had a nontrivial pole divisor in $(\mathbb C^\times)^N$. At a generic smooth point take its top polar coefficient $w\ne0$. Formula (2) forces $d_2 w=0$. For any generic fixed $t$, the entries of all $T_j(t)$ are regular there. Taking the leading polar coefficient in (1) after multiplying by $p_N^2$ gives $T_0(t)w=w$. This is an identity of rational functions in $t$. Hence the restriction of $T_0(t)$ to the quotient of $L_N^4$ by $\ker d_4$, which by §1 is isomorphic to $\ker d_2$, has eigenvalue 1. In particular

$$
\det\nolimits_{L_N^4}(I-T_0(t))=0.
$$

No lifting of individual eigenvectors through a Jordan block is needed. When $N<4$ there is no nonzero coefficient $w$.

This vanishing persists in the closure of the pole divisor in $(\mathbb P^1)^N$, wherever the transfer at the given $t$ is regular. An irreducible nonmonomial Laurent factor, with powers of individual variables removed, has positive degree in some variable, say $z_j=e^{iu_j}$. After multihomogenization its restriction to the line where all other $x_i=0$ (that is, $u_i=b$) either vanishes identically or has a projective zero of that positive degree. The closure is precisely the zero locus of this multihomogenized factor because it has no coordinate factors. The transfer at such a point is regular for generic $t$: even at $z_j=0,\infty$, the $R$-entries are bounded rational functions with removable limits at fixed spectral shift. Thus the vanishing would hold at that point for generic $t$, also for a sequence $t\to\gamma$. It suffices to exclude this by a four-strand estimate on the all-flat-except-one line. This last estimate is treated separately.

Once the obstruction is excluded, $p_N^2 H_2$ is Laurent polynomial. An analogous argument for $p_N^2 H_3$ now has polynomial right-hand side factors in (1) after multiplication by $p_N^2$. The leading polar coefficient would satisfy $T_0(t)w=w$ in $L_N^3$, impossible already at $t\to i\infty$ by §5. No second denominator bound on the three-strand resolvent is needed.


## 5. Infinite-rapidity scalar on open link spaces

Let $K=\prod_j\kappa^{\sigma_j}$, $G=K^{-2}=\prod_j i^{\sigma_j}$, with $\sigma_j$ the site spin. Define raising and lowering by two spins

$$
H=\sum_j G_{<j} E_{+,-}^{(j)},\qquad J=\sum_j G_{<j} E_{-,+}^{(j)}.
$$

Both kill the vacancy and both kill $\omega$ on paired sites, as $q i+q^{-1}=0$ and $q-iq^{-1}=0$. The same holds for a surrounding pair over arcs of total spin zero. A tensor with $k$ positive strands therefore has $HJ$ equal to $\sum_{a=1}^k(-1)^{a-1}$ times itself; only flipping back the same strand contributes. A tensor with negative strands has $J=0$.

For $t\to +i\infty$, the two auxiliary rows in $T_0(t)$ have diagonal blocks $K^{-p},K^p$, respectively, for auxiliary spin $p$. The only possible off-diagonal blocks are in position $(-,+)$ for the first row and $(+,-)$ for the second. The one-site coefficients are $2\kappa^{-1}$ and $2\kappa$, directly from sa11. Multiplying the diagonal weights on the two sides of the changed site gives the off-diagonal blocks $2\kappa^{-2}KH$ and $2\kappa^2 KJ$, respectively. The product of the two boundary factors $k(t)k(b-t)$ tends to one. Contracting the auxiliary pair therefore gives

$$
T_0(+i\infty)= I+i(G-G^{-1})+4iG^{-1} HJ.
$$

On $L_N^k$ in either orientation the result is the scalar $1+2\sin(k\pi/2)$. In particular it is $-1$ at $k=3$. The limit follows at generic finite nonzero site spectral variables, which is all §4 needs.


## 6. Coherent boundary check

Use $k(t)=\sin(\gamma-t)/\sin(\gamma+t)$, $l(t)=\sin(2t)/\sin(\gamma+t)$, $m(t)$ from §2. Explicitly

$$
D_e(t)=\begin{pmatrix}
 k&e l&e^2 q m\\ 0&1&e q l\\ 0&0&k
 \end{pmatrix},\qquad
 K_e(t)=\begin{pmatrix}
 e^2 m&e l&q k\\ e l&1&0\\ k/q&0&0
 \end{pmatrix}.
$$

The latter is read as a two-slot vector. The unchanged $R$ of sa11 and these matrices satisfy

$$
\begin{aligned}
 R(t-y)D_{e,1}(t)R(t+y)^tD_{e,2}(y)
 &=D_{e,2}(y)R(t+y)D_{e,1}(t)R(t-y)^t,\\
 R(t-r)K_e(t)&=P K_e(r),\qquad r=b-t.
\end{aligned}
$$

Here $P$ swaps two spins. In direct auxiliary-slot notation, $Z=K_e(t)_{AB}K_e(y)_{CD}$ satisfies

$$
R_{AC}(t-y) R_{BC}(b-t-y)Z
 =R_{BD}(t-y)^t R_{AD}(b-t-y)^t Z.
$$

There is no permutation of the cap labels on the right. As in sa11 §2.2, Yang–Baxter, the last identity and unitarity allow exchange of two double rows. Applied to the dual end the same equality uses $r=b-t$, $b-y$ and inverse transpose. This proves the commutation used in (1). No three-slot fusion claim for the new boundary is necessary here.

For a homogeneous coherent **output** $v_e^t=\langle0|+e\langle+|$, define
$L_m(u)=R(u)_{0,\,\cdot\,;m,\,\cdot\,}+eR(u)_{+,\,\cdot\,;m,\,\cdot\,}$
with $m$ now an input spin label. Then with $s=\gamma-u$,

$$
J_e(s)=\begin{pmatrix}
 k(s)&0&0\\ e l(s)&1&0\\ e^2 m(s)/q&e l(s)/q&k(s)
 \end{pmatrix},\qquad
 J_e(s)L_m(u)=L_m(b-u)J_e(s).
$$

This is a local identity, requiring no assumptions on the other sites. With the opposite end as in §2 one may also rotate the strip first.

For reproducibility, the finite algebraic proof of these four displayed identities is in **coherent.py**. It compares all entries after clearing denominators in $\mathbb Z[e,X^{\pm1},Y^{\pm1},W]/(W^{16}+1)$, $W=e^{i\lambda/2}, X=e^{it},Y=e^{iy}$. Each sine is represented by $2i\sin\theta=e^{i\theta}-e^{-i\theta}$. The code uses the following precise scalings:

$$
\widehat R(u)=(2i)^2\sin(u+2\lambda)\sin(u+3\lambda)R(u),\qquad
 \widehat D(u)=(2i)^2\sin(u+\gamma)\sin\lambda\,D_e(u)
$$

and the same scaling as $\widehat D$ for the other boundary matrices. All operations are additions and multiplications of finite integer coefficient lists, reducing $W^{16}=-1$ at every multiplication. Running the code gives zero coefficient discrepancy in each test, including all powers of $e$. No numerical evaluation or random specialization is used.


## 7. A degree bound after the pole obstruction is excluded

Here assume the polynomiality of $p_N^2 H_j$ for $j=2,3$ from §4 and the four-strand estimate. Then the individual Laurent exponents in any $e^{iu_i}$ have absolute value at most $4(N-1)+1$. The extra $1$ accounts for an occupied slot.

First move the varied site to the end **opposite** the sources, using sa10 (12), (15)–(16). These exchanges act on every sector with exactly the same proof since the auxiliary ends are untouched. For the source equation one uses induction on the number of sources and uniqueness in the regular neighborhoods. Each exchange box is bounded as the varied rapidity tends to either imaginary infinity. It therefore suffices to show growth $O(e^{|\Im u|})$ for the normalized vectors with this last site varied. Take generic earlier parameters near a physical list, so every required finite-width resolvent on the smaller strip exists.

Split the $j$-strand sector according to the last site being vacant, paired to an earlier site, or carrying an exposed strand, in that order. Write $r=e^{-|\Im u|}$. In the single-column operator $A^{(j)}$, there is no auxiliary output at this last box. The two switches between vacant and occupied have weights $O(r)$, since they are single turns. The vacant-to-vacant block is the smaller transfer $A^{(j)}_{\rm old}$. The occupied-to-occupied blocks have the common factor $B(u)\to1$, and their remaining operator is block triangular with diagonal blocks $A^{(j+1)}_{\rm old},A^{(j-1)}_{\rm old}$. Indeed with the last site exposed its strand passes straight along this added row and stays exposed. If paired, temporarily count the other end of its pair as a strand on the smaller strip. The only possible change of type is by joining that strand to an actual exposed strand, producing an exposed last slot. All other strand losses have weight zero. This also covers zero-dimensional blocks. The corresponding source column $B$ is bounded and its off-diagonal switches between vacant and occupied are $O(r)$ as well.

For $j\ge2$ every limiting diagonal block has positive strand count. Thus $(I-A^{(j)})^{-1}$ is bounded, with $O(r)$ switches between vacant and occupied by the block inverse formula. The vacuum is $O(1)$ in its vacant part and $O(r)$ in its occupied part by sa10 Lemma 3.2 at the top end. For $H_1$ use the sa10 §4 numerator bound $2N$ for $p_N H_1$. In the occupied part the exponent has odd parity, giving $2N-1$; division by the generic growth $r^{-2(N-1)}$ of $p_N$ gives $O(1/r)$. The vacant part is $O(1)$ by its single-row stationary equation, using the bounded resolvent of $A^{(1)}_{\rm old}$ and the $O(r)$ switch. Induction with the source column and the bounded resolvents for $j\ge2$ gives $O(1)$ vacant and $O(1/r)$ occupied at every subsequent step. This proves the claimed bound on an open set of earlier parameters and hence identically for the polynomial coefficients.


## 8. Four-strand estimate on a one-site line

Here is a transcription of the separate argument proposed by the lead researcher, to show exactly which estimate §4 requires. Let $x_i=0$ outside a single distinguished site $j$, with arbitrary value at $j$, including either Laurent endpoint. Take $t=\gamma+v$, $v\to0$. On the sector of spin $k\ge4$, the spectral radius of $T_0(t)$ tends to zero.

Indeed expand a matrix element of $m$ double rows in local spin configurations. Each double-row boundary at each end is a vacuum or a pair with charges $+1,-1$ in some order. The latter case costs $O(|v|)$. Let $E$ count such nonvacuum boundary pairs over both ends. At every flat site, the local $R(\pm v)=P+O(v)$. Therefore every discrepancy between a site's incoming vertical spin and the outgoing horizontal spin costs $O(|v|)$, and a discrepancy has magnitude at most 2. At the exceptional site each of the two single-row factors costs at most $O(1/|v|)$, because the two sines in its denominator cannot vanish together. Both Laurent endpoints have bounded local limits.

For each fixed horizontal cut the sum of horizontal spins over the $2m$ single rows is $O(N)$. Indeed the sum at the input boundary is zero, and spin conservation telescopes the difference across any prefix of sites to its initial minus final vertical charge. Thus the sum of all outgoing horizontal spins at flat sites is $O(N^2)$, independently of $m$. The first row of each double row starts with total vertical charge $k$, and the second starts with at least $k$ minus the number of nonvacuum boundary pairs for that double row. Removing the exceptional site costs at most 1 per single row. The total flat-site incoming vertical spin is therefore at least $2m(k-1)-E$. If $F$ is the number of discrepancies, then

$$
2F\ge 2m(k-1)-E-O(N^2).
$$

The total power of $|v|$ is at least $F+E-2m\ge m(k-3)-O(N^2)$. For fixed $N$ choose a fixed $m$ making this exponent positive. Every entry of this finite matrix power tends to zero. This proves the claimed spectral statement and excludes the pole obstruction in §4. The same proof holds for spin $k\le-4$ by reversing signs.


## 9. Reflected top end in a scalar with forced bottom columns

In the orientation with a coherent top (auxiliary output), write $A_e=U_{0,0}+e U_{+,0}$, $B_e=U_{0,+}+e U_{+,+}$, at the column argument. The local intertwiner in §6 on the final site conjugates both $A_e,B_e$ at $x_N=u$ to their counterparts at $x_N=b-u$, and is invertible for generic $u$. Let $P_e$ be the spectral projection for the simple eigenvalue 1 of $A_e$. It is the limit of $A_e^m$ near physical lists, because the total charge decomposition makes $A_e$ block triangular with diagonal blocks those of $A_0$. Then

$$
\langle\varnothing|P_e B_e^k P_e|\varnothing\rangle
   = \operatorname{tr}(P_e B_e^k).
$$

Indeed $P_e$ has rank one, and its empty-to-empty entry is 1 since a positive power of $e$ changes spin. This trace is invariant under the simultaneous conjugation. Expansion in $e$ gives the desired separate reflection symmetry for the scalar with $k$ consecutive forced bottom columns and free top terminals. Only the degree $k$ coefficient can contribute, and all its through paths have net phase one by sa11 §2.3. This avoids any assertion that the local intertwiner fixes either empty boundary vector on a finite strip.


## Audit of the integrated identity

The version of three-bridges.md read around 05:50 UTC uses the same closure, source and spectral-exclusion arguments as here. I found no algebraic discrepancy. Re-running exact3.py gave all 4,6,4,1 cases with the expected grid sizes. I would make the following conventions explicit when combining the notes.

* The unit arrow phase in a complete through path leaves the cut-side $H_j$ with the common factor $q^{-j}$ in its negative-strand spin representation when the top auxiliary output is $+$. Equation (2) of the main note is in that representation; the geometric link notation drops this factor.
* Separate top reflection of a scalar with forced columns follows by conjugating the spectral projection and using its rank-one trace, as in §9, since the finite-strip boundary vectors need not be invariant.
* Any arbitrary list of physical rows beyond the homogeneous or small mixed neighborhoods needs a separate convergence theorem if a probabilistic interpretation rather than the rational identity is desired. All finite algebraic identities here and the homogeneous application avoid this extension.
