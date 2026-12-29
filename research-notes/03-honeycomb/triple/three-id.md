# Pointwise triple-to-double identity

Working proof for the honeycomb strip. This is a finite-count identity at the critical weight; it does not assert conformal invariance. For $h$ horizontal bands write $D_h$ and $T_h$ for the products of critical chord weights summed over mutually disjoint ordered pairs and triples crossing the strip from bottom to top. Coordinates at each cut use unit horizontal spacing. Then for $h\ge6$

$$
\boxed{\quad D_h[0,1;y-1,y]=\sum_{x<y<z}T_h[0,1,2;x,y,z].\quad}              \tag{1}
$$

The right hand side sums over two top ports with the middle one fixed. There is no gap multiplier. It suffices that, in one of the two triangular groupings and a suitable horizontal orientation, the top mark have column index $y\ge3$. For the stated range of $h$ this is automatic. The proof uses a polynomial $U$ of four gauge operators of degree at most five. Finding $U$ was suggested by looking at the large-imaginary-spectral-parameter limit of the commuting double rows of *Uniform marked-polygon estimates and sharp finite bridge moments*. The proof only needs single columns.

## Operators and critical weights

Set $\lambda=\pi/8,\ Q=e^{i\lambda},\ q=Q^2,\ k=Q^6,\ i=Q^4,\ c=\cos(3\lambda),\ \rho=(Q+Q^{-1})^{-1}$. The site basis is $0,+,-$ of spin $0,1,-1$. The cup is $q|+,-\rangle+q^{-1}|-,+\rangle$, its cap the transpose without conjugation. A closed component contributes zero. Single columns of rhombi use the triangular weights of the strip arch-moment paper §2 or equivalently the $R(v)$ below. Ordered inputs are (south, west), outputs (east, north). Take $v=\lambda$ or $2\lambda$ uniformly. A vacant tile has weight 1. On a single occupied input the coefficients of keeping and swapping the ordered slots are respectively $U_0,\rho^2$. The single cup or cap has coefficient $A_0$. On two occupied inputs, the coefficients of the identity and cup-after-cap are $F_0,E_0$. The values are

$$
\begin{array}{c|cccc}
 v&U_0&A_0&F_0&E_0\\\hline
 \lambda&\rho&\rho^2&\rho^2&0\\
 2\lambda&\rho^2&\rho&0&\rho^2 .
\end{array}
$$

At $v=2\lambda$ this is the triangular splitter times its transpose. Both choices represent the same honeycomb strip by the two rhombic groupings, with horizontal top offset respectively $-h/2$ for $v=\lambda$ and $h/2$ for $v=2\lambda$. This can be seen by taking rhombus angles $2\lambda/(3/8)$ and $\lambda/(3/8)$.

Stack $h$ tiles from bottom to top. Write $M_{ts}$ for the matrix on $3^h$ spin words on the vertical cut, conditional on bottom spin $s$ and top spin $t$. It shifts total charge by $s-t$. Abbreviate

$$
A=M_{00},\quad B=M_{0,+},\quad C=M_{+,0},\quad D=M_{+,+}.
$$

In a product of matrices columns are ordered from right to left in the formula as one travels from left to right in the strip. A bottom or top $+$ prescribes a strand there. With only $+$ prescribed, no two bottom ports can be paired, and no two top ports can be paired. A through strand has net phase one. These statements follow either by contracting the cup diagrams, or by the zero total turn of a path from the bottom to the top of a rectangle.

Write $L,P$ for the left and right vacuum column and row vectors. They have charge zero, empty coordinate one and

$$
A L=L,\qquad P A=P,\qquad A^r\longrightarrow L P .
$$

For completeness, this last limit holds on the full spin space. Expand a matrix entry of a finite power by its boundary matchings. After cancellation of closed loops every remaining component has ends on the two vertical cuts, possibly on the same one. All phases have absolute value one. At fixed height the term with any through strand between these cuts tends to zero by the single-path estimate in the proof of Lemma 2.3 of the strip arch-moment paper. Other strands can be bounded independently by the convex-domain bound. For the other matchings, same-side strands have finite total mass in the two half strips by the same bound and monotone exhaustion. Any pair of finite families at the two ends is compatible for all sufficiently large widths, so dominated convergence gives the product of the two vacuum vectors. The empty-to-empty entry is one. Finite dimensionality gives exponential decay on nonzero spin and off this one-dimensional vacuum on spin zero. In particular all inverse operators below converge as geometric series on the charges where they are used.

## Four charges

Let $K$ be multiplication by $k^m$ at total spin $m$. The charge operators $E,F,J,H$ are sums of single-site operators dressed by diagonal factors on all earlier sites in bottom-to-top order. Their local parts before the scalar in the last column, their shift $d_g$, their earlier-site multiplier on spin $m$, and their scalar are

$$
\begin{array}{c|c|c|c|c}
g&g_{\rm loc}&d_g&w_g^m&\text{scalar}\\\hline
E& |+\rangle\langle0|+Q^{-3}|0\rangle\langle-|&1&k^m&e^{-iv}\\
F& |-\rangle\langle0|+Q^{3}|0\rangle\langle+|&-1&k^m&e^{iv}\\
J& |-\rangle\langle+|&-2&i^m&1\\
H& |+\rangle\langle-|&2&i^m&1 .
\end{array}
$$

For the site coefficient without the final scalar write $g(s)=\langle s+d_g|g_{\rm loc}|s\rangle$, zero for illegal indices. Then

$$
g M_{ts}= w_g^s M_{ts}g+g(s)M_{t,s+d_g}
      -g(t-d_g)w_g^{\mathsf m}M_{t-d_g,s},                             \tag{2}
$$

where $\mathsf m$ denotes spin, so the last diagonal factor is read at the output spin of the entire expression. This follows by composing single-tile identities. With $a_g$ the last-column scalar in the table and $K_g=w_g^{\mathsf m}$, the tile identity is

$$
R(g_{\rm loc}\otimes I + a_g K_g\otimes g_{\rm loc})=
 (a_g g_{\rm loc}\otimes I + K_g\otimes g_{\rm loc})R .
$$

It is verified by the displayed entries of $R$ on the nine inputs. The intermediate vertical terms cancel along the column.


The elementary charge relations are

$$
J^2=H^2=0,\quad JH+HJ=\tfrac12(1-(-1)^{\mathsf m}),\quad
 FJ=iJF,\quad HE=iEH,\quad
 EF=k^{-1}FE+\frac{Q^3}{k^2-1}(K^2-1).                              \tag{3}
$$

For distinct sites the relevant commutations follow from the tails in the table. At one site the formulas follow from the local action, with the diagonal differences in the last formula telescoping. In particular $J,H$ commute with $A$, so they annihilate the left and right vacua by uniqueness. On a nonempty fixed set of occupied sites, $\ker J=\operatorname{im}J$. Indeed $J$ anticommutes with the raising operation $|+\rangle\langle-|$ on the first occupied site up to the identity, since all contributions from later sites cancel. Thus, for vectors of spin two, a difference killed by $J$ pairs to zero with every row $\phi$ satisfying $\phi J=0$.

Put

$$
r_j=Q^3 k^j+iQ^{-3} k^{-j},\quad s_j=Q^3 k^j-iQ^{-3} k^{-j},\quad
 X=F+iEJ,\qquad Y=F-JE .
$$

Then $r_1=-r_0$, $r_0/r_2=1+\sqrt2$. For any row $\phi$ of spin $j$ with $\phi J=0$,

$$
\phi[A,X]=r_j\phi C,\quad \phi[X,C]=0,\quad
 \phi X J=0,\quad \phi C J=0.                                          \tag{4}
$$

Indeed $CJ=JC$, $XJ=iJF$. In (2) put $a=M_{0,-}, b=M_{-,0}$. Then $JB=a+iBJ,\ Jb=bJ-K^{-2}C$,
$[A,F]=Q^3KC-a$, and $[E,A]=B-Q^{-3}K b$. Substituting these into the first commutator and discarding left multiples of $J$ gives (4). The other commutator is $[X,C]=JD-i K A J$.

Define currents

$$
P_1=PC(1-A)^{-1}=PX/r_0,\quad
 L_1=(1-A)^{-1}CL=-Y L/s_{-1},\quad
 L_+=(1-A)^{-1}BL=(E+qHF)L/(1+q).                                  \tag{5}
$$

The first formula follows from (4). For the second use $[A,F]=Q^3KC-a$ as above, and $J[A,E]L=-aL+iQ^{-3}K^{-1}CL$. For the third use $[E,A]L=BL-Q^{-3}KbL$, $HCL=-K^{-2}bL$, and $HaL=BL$. Also

$$
P_1 X(1-A)=(r_0+r_1)P_1 C=0,\qquad P_1 C X=0,                       \tag{6}
$$

by (4), (5) and invertibility on spin two. This cancellation is the reason a mark summed all the way to the right of a fixed top port is tractable.


## A commuting operator and two boundary identities

At spin two define

$$
U=c\left(k E^2J+k^{-1}HF^2-2cQ^3 EHFJ+q EJEHJ\right).
$$

Set

$$
\begin{split}
 W&=B^2 L,\qquad V=B L_+,\qquad \phi=P_1 C,\qquad w=P C^2,\\
 W'&= B^3 L_1+(D B^2+B D B+B^2 D)L+r_2^{-1} X B^3 L .
 \end{split}
$$

The three necessary identities are

$$
J[U,A]=0,\qquad
 w U=\phi(1-A),\qquad
 J U W'=J(1-A)W.                                                        \tag{7}
$$

The first is on the entire spin-two space. For the second note that $wJ=\phi J=0$. The algebra establishing (7) uses the displayed charge relations and two additional short vacuum identities. We provide details and an exact finite verification separately.

For the adjoint, write $T^\star$ for conjugate transpose followed by reversal of site order on both sides. Since $R^\dagger=\mathrm{Swap}\,R\,\mathrm{Swap}$ and all the tiles are identical, $A^\star=A,\ B^\star=C,\ D^\star=D,\ L^\star=P$. Reversing the tail products gives

$$
E^\star=Q^{-3}K^{-1}F,\quad F^\star=Q^3K^{-1}E,\quad
 J^\star=iK^2 H,\quad H^\star=-iK^2J .
$$

Thus on spin two

$$
U^\star=c\left(kE^2J+k^{-1}HF^2-2cQ^3 HEJF+k HJFHF\right).
$$

Here $HEJF=EHFJ$. The two vacuum relations are

$$
R_+=HFHF+EE+(q-1)EHF,\qquad
 R_-=JEJE+FF+(q^{-1}-1)FJE,\qquad R_\pm L=0.                          \tag{8}
$$

Indeed expanding by (2)–(3) gives $(1-A)R_\pm L=0$, which suffices by their nonzero charges. With $a=M_{0,-}$, the adjoint of the second identity in (7) follows by expanding the following stronger calculation:

$$
U^\star B^2 L-B^2 L-(BA-AB)L_+
     =c(k a B + k^{-1} B a)R_+L .
$$

Use $A L_+=L_+-B L$ to obtain the desired form $U^\star W=(1-A)V$. In particular the row identity holds on all spin-two columns. No assertion that $H W'=0$ is needed.


## Closing the identity

Take first $y\ge3$ in column coordinates and write $m=y-3$. Then

$$
D_h[0,1;y-1,y]=w A^m W .
$$

In the triple sum the rightmost top source $z>y$ has already been summed in $P_1$. The leftmost one $x<y$ is either strictly before the three consecutive bottom columns, in one of those columns, or in one of the $m$ intervening empty columns between the bottom block and the top mark. Thus the sum is

$$
\phi A^m \left[B^3L_1+(D B^2+B D B+B^2 D)L\right]
    +\phi\sum_{j=0}^{m-1} A^j C A^{m-1-j}B^3 L.
$$

Every row $\phi A^j$ is of spin two and is killed on the right by $J$. By (4) and (6), the second term is

$$
r_2^{-1}\phi(A^m X-XA^m)B^3L=r_2^{-1}\phi A^m X B^3L.
$$

This gives $\phi A^m W'$ for the triple sum. Finally, (7) gives

$$
\phi A^m W'=w U (1-A)^{-1}A^m W'
             =w(1-A)^{-1}A^m U W'
             =w A^m W .
$$

For the middle equality expand the inverse in powers of $A$. Each commutator with $U$ is killed by $w A^j$ since $J[U,A]=0$, $A$ commutes with $J$, $wJ=0$, and $\ker J=\operatorname{im}J$ at spin two. The last equality uses the third identity in (7) for the same reason.

For an arbitrary middle mark, reflect the actual strip horizontally if needed so that the middle top position relative to the middle bottom position is nonnegative. The triple then has the same form by relabeling, and the pair from the two left launches may be replaced by the one from the two right launches by translating one lattice unit. Use $v=\lambda$ to put the top mark in column $y\ge 1+h/2$. This proves (1).

Summing in $y$ makes the total triple weight equal to the weight of the adjacent pair with adjacent top endpoints summed over shifts. In particular a pair estimate with a gap at both ends can now bound a triple with no restriction at its top.


## Cost of the double adjacency

Conditional on the ordered-turn estimates used in tracecheck/direct.md, one has

$$
\sup_y D_h[0,1;y-1,y]\lesssim h^{-4},\qquad
 \sum_y D_h[0,1;y-1,y]\lesssim h^{-3}.                                  \tag{9}
$$

Here is a detailed application of the argument of §4 of that note. Take the two strict bridges, and run independent fixed depth middle-third trees on them to make at least $p>200$ disjoint interior triples on each. There are no arbitrary end pieces and no need for the end extension. Read the second bridge reversed, with adjacent-port reverse turns between the two bridges at their starts and at their ends. Use a cyclic list of their relative shapes and all the local recoding data. The prescribed launches fix all relative translations. Before dropping the endpoint equations the two horizontal displacements must agree, and both sums of vertical displacements must give height $h$ in the upward convention. A fixed $y$ prescribes both horizontal displacements separately.

On each of the two trees use first-success parameters $\delta_i$ as in direct.md. In case of complete failure on at least one tree, discard the equations and the first-hit condition at the lower adjacent turn. This leaves an ordinary open chain. Take just the failed tree's $p$ failures at $\delta\asymp h^{-1/2}$, using default probes at all turns not in its selected triples. The trial placement sums of direct.md (6) and its individual failure gains give $O(h^{\alpha-p/32})$, negligible even compared with the first bound of (9).

In case of success on both trees, the ordinary piece and turn powers of direct.md (2) give baseline $h^0$ instead of $h^\alpha$. For clarity about the cyclic use, first condition on all nonmiddle strings at the two successful $M$ pieces. Every first-hit test incident to either deletion can be replaced by the necessary stopped-string tests including tags as in direct.md §4. Fix other shapes temporarily. For fixed $y$ remove the two vector atoms separately. For summed $y$, remove first the vector atom on one side at the horizontal displacement determined by the other side. Then sum the other atom in horizontal position, retaining only the prescribed residual height on that side. The ordinary bound $B_j\lesssim j^{-1/4}$ takes the place of the two-dimensional $b_j(x)\lesssim j^{-5/4}$ on $j\ge\delta_i h$. Consequently one gains $h^{-2}$ twice in the fixed-$y$ case and $h^{-2}h^{-1}$ in the summed case, at a multiplier at most $C(\delta_1\delta_2)^{-2}$ including both special GG costs.


After removing the equations the two lists between deleted middles are open lists, with the two exposed probes of each deletion disjoint in jumps. There is no global translation condition on either list. The integrations of continuum/ordered.md apply identically. Each removed middle had free baseline $D^\alpha$ before the atom cost, each endpoint probe is integrated once, and no new turn is introduced by opening the list. Equivalently there are as many original turns as pieces, giving the stated $h^0$ baseline before the two atom gains and small-retreat costs. For each noninitial chosen $\delta_i$, the $p-1$ retained failures at the preceding parameter pay $C\delta_i^{(p-1)/16}$ as in direct.md (7), independently on the two disjoint trees. The resulting dyadic sums and the trial placements of small retreats converge. This proves (9).

The deduction of (9) is uniform for $h$ large. For the finite operator verification of (1) see triple-cert.py and triple-cert.md, with $A,B,C,D$ as in this note. An alternative device there permits all displacements and all heights via flat rows.


## Addenda

In fact (1) holds at **all** heights via the delay register in triple-cert.md. Use checked $R(0)=I$ with ordered inputs (south,west), outputs (east,north). Adding $j$ such rows above the strip adds exactly $j$ columns of delay for each upward terminal. In the proof of $A^r\to LP$ the upper register has emptied or killed any initial nonvacancy after $j$ columns, since its output is required vacant. Its final state depends only on the final $j$ columns and the original strip, so the same rank-one limit applies. The charge operators have site-specific factors $e^{\pm iv_l}$ and the adjoint reverses that list as well. The reversed list gives the same column convergence by an input register. Hence (7) and the calculation through $y\ge3$ apply unchanged, then deleting the register gives (1) without restriction. This also follows for arbitrary rapidities by rational continuation, using finite-width convergence near mixed triangular lists only.

For the **summed** estimate (9), no new probabilistic argument is needed. It is exactly Proposition 8.1 of sa7. The optional fixed-shift estimate in the preceding section is independent. The independent summed proof in three-bridges.md and closure.md passed my audit, including reruns of exact3.py and coherent.py.
