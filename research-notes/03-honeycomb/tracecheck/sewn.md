# A spin basis and sewn critical chord sums

This extends hybrid.md using only its inputs and its finite identities. At homogeneity the basic new geometry is a finite slit in an infinite cylinder. No asymptotic or scaling statement is assumed here. The proof gives the individual spin coordinates after a change of basis at arbitrary unpaired slots, and a resolution of the identity on those slots.

## 1. Statement

Use the notation of hybrid.md. Write $P_0(X)=\bigotimes K_0(r)$, $P_2(X)$ as there, and denote by $\widetilde P_i$ the same bra with all spins flipped and $q$ conjugated. Only constants are conjugated in trigonometric identities; this convention is compatible with ordinary conjugation and spin reversal on real angles.

For a folded list $X=(r_i)_{i=1}^m$ and an unpaired list $Y=(v_j)_{j=1}^n$ put $V(X;Y)=(r_1,-r_1,\ldots,r_m,-r_m,Y)$, $P_{XY}=P(V(X;Y))$ for the centered Pfaffian, and define the vectors on the $Y$ slots

$$
U_i(X;Y)=(P_i(X)\otimes I)\Psi(V(X;Y)),\quad i=0,2.
$$

Use $\widetilde U_i$ for the version with $\widetilde P_i$. All vectors are in the neutral subspace where the sum of the $n$ spins is zero. Let $Z$ be another folded list, of arbitrary size, and $\tau$ an optional relative rapidity shift. To be precise about the shifts we use an upper unfolded list $Y$ and lower unfolded list $-Y+\tau$; their pairwise differences have opposite signs.

For $\mathbf a=(a_j)$ in $\{-1,0,1\}^n$ with sum zero, define

$$
G_{\mathbf a}(Y)=\prod_j\mu^{|a_j|}\prod_{j<k}g_{0,a_j,a_k}(v_k-v_j).
$$

In the hybrid gas of (2) in hybrid.md, sum only over the folded labels, omitting $G_{\mathbf a}$, to obtain $F_X^0(\mathbf a;Y)$. Explicitly

$$
F_X^0(\mathbf a;Y)=\sum_{\mathbf h}
 \prod_i f_{h_i}(r_i)\prod_{i<i'}J_0(h_i,h_{i'};r_i,r_{i'})
 \prod_{i,j}g_{c,h_i,a_j}(v_j-r_i)\,g_{c,-h_i,a_j}(v_j+r_i).
$$

Define $F_X^2$ by inserting $\sum_i(2(1+d)c_{r_i}-W(h_i,e^{2ir_i})/2)$. Our identity is

$$
\boxed{\quad
 P_{XY}P_{Z,-Y+\tau}
 U_i(X;Y)^\top\widetilde U_j(Z;-Y+\tau)
 =\sum_{\mathbf a}G_{\mathbf a}(Y)
 F_X^i(\mathbf a;Y)\,F_Z^j(\mathbf a;Y-\tau),
 \qquad i,j\in\{0,2\}.
 \quad}                                                     \tag{1}
$$

As elsewhere, use continuation at poles of the separate summands. The $00$ contraction is identically one after dividing by the two vacuum polynomials. The two folded lists have no direct interaction.

At homogeneity glue an upper half-cylinder of circumference $2|X|+n$ to a lower of circumference $2|Z|+n$ at the $n$ consecutive unpaired ports. Take $n>0$ and admissible circumferences as in sa7. If $|X|=|Z|$, this is the usual infinite cylinder slit along $2|X|$ consecutive ports. Put $A_X$ for the total positive weight of single arcs between two distinct upper-bank ports with all other bank ports vacant, $A_Z$ similarly, and $A_{XZ}$ for the weight of pairs of disjoint arcs with one joining two upper-bank ports and the other joining two lower-bank ports. As usual the arcs may traverse the seam. The $20$ and $02$ contractions give $2|X|-\mu A_X$ and $2|Z|-\mu A_Z$ by hybrid.md's argument. The $22$ contraction gives

$$
4|X||Z|-2\mu(|Z|A_X+|X|A_Z)+\mu^2 A_{XZ}.               \tag{2}
$$

Indeed two inter-bank arcs would join the earlier upper occupied port to the earlier lower occupied port in the common gluing order. Such an arc must have identical signs at its ends (an even number of cup factors), whereas the marked banks use opposite sign orders. Each intra-bank arc has the indicated coefficient regardless of its traversals, by cup contraction. The same count is the real part of the contraction using $P_2$ at both banks, where a pair of through-arcs instead has purely imaginary coefficient. The use of $\widetilde P_2$ in (1) avoids these through-arcs algebraically.


## 2. Dual spin bras

Denote a word's partial spin sums by $S_\ell$, including the total. At generic angles there are two bases of bras on the neutral sector. Write $L_{\mathbf a}(Y)$ for the upper bras and $R_{\mathbf a}(Y)$ for lower bras evaluated at **negative** angles; the argument $Y$ always lists the upper angles. They satisfy

$$
L_{\mathbf a}R_{\mathbf b}^{\top}=0\quad(\mathbf a\ne\mathbf b),
 \qquad \Delta_{\mathbf a}=L_{\mathbf a}R_{\mathbf a}^{\top}\ne 0.
$$

Only differences of angles enter, so a common shift changes neither set.

Here are construction and proof together. The central words $\mathbf 0$ have vacant coefficient one, and their bras are supported respectively on words of partial sums $\le0$, $\ge0$. They are the unique such normalizations orthogonal to the opposite noncentral bras. At length zero take the scalar one. Induct on $n$, constructing all noncentral bras before the central ones at each length.

For a noncentral $\mathbf a$, sort the slots by increasing label, retaining order within each class. On this sorted list take

$$
\langle-^{\,k}|\ \otimes L_{\mathbf 0}(Y_0)\otimes\ \langle+^{\,k}|,
 \qquad Y_0=(v_j:a_j=0),
$$

where $k$ is the number of plus labels. Pull back this bra by the exchange matrices $B(v_i-v_{i+1})$ which take the original list into sorted order, in the convention of folded.md. This gives $L_{\mathbf a}(Y)$. For $R_{\mathbf a}(Y)$ sort in decreasing order, take signs $+,0,-$ using $R_{\mathbf0}(Y_0)$ centrally, and pull back by the lower exchanges $B(v_{i+1}-v_i)$ on the negative list. Hence $R_{\mathbf a}(Y)$ is spin reversal and constant conjugation of $L_{-\mathbf a}(-Y)$. In particular all these bras are invariant under shifting all their angles equally.

On simultaneously interchanging two neighboring slots of the labels and angles, each bra at the permuted list pulled back by exchange is proportional to the original. Indeed unequal labels preserve the within-class order, so the two sorting maps agree by braid and inverse identities, with proportionality one. An equal-label transposition in the sorted list gives a scalar on the fixed identical spins, or uses central covariance at smaller length. All the scalars are nonzero generically.

The support conditions on general words are

$$
(L_{\mathbf a})_{\mathbf t}\ne0\ \Longrightarrow\
 S_\ell(\mathbf t)\le S_\ell(\mathbf a)\quad\text{for all }\ell,
$$

with inequalities reversed for $R$. For the proof start in sorted order and undo the neighboring exchanges of unequal labels. At each step a pair of labels $u<v$ becomes $v,u$ for the upper bra. The only modified partial sum, at the break, is bounded above both by its predecessor plus one and its successor plus one. As $v=1$ or $u=-1$, one of these bounds gives exactly the desired inequality. The lower proof is reversed. The diagonal component stays nonzero: to give the new diagonal word only the old diagonal can contribute, since all other partial sums must agree, and the old pair is already the smallest permitted at the break. Its multiplier is the off-diagonal position-changing entry for a zero and nonzero, or the opposite-spin interchange entry for two nonzeros. Both are generically nonzero.

For two distinct labels of total zero move an index with $b_j>a_j$ to the first place by simultaneous slot permutations. The upper and lower exchanges are inverse transposes, and covariance is up to nonzero scalars. The support inequalities at the first place now exclude a nonzero overlap. The diagonal overlap is a single nonzero product of diagonal components. This proves biorthogonality among noncentral words and allows construction of the central bras. For instance the span of lower bras having some positive partial sum is precisely the coordinate subspace of words having some positive partial sum, by the support inequalities and triangularity. The upper annihilator of all lower noncentral bras is a line supported on words with nonpositive partial sums. Its vacancy component is nonzero: restricted to the remaining negative-excursion words of that support the corresponding lower noncentral bras give an invertible triangular matrix. This proves the claimed support and normalization. Central covariance up to scalar follows because the annihilator line is preserved by exchange. This completes the induction. In particular $\Delta_{\mathbf0}=1$.

Two useful symmetries follow by uniqueness. Reversing the slots, negating their angles and flipping all spins preserves the construction of the upper bras (and separately the lower), with labels reversed and negated. This is the reflected braid symmetry of sa7. Interchanging upper with lower by constant conjugation and spin reversal holds also at the central word as asserted above. These arguments require neither a positive form nor any assumptions at coincident rapidities.


## 3. Vacuum coefficients

Let

$$
D_{\mathbf a}(Y)=P(Y)L_{\mathbf a}(Y)\Psi(Y),\qquad
 \widetilde D_{\mathbf a}(Y)=P(-Y)R_{\mathbf a}(Y)\Psi(-Y).
$$

We claim

$$
D_{\mathbf a}(Y)\widetilde D_{\mathbf a}(Y)/\Delta_{\mathbf a}
       =G_{\mathbf a}(Y).                                      \tag{3}
$$

First take a sorted increasing word with $k>0$. Put $S_j(w)=2\sin(j\lambda-w)=-p_j(w)$ and, for $u\le v$ with at least one nonzero, define

$$
T_{uv}(w)=
 \begin{cases}
 S_2(w)S_3(w)&u=v=\pm1,\\
 S_3(w)&uv=0,\\
 1&uv=-1.
 \end{cases}
$$

Then

$$
D_{\mathbf a}=(\mu/q)^k D_{\mathbf0}(Y_0)
    \prod_{i<j:\,(a_i,a_j)\ne(0,0)} T_{a_i,a_j}(v_j-v_i).       \tag{4}
$$


In fact a fixed nonzero slot does not enter the central bra. By sa7 (5.4) its Laurent bound in $e^{iv}$ is $n-2$ in each direction and the powers have that parity. Between two identical fixed spins the polynomial vanishes at difference $2\lambda$ or $3\lambda$, since neither the splitter nor the cup has that output. Between a fixed sign and a zero it vanishes at difference $3\lambda$. For the latter, move the slots adjacent using exchanges within classes. An incoming cup would force the first central sign positive or the last negative, excluded by central support. Such movements for either test never exchange the prescribed pair itself and use only generic other arguments. These zeros give exactly the $n-2=2(k-1)+|Y_0|$ displayed sine factors per fixed slot, leaving a scalar independent of the fixed angles. To determine it, impose $v_1=v_n+3\lambda$ at the cyclic junction. The two exterior spins then have coefficient $q^{-1}$ on their cup in the original slot order. The Pfaffian multiplier is $\mu\prod_{1<j<n} p_5(v_j-v_n)p_6(v_j-v_n)$. The removed $T$-factors give the same spectator product: for a zero the two $S_3$ factors multiply to $p_5p_6$, and for either nonzero the incident $S_2 S_3$ gives that product. This proves (4).

Induct on $n$ for (3). For a noncentral word reduce to sorted increasing order by simultaneous unequal exchanges, which preserve the overlap and both contracted coordinates exactly. For the lower numerator sort in decreasing order, or use (4) with labels negated, angles negated, constant conjugation and class order reversed. Equal nonzero signs contribute $p_2p_3p_5p_6$ in the product of the two coordinates. Each zero against a nonzero gives $p_3^2$, and each opposite-sign pair gives one. In $\Delta_{\mathbf a}$ the sorted upper diagonal component is one. The lower diagonal components contribute exactly the interchange factors from §2 for unequal pairs, at argument $w=v_j-v_i$:

$$
C(w)=-p_0p_3/(p_6p_5),\qquad E(w)=p_1p_0/(p_6p_5),
$$

for a zero against a nonzero, and for opposite signs, respectively. Their division gives precisely the remaining entries of $g_0$. The fixed prefactors give $\mu^{2k}$ and the zero block follows by induction. Finally, adding the left side over all words gives $P(Y)^2$ by completeness, inversion of $P$, and planar loop cancellation on $\Psi(Y)^\top\Psi(-Y)$. The right side sums to this same quantity by sa7 (5.5) on one block, or hybrid.md with no folded sites. Thus (3) follows also for the central word. All coefficients in (3) are now nonzero at generic angles.


## 4. Folded amplitudes in the new basis

We prove the stronger projection identities

$$
\frac{P_{XY} L_{\mathbf a}(Y) U_i(X;Y)}
              {D_{\mathbf a}(Y)}
       = F_X^i(\mathbf a;Y),\qquad i=0,2 .                    \tag{5}
$$

Induct on $m+n$, proving the noncentral cases first at each size. Symmetry allows sorted increasing labels. At each fixed nonzero slot the same degree argument as in §3 gives the same sine divisors, since the folded bra is independent of the slot. The Laurent bound before division in $e^{iv}$ is $2m+n-2$. Thus by (4) the left side in $w=e^{2iv}$ is Laurent of degrees between $\pm m$. The right side has this bound directly.

**Freezing tests.** Move one minus label to first place and one folded pair to last place within $X$. Write $r$ for the angle of that pair, $u=v_1$, and set $u=b-r$. The two adjacent slots $-r,u$ now reduce to a cup. Write $X'$ for the shortened list and $Y'=(r,v_2,\ldots,v_n)$. The remaining unpaired slot has sign minus. Contracting the cup with the last $K_0$ and this prescribed sign gives $k_r$. In the $P_2$ expression, a mixed term with the last site using $K_-$ cannot contract. The diagonal $M$ term gives $k_r l_r$, where

$$
l_r=2c_r-\mu d\sin(2r-\lambda)
     =2(1+d)c_r-W(+,e^{2ir})/2.
$$

Thus on the spin side the vector of the two left sides in (5) becomes the smaller vector with component 2 augmented by $l_r$ times component 0, times

$$
k_r\,\mu \prod_{t\in V(X';Y')} C(t)
       \frac{D_{\mathbf a}(Y')}{D_{\mathbf a}(Y)},
 \qquad C(t)=p_5(t+r)p_6(t+r).
$$

Here the scalar product is exactly the $3\lambda$ Pfaffian reduction.

In the gas only $h=+1$ at $r$ survives, since $g_{c,-h,-}(b)$ vanishes otherwise. To verify the multiplier write $g_{a,e}=g_{c,a,e}$ in the following three local equalities:

$$
\begin{split}
 f_+(r)g_{+,-}(u-r)&=\mu k_r C(r),\\
 J_0(s,+;x,r)g_{s,-}(u-x)g_{-s,-}(u+x)
   &=C(x)C(-x)g_{s,-}(r-x)g_{-s,-}(r+x),\\
 g_{+,e}(v-r)g_{-,e}(v+r)
   &=C(v)T_{-,e}(v-r)/T_{-,e}(v-u).
\end{split}
$$

They follow by immediate sine substitutions in the tables. The last line supplies precisely the ratios in (4), and the new local mark equals $l_r$. Hence induction proves equality at this test. Folded sign symmetry and permutation give $2m$ generic values $v_1=b\pm r_i$. All minus slots admit the same tests. Left-right reflection (slot reversal with angles negated and signs flipped, rotating the neutral folded block back to first place) gives $v_n=-b\pm r_i$ for the plus labels. The bra $P_2$ is invariant under this reflection and the gas cross pair factors exchange under $v\mapsto-v,\ a\mapsto-a$.

Consequently for a noncentral word a possible discrepancy is a scalar independent of **all nonzero-label angles**, times the product of the Laurent polynomials

$$
w^{-m}\prod_{i=1}^{m}\prod_{\sigma=\pm1}
     (w-e^{2i(-a_j b+\sigma r_i)}),\qquad w=e^{2iv_j},
$$

over those slots. The test multiplicities are generic; all prior calculations use distinct rapidities away from unrelated poles.


**Two-slot limit.** Send $w_1=e^{2iv_1},w_n=e^{2iv_n}$ proportionally to infinity at generic ratio. Divide (5) by $(w_1w_n)^m$. The right side tends to its smaller value with the extreme slots deleted: for each $r_i,h_i$, the two cross factors at one extreme multiplied by the two at the other give $w_1w_n(1+o(1))$, since their leading charge phases cancel.

For the spin side first consider the ratio of normalized amplitudes $L_{\mathbf a}U_i/(L_{\mathbf a}\Psi(Y))$. In the numerator start from the vector with $v_1$ preceding the folded block and move it rightward across that block by exchanges to recover the desired order. It and $v_n$ are cyclic neighbors in the starting vector. Thus the two-site limit of sa7 §5.2 applies, after cyclic rotation (their small-variable convention is inverse to ours). The signed pair contributes its ordinary two-site amplitude, with the cyclic sign factor cancelling between numerator and denominator. More explicitly, on the ordinary spin basis moving a cut past a definite occupied sign reverses its cup factor from $q^{s}$ to $q^{-s}$ or conversely, regardless of its partner.

The exchanges used here have bounded matrices. With $e^{2i(v_1-t)}\to\infty$, on pulling a bra whose right slot is minus back through $B(v_1-t)$, only the term transmitting that minus to the left survives. Its factors for the other spin $+,0,-$ are respectively $-q,1,-q^{-1}$, by the braid table. Their product across every folded bra of total charge zero is one. Hence the normalized ratio has exactly the smaller limit with both extreme signs deleted. The denominator of that limit is generically nonzero by (3). Finally the Pfaffian ratio $P_{XY}/P(Y)$, divided by $(w_1w_n)^m$, tends to its smaller version, by the same two-site limit for the scalar or simply by the leading two-site Pfaffian block; the product of exponentials in the paired slots is one. This proves matching limits by induction. Since the possible discrepancy above has a nonzero leading factor in these variables, it vanishes.

**Zero word.** Pair $U_i$ against $\Psi(-Y)$ and insert the dual resolution of the identity from §2. Multiplying by $P_{XY}P(Y)$, the resulting sum by (3) is the sum of the left sides of (5) weighted by $G_{\mathbf a}$. It equals the weighted sum of the right sides by hybrid.md (2). Every noncentral term agrees already, and $G_{\mathbf0}\ne0$ generically. This proves the zero case and completes (5), including $n=0$.

## 5. Sewing

The lower contraction uses the negative unpaired angles up to shift. Its $R$-projection after normalization is $F_Z^j(-\mathbf a;-Y+\tau)=F_Z^j(\mathbf a;Y-\tau)$ by (5), spin reversal with conjugation of constants, and the two-factor cross symmetry. The central shift of its unpaired angles does not affect the bras in §2 or their vacuum coefficients $D,\widetilde D$, which depend only on differences. Applying the resolution of the identity once, (3) now gives (1).


## 6. An explicit normalization

For an individual sign insertion and inter-bank arcs the following refinement is useful. Write $Q=e^{i\lambda}$, so $q=Q^2$. Complete the definition of the factors in (4) by

$$
T_{00}(w)=\frac{S_2(w)S_3(w)}{S_1(w)},\qquad
   T_{uv}(w)=T_{vu}(-w)\quad(u>v),\qquad
   T_{\mathbf a}(Y)=\prod_{i<j}T_{a_i,a_j}(v_j-v_i).
$$

Then, for **every** neutral label word,

$$
D_{\mathbf a}(Y)=(\mu/q)^k T_{\mathbf a}(Y).           \tag{6}
$$

To see this it suffices to find $D_{\mathbf0}$, by the exact pulling back on sorting unequal classes.

Let $w=v_{j+1}-v_j$. With all other slots vacant, $L_{\mathbf0}$ on a $-+$ pair has coefficient $q\sin(2\lambda)/\sin(\lambda-w)$. Indeed apply orthogonality to the lower word with labels $-+$ at these two sites and zero elsewhere. Its overlap can see only these two terms of $L_{\mathbf0}$ by dominance. Pulling that lower word from its adjacent exchange $+-$ uses $B(w)$ with only the $+-$ component allowed from that word if the other slots are vacant. The ratio follows. Thus the scalar gained on exchanging these angles in $D_{\mathbf0}$, by the vacant coefficient of the pulled back bra, is

$$
1-\frac{\sin^2(2\lambda)\sin w}
           {\sin(\lambda+w)\sin(2\lambda-w)\sin(3\lambda-w)}
       =\frac{T_{00}(-w)}{T_{00}(w)} .
$$


Consequently $H(Y)=D_{\mathbf0}(Y)/T_{\mathbf0}(Y)$ is symmetric. It is also invariant under $Y\mapsto-Y$ by reflection followed by reversal. By (3) and $\widetilde D_{\mathbf0}(Y)=\overline{D_{\mathbf0}(-Y)}$ on real angles, $|H(Y)|=1$ generically on the real locus.

In the Laurent variables $e^{iv_j}$, all potential poles of $H$ occur on real-difference hyperplanes $v_j-v_i\in\lambda\mathbb Z$. Indeed the noncentral bras involve only the braid denominators and bra poles at smaller sizes, and the triangular solves in §2 divide by products of the interchange entries. The centered vacuum times disk coordinates are Laurent by sa7. Each possible denominator factor has a Zariski-dense real locus, so the modulus bound excludes poles. Hence $H$ is Laurent, and $H$ times its reflected conjugate Laurent polynomial (conjugate the coefficients and invert the variables) is one. A Laurent unit is a monomial. Symmetry and common-shift invariance make it a constant.

The constant is one by sending $e^{iv_n}$ to infinity. Here are details about the bras in this step. They stay bounded by induction: all crossing matrices stay bounded and all the diagonal interchange entries involving that slot have nonzero limits, so the triangular solves remain bounded. On a vacancy at that slot the zero bra tends to the smaller zero bra. To see it, pair against each lower noncentral word ending in a zero label. In such a word, sort the first $n-1$ positions first, then move the final zero across the block of minus labels. The bra in the sorted central slots restricts to the smaller one by induction. On the vacancy input the final exchanges transmit that vacancy in the limit with coefficient one, and cannot produce a vacant input from nonvacant central data in that limit. Thus the restrictions must annihilate all opposite noncentral bras of the smaller size and retain vacancy one. The reflected argument works for either choice of upper and lower. Now $\Psi$ undergoes vacant deletion, while $P(Y)/P(Y')$ and $\prod_{j<n}T_{00}(v_n-v_j)$ have the same leading factor $e^{i(n-1)v_n-i\sum_{j<n}v_j}$. This proves (6).


## 7. A single bank source and the cross-slit observable

The same construction of $L_{\mathbf a},R_{\mathbf a}$ works when the total charge is one: sort the labels with $k$ minuses and $k+1$ pluses, using the neutral zero bras of §2 on the zero slots. The triangular and exchange proofs are unchanged. Write $p$ for the number of zero labels and

$$
\Theta_{\mathbf a}(Y)=(\mu/q)^{k+1}Q^{-3k-p}
           e^{i\sum a_jv_j}T_{\mathbf a}(Y).
$$

Extend the gas $F_X^0$ to such lists using the identical displayed formula of §1, and define $F_X^\chi$ by additionally inserting

$$
\prod_{l=1}^{m}\chi_{h_l}(r_l),\qquad
       \chi_h(r)=Q^{2+h^2}e^{-2ihr}.
$$

For $a_j=c\in\{0,1\}$ put

$$
\pi_j=\mu^{1-c}Q^{1-c+3k+p}e^{i(v_j-\sum a_l v_l)}
        \prod_{l\ne j} R_{a_l,c}(v_j-v_l),\quad
 R_{-,c}(w)=S_{c+2}(w),\quad
 R_{0,c}(w)=S_{c+1}(w)/S_c(w),\quad
 R_{+,c}(w)=1/S_{c-1}(w).
$$

The $R_{u,c}$ are scalar factors, unrelated to the lower bras $R_{\mathbf a}$. Set

$$
\mathcal B_X(\mathbf a;Y)
      =F_X^\chi(\mathbf a;Y)
        -\sum_{j:\,a_j\ge0}\pi_j F_X^0(\mathbf a-\mathbf e_j;Y).
$$

The $\pi_j$ sum to one, but need not be positive. Let $P_-(X)$ be the sum of tensor products with exactly one $K_-$ and all remaining $K_0$'s; define $U_-$ accordingly. The charged projection identity is

$$
P_{XY}L_{\mathbf a}(Y)U_-(X;Y)
   =\frac{1+q^{-1}}{i d}\,\Theta_{\mathbf a}(Y)\,
            \mathcal B_X(\mathbf a;Y).                         \tag{7}
$$

It leads to a second sewn sum,

$$
\boxed{\quad
 P_{XY}P_{Z,-Y+\tau}\,i\, U_-(X;Y)^\top U_-(Z;-Y+\tau)
 =\frac{e^{i\tau}}{\mu}\sum_{\mathbf a:\,\sum a_j=1}G_{\mathbf a}(Y)
 \mathcal B_X(\mathbf a;Y)\,\overline{\mathcal B_Z(\mathbf a;Y-\tau)} .
 \quad}                                                        \tag{8}
$$

The bar means conjugation on the real locus followed by continuation. In particular signs of imaginary exponents in the explicit formulas are reversed. At homogeneity the normalized left side (without the two Pfaffians) is the total positive single-arc weight from one bank to the other, since an upper minus and a lower minus give $q^{-2}=-i$. For a straight slit in a cylinder this gives all arcs between opposite sides of the slit.

### Proof of (7)

Insert one extra unpaired angle $t$ immediately after the folded block, and set

$$
A_X=\lim_{e^{it}\to\infty} e^{it}
   (\langle-|\otimes L_{\mathbf a}) U_0(X;t,Y).
$$

The bra on the unpaired list is exactly $L_{(-,\mathbf a)}$. Consequently (5) and (6) give

$$
P_{XY} A_X =\Theta_{\mathbf a}F_X^\chi.       \tag{9}
$$

Indeed $P(V(X;t,Y))/P_{XY}$ has leading factor
$e^{i(2m+n)t-i\sum v_j}$, each incident folded cross factor gives $e^{2it}\chi_h(r)$, and $S_j(v-t)$ has leading factor $-iQ^j e^{it-iv}$. Only $k$ minuses and $p$ zeros contribute growing factors of $T$ against the new minus.

Define the operator on unpaired spin columns

$$
E_Y=\sum_{j=1}^n e^{iv_j}
     (Q^{-3}|+\rangle\langle0|+|0\rangle\langle-|)_j
          \prod_{l>j} K_l,\qquad K|s\rangle=(-q)^s |s\rangle.
$$

It intertwines all adjacent exchanges. This follows by the two-slot identity $B(v-w)E_{v,w}=E_{w,v}B(v-w)$, directly from the braid entries. It also follows from comparing the following expansion on either side of one braid by Yang–Baxter. Pull the test $L_{\mathbf a},-$ through the braid moving the extra site from the start to the end of $Y$:

$$
(\!L_{\mathbf a}\otimes\langle-|\!) B_{\text{move}}
 =-q(\langle-|\otimes L_{\mathbf a})
       +i d e^{-it}(\langle0|\otimes L_{\mathbf a}E_Y)+O(e^{-2it}).
$$

This is the single-slot expansion used at leading order in §4. Its two new entries, on an incoming extra vacancy, have leading coefficients $i d e^{-it+iv_j}$ times $Q^{-3}$ and $1$, respectively. The other vacancy crossings transmit with coefficient one to leading order. Thus if $B_X$ denotes the limit in (9)'s definition of $A_X$ but with the extra slot placed last and the test in matching order, then

$$
B_X=-q A_X+i d L_{\mathbf a} E_Y U_0(X;Y).
$$

On instead moving the extra site across $X$ from the start, the paired boundary expansion (2) of ../positivity/qcross.md gives

$$
A_X=q^{-2}B_X+i d L_{\mathbf a}U_-(X;Y).
$$

The $q^{-2}$ simply moves the cyclic cut past that minus. Both expansions use the vacant deletion limit in the first correction. Eliminating $B_X$ gives

$$
L_{\mathbf a}U_-=\frac{1+q^{-1}}{i d}\, A_X
                     -q^{-2}L_{\mathbf a}E_Y U_0.               \tag{10}
$$


Expand $L_{\mathbf a} E_Y=\sum_{\mathbf b} t_{\mathbf a\mathbf b} L_{\mathbf b}$ in neutral bras. A nonzero coefficient requires $b_j\le a_j$ at every slot. Indeed if this failed, move that slot first by exchange covariance. The raising operator cannot decrease the partial sum at any break, so the support inequalities give zero against $R_{\mathbf b}$. Thus $\mathbf b=\mathbf a-\mathbf e_j$. Move the chosen slot last by first retaining the order among all other slots. For these permuted lists orthogonality and triangularity give

$$
t_{\mathbf a\mathbf b}=e^{iv_j}Q^{-3c}
            \frac{(L_{\mathbf a})_{\mathbf a}}{(L_{\mathbf b})_{\mathbf b}}.
$$

Indeed a raising at any earlier position would force an incompatible prefix value, so only the two diagonal components contribute, with no trailing $K$.

The product $t_{\mathbf a\mathbf b}D_{\mathbf b}/\Theta_{\mathbf a}$ is invariant under the simultaneous permutation of labels and angles: the bra factor of $L_{\mathbf b}$ cancels, and that of $L_{\mathbf a}$ also multiplies the extra-slot vacuum in (9). Hence one can evaluate it in this last-slot order. Substituting (6) and the interchange entries in §3 gives

$$
\frac{i d\,q^{-2}}{1+q^{-1}}\,
 \frac{t_{\mathbf a\mathbf b}D_{\mathbf b}}{\Theta_{\mathbf a}}=\pi_j .
$$

For explicit verification the constant outside the ratio is $\mu Q$; a preceding slot with label $u$ contributes $T_{u,c-1}(w)/T_{u,c}(w)$ times the ratio of the two diagonal crossing factors, $w=v_j-v_l$. For the numerator that crossing factor is one if $u\le c$, and otherwise $C(-w)$ or $E(-w)$ of §3 according as one or neither sign is zero. Use $c-1$ for the denominator. The resulting three values are precisely $R_{-,c},R_{0,c},R_{+,c}$ above. Equations (5), (9), (10) now give (7). Setting $X$ empty proves $\sum_j\pi_j=1$.

### Proof of (8)

By spin reversal with conjugation, the lower projection $R_{\mathbf a}(Y)U_-(Z;-Y+\tau)$ equals the conjugate of the upper projection with labels $-\mathbf a$ and a single plus source at angles $-Y+\tau$. Reflect the latter disk, reversing the lists, flipping signs and negating angles. Moving the reflected folded block, of total spin minus one, from the end back to the start multiplies by $q^{-2}$. Thus the original lower projection is $q^{-2}$ times the conjugate of the right side of (7) divided by the lower Pfaffian, with the appropriate lists $\mathbf a^\mathrm{rev}, (Y-\tau)^\mathrm{rev}$ (the same factor after conjugating the inverse cut change). The gas $\mathcal B$ is unaffected by simultaneous permutation of its labeled unpaired angles. As in (3),

$$
\frac{\Theta_{\mathbf a}(Y)
 \overline{\Theta_{\mathbf a^\mathrm{rev}}((Y-\tau)^\mathrm{rev})}}
      {\Delta_{\mathbf a}}
   = e^{i\tau}\mu G_{\mathbf a}(Y).
$$

Here the extra $\mu$ accounts for $2k+1$ nonzero labels against the power $2k+2$ in the two $\Theta$'s. Now use $i q^{-2}=1$ and $|(1+q^{-1})/(i d)|^2=\mu^{-2}$ in the resolution of the identity on this sector. This proves (8).

## 8. Prescribed terminal packs at the ends of the slit

For $h$ extra upper unpaired marks just before the seam, write $U=(u_1,\ldots,u_h)$, and let $V=(v'_1,\ldots,v'_h)$ be additional lower marks just after the seam. Use the ordered upper vector with angles $(X,U,Y)$ and lower vector with $(Z,-Y+\tau,V)$, with $X,Z$ abbreviating paired slots. Impose $P_0$ on each folded block and spin minus on every extra mark, and contract identically on the seam $Y$. Denote this normalized scalar by $H_h$. At homogeneity and matching bank lengths it counts $h$ disjoint inter-bank arcs between consecutive marks at opposite tips. Same-bank connections are impossible by sign and each through arc contributes net factor one, since its upper sign comes before the glued slots and lower sign after them. In particular $h=1$ gives the two specified tip-adjacent ports of opposite banks.

Write $Q_*(W)=\prod_{i<j}T_{++}(w_j-w_i)$ and $R^*_a(w)=T_{-,a}(w)$. Put $a_-=(-1,\ldots,-1)$ of length $h$. The formula is

$$
\begin{split}
 P_{X,(U,Y)} P_{Z,(-Y+\tau,V)} H_h
   ={}&\mu^h Q_*(U)Q_*(V)\sum_{\mathbf a:\sum a_j=h} G_{\mathbf a}(Y)\\
   &{}\cdot\prod_{j,l}R^*_{a_j}(v_j-u_l)\,R^*_{a_j}(v_j-\tau+v'_l)\\
   &{}\cdot F_X^0((a_-,\mathbf a);(U,Y))\,
            F_Z^0((\mathbf a,a_-);(Y-\tau,-V)).
\end{split}                                                     \tag{11}
$$

Indeed $L_{(a_-,\mathbf a)}$ factors as the prescribed minus test followed by the charge-$h$ version of $L_{\mathbf a}$ from §2. Likewise $R_{(\mathbf a,a_-)}$ has all the terminal minuses already last. Resolving the seam in those dual bases, (5) on each side and (6) give the displayed factors, since the ratio of mutual $Y$-products to $\Delta_{\mathbf a}$ is again the one in (3). The power $\mu^h$ accounts for $h$ extra nonzeros on each side relative to the normalization of $G$. For $h=0$ this is the unmarked identity in (1). The same proof allows either tip test to be paired against any other explicit projection on the same charge sector, for example the whole opposite-bank source via (7) when $h=1$.


## 9. Saturation and sparse insertions at a boundary

Here is a general way of using the basis at a prescribed local boundary feature, including changes in the vacancies or inserted extra marks. It works in any total charge. Continue the sorting rule §2 with the actual numbers of minus and plus signs at each end, which need no longer match. All the support and biorthogonality statements hold within each sector by exactly the same proofs.

First divide each bra by its own diagonal coefficient and denote the results by $L^0,R^0$; these are still dual. Cut the list of slots into any number of consecutive intervals. Restrict a bra to the subspace in which the sum of the spins in each interval equals the sum of its labels there. Then

$$
L^0_{\mathbf a}\big|_{\rm restricted}
        =\bigotimes_I L^0_{\mathbf a_I}(Y_I),\qquad
    R^0_{\mathbf a}\big|_{\rm restricted}
        =\bigotimes_I R^0_{\mathbf a_I}(Y_I).                    \tag{12}
$$

Indeed expand the restricted left side in the tensor basis on the right, pairing against the opposite family. In any interval $I$ with different labels $\mathbf b_I$ in the expansion, there is some $j\in I$ with $b_j>a_j$. Simultaneously move that slot first within its interval. The exchanges preserve the interval charges and the pairing up to nonzero factors by covariance. The preceding partial sum is fixed by the restriction. Consequently the upper and lower bounds on the partial sum just after this slot are incompatible. This leaves only the claimed label, with coefficient one by the diagonal normalization. Reverse the inequalities for the other identity.

For permutation-invariant formulas take the following dual normalization instead:

$$
{\cal A}_{\mathbf a}=(\mu/q)^{\|\mathbf a\|_1/2}
             \prod_{i<j} f(a_i,a_j;v_j-v_i),\qquad
 \widehat L_{\mathbf a}=L^0_{\mathbf a}/{\cal A}_{\mathbf a},
 \qquad
 \widehat R_{\mathbf a}={\cal A}_{\mathbf a}R^0_{\mathbf a},
$$

where $f(u,v;w)=T_{uv}(w)/c(u,v;w)$, with $c=1$ if $u\le v$, and $C(-w)$ or $E(-w)$ as in §3 if $u>v$, according as one or neither spin is zero. Use a fixed square root for odd charge. On the neutral sector ${\cal A}=D/(L)_{\mathbf a}$ by (6) and §2. Thus $\widehat L=L/D,\ \widehat R=D R/\Delta$, making simultaneous permutation covariance exact, with no scalar. This holds also on the other sectors: append the requisite number of identical nonzero signs to reach charge zero. The scalar in the covariance of $L$ itself is unchanged, as the central zero list is unchanged, and the ratio of $D$-products under the swap is likewise unchanged. Duality gives the same conclusion for $\widehat R$.

Let $W$ be any column of spin sum $s$ on a new prefix $X$ of $m$ unpaired slots. Write $\sigma(\mathbf d)$ for the signed sum of a label. Consider the coefficient

$$
M(\mathbf d,\mathbf a;\mathbf b)=
   \widehat R_{(\mathbf d,\mathbf a)}(X,Y)
       (W\otimes\widehat L_{\mathbf b}(Y)^\top).
$$

The following conditions are necessary:

$$
a_j\ge b_j\quad(\text{all }j),\qquad
      \sum_j(a_j-b_j)=s-\sigma(\mathbf d).
$$

Indeed move any tested slot last, now using the reversed inequalities on suffix sums, and use conservation of total spin. Place the changed slots $I$ first among $Y$, followed by the unchanged slots $J$. The common sum on $J$ is forced by the suffix inequalities. Thus (12) gives

$$
M(\mathbf d,\mathbf a;\mathbf b)=
   M(\mathbf d,\mathbf a_I;\mathbf b_I)
 \prod_{l\in J}
  \left[\prod_{i=1}^m f(d_i,a_l;v_l-x_i)
     \prod_{j\in I}
        \frac{f(a_j,a_l;v_l-v_j)}{f(b_j,a_l;v_l-v_j)}\right].    \tag{13}
$$

Here the small $M$ is evaluated using just $X,Y_I$ with the same $W$. The total number of slots in that calculation is at most $m+s-\sigma(\mathbf d)\le3m$. A suffix insertion reverses the inequality and the order of the cross factors in (13). Interchanging $L,R$ also reverses the inequality and reciprocates the factors. Products of such steps give a sparse transfer rule for arbitrary interval partitions. This is a finite reduction; at coinciding angles or fusion values cancellations between many terms may still require evaluation of confluent limits.
