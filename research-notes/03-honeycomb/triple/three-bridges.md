# Three neighboring bridges and two neighboring pairs

Working proof. We use sa10 = OpenAI, *Critical strip-crossing mass on the honeycomb lattice*, and sa11 = OpenAI, *Uniform marked-polygon estimates and sharp finite bridge moments*. The finite double row and closure facts used below are set out in [the companion note](closure.md). We have not checked every imported result from these sources. No claim is made here of convergence to a conformal curve.

## Claim

In the infinite strip of sa10 with a list of mixed honeycomb rows or parameters sufficiently near them (elsewhere read all expressions as rational continuations), let

$$
G_3=\sum_{i<j<k} Z(0i,1j,2k),\qquad
 D_{22}=\sum_i Z(0i,1(i+1)).
$$

Here the first site in each pair is a bottom port and the second a top port, both lists in increasing horizontal order. The three bottom ports or two bottom ports are consecutive. The paths in each system are disjoint, with local rhombus weights including two-arc tiles as in sa10. At the homogeneous triangular parameters they are ordinary vertex-disjoint self-avoiding paths, with product weight $\rho^{\sum L_j}$. Then, as a rational identity and in particular at the honeycomb parameters,

$$
G_3=D_{22}.                       \tag{1}
$$

The proof first establishes a bound on poles for states with free terminals. It then uses polynomial interpolation. In particular **(1) only asserts equality of the sums**. A [separate proof](three-id.md) gives a stronger, pointwise version. The adjacent-pairs bound of sa7, Proposition 8.1 would give $G_3\le C N^{-3}$ at homogeneous strip height $N$.

### Conventions

Let $\lambda=\pi/8,\ b=3\lambda,\ C=\cos\lambda,\ c=\cos b,\ \gamma=b/2,\ \eta=2c,\ d=\cos(2\lambda)$. Use $u_i$ for the angle parameter in sa10, $a_i=\cos(2u_i-b)$, and $p_N=p_N(a_1,\ldots,a_N)$ for its (18). To use the matrices of sa11 turn their figure clockwise so the terminal right boundary becomes the bottom, left becomes top and the old south sites form the west incoming cut. The site argument at $t=\gamma$ is $x_i=b-u_i=\gamma+\xi_i$. The through-boundary orientation of interest has arrows from bottom to top. It gives unit net phase for each completed through path, as in sa11 §2.3. We use $e^{ix_i}$ as independent Laurent variables. Reversing the direction of the sweep replaces $u_i$ by $b-u_i$.

Take $H_j$ on a west half-strip to be the sum of diagrams with exactly $j$ free top terminals and a hard vacant bottom boundary. The cut states are in $L_N^j$, with each terminal strand reaching the cut and unrelated pairs allowed there. Put $H_0=P_N$, with empty coordinate 1. In a finite width strip each of these objects is rational by the usual stationary equations. Write $A$ for an ordinary column with top and bottom vacant, $B$ for the column adding one top terminal with bottom vacant. Then

$$
H_j=(I-A_j)^{-1}B H_{j-1} \quad(j\ge1)
$$

where the subscript restricts to that strand sector. Convergence and regularity near the mixed lists used by sa10 follow by their Lemma 2.3 proof, unchanged for a positive number of strands since **at least one component must span** in every nonzero term. In particular repeated geometric series are justified on an open set. Identities extend rationally.


## 1. Excluding joint eigenvectors

Use the double-row family of sa11 §2 with the top boundary free as in the companion note and bottom vacant. Denote it by $\mathcal T_e(t)$ where $e$ counts top terminals. The family at $e=0$ is called $\mathcal T(t)$. For generic parameters,

$$
\mathcal T_e(t)\sum_{j=0}^N e^j H_j
                      =\sum_{j=0}^N e^j H_j .                 \tag{2}
$$

Indeed the transfer at $\gamma$ is two ordinary columns with the top source variable. The normalized stationary solution is unique in the triangular system graded by the number of strands. By commutation the image under every member is another stationary solution with the same empty coordinate, since with no sources the vacuum weight of the empty output is one. This argument also follows from the common spin line of sa11 and triangular grading. With the free boundary at the output, each $H_j$ is identified with the negative-strand spin image times $q^{-j}$, $q=e^{2i\lambda}$. Indeed each new terminal is the second site of a cup whose first site carries a minus, and planar propagation preserves this phase by the snake identities. Equivalently one may reflect the strip in its horizontal midline to place the free boundary at the input, using the positive-strand calculation of the companion note throughout §§1–2. The reflection reverses the order and replaces each angle by its complementary angle, preserving the denominator and degree claims.

We give details of the exclusion used in (2). Freeze all $x_i=0$ except one arbitrary $x_r$, possibly with $e^{ix_r}=0$ or $\infty$, where we take limits of the matrices. For each such choice there exists a regular $t$ for which $\mathcal T(t)$ has no eigenvalue 1 on total charge $j$ or $-j$ for $j\ge4$. At the two Laurent extremes of the exceptional site the same holds for $j\ge2$, and also for $j=1$ if the exceptional site's spin is constrained to be vacant.

To prove this choose $t=\gamma+v$, $v$ small and nonzero. The two rows of ordinary matrices are $R(x_i-v)$ and $R(x_i+v)$ in propagation order. On the flat sites these are $P+O(v)$ with $P$ the permutation. At the exceptional site both are bounded by $O(|v|^{-1})$ even at a pole because the zeros of the two sine denominator factors are disjoint. At a Laurent extreme the entries are bounded, and they preserve the occupied/vacant status of the exceptional spin. Each nonempty boundary U-turn costs $O(|v|)$.

In $m$ successive double rows orient spin signs so the total entering charge is $j$. Let $K$ be the number of nonempty U-turns at the two boundaries together. Across each pair of rows the horizontal endpoint spins at each boundary sum to zero. At each internal vertical cut the sum of the horizontal spins passing through that cut over all $2m$ rows is $O(N)$ by conservation on one side of it. The sum of the charges of the successive vertical input lists is at least $2mj-K$, by accounting for the one intermediate list per pair of rows. The exceptional site's contribution is at most $2m$. On a flat site a term for which the horizontal output spin differs from the vertical input spin costs $O(|v|)$. Each such discrepancy changes the sum by at most 2. Hence their number is at least

$$
m(j-1)-K/2-O(N^2).
$$

For a vacant exceptional site one uses $mj$ in place of $m(j-1)$. Including the U-turn factors and the worst two poles per row pair gives at least $m(j-3)-O(N^2)$ powers of $|v|$. At the Laurent extremes this improves to $m(j-1)-O(N^2)$, or $mj-O(N^2)$ in the vacant case. The number of terms and the remaining coefficients are bounded by $C_{N,x_r}^m$ independent of small $v$. Taking the $m$-th root and then $v\to0$ proves the stated spectral exclusion. The argument works with either spin sign.

For charge 3 use also the braid limit of the companion note. There is no common fixed vector of the entire zero-source family in the three-strand module at any finite list of nonzero Laurent variables. Indeed its limit as $\Im t\to+\infty$ acts by a scalar different from 1 there.


## 2. Denominators of the free-terminal states

We claim that

$$
p_N H_0,\quad p_N H_1,\quad p_N^2 H_2,\quad p_N^2 H_3                 \tag{3}
$$

are Laurent polynomials. The first is Lemma 3.2 of sa10. The second follows from their source limit (31), with powers of any $e^{ix_r}$ bounded by $2N$ in absolute value.

For the third consider the vacuum $P_{N+1}$ obtained by adjoining a row above the entire old strip. Take the vacant component of its new slot, and use $s=1-(a-c)/(a+C)$, with $a$ the extra row parameter. At $s=0$,

$$
\partial_s (P_{N+1})_{\rm vacant}
                           =\eta\,d_2 H_2 .                    \tag{4}
$$

Here $d_2$ is ordinary closure of the two strands. Every added horizontal excursion joining two old top ports at gap $\ell\ge1$ contributes $\eta s(1-s)^\ell$ by sa10 (6). The linear term counts one such pair, making the closure. A pair already joined on the old side would close a loop, which carries zero. To justify differentiation at fixed width, use the stationary equations for the enlarged strip with the two turn weights of order $\sqrt{s}$. Their product is $\eta s(1-s)$. At zero the added occupied sector propagates by the old one-strand transfer and the vacant sector by the old vacuum transfer. Both transient blocks are strictly contracting in spectral radius near a homogeneous physical list. Thus even the absolute excursion expansion with turn magnitudes sufficiently small and $|1-s|$ near one converges, including its finite derivatives in the turn variables and horizontal weight. This proves (4) and hence its rational continuation. On the other hand both numerator and denominator of that vacant component have degree at most $N$ in $a$; the denominator has leading coefficient $p_N$ by sa10 Lemma 3.1. Thus $p_N^2 d_2H_2$ is Laurent polynomial.

Suppose a nonconstant irreducible nonmonomial denominator remains in $p_N^2 H_2$. At generic points of its zero set in the complex torus, the nonzero leading polar vector lies in $\ker d_2$. By (2) it is fixed by $\mathcal T(t)$ for every regular $t$, since the lower vectors after multiplication by $p_N^2$ have no poles. The companion note gives $\ker d_2=\operatorname{im}d_4$, equivariantly with respect to $\mathcal T(t)$. Therefore 1 must be an eigenvalue on the **four**-strand space for every regular $t$, since the action on the image is a quotient. This implication also covers nonsemisimple operators. If there are fewer than four sites the kernel is zero already.

Choose $r$ on which the denominator actually depends, with at least two powers after Laurent units are removed. A point of the projective closure of this divisor has every $x_i=0$ for $i\ne r$, leaving the remaining Laurent variable anywhere on the Riemann sphere. Indeed approximate those flat values by generic lists. The polynomial in the remaining variable then has a finite nonzero root, and a subsequence of such roots has a projective limit. The regular, generic subset of the irreducible divisor can be used in taking this limit, since it is dense there. At the limit point choose $t$ by §1 so that the matrices are regular and 1 is absent on the four-strand sector. This contradicts continuity of the characteristic polynomial along the approximating sequence. Equivalently, one can take the identity for the determinant for each fixed $t$ first at a generic divisor point and then extend it to any limit where the matrix is regular. This proves the third part of (3).

For $p_N^2 H_3$ the leading polar vector would be fixed on the three-strand module, again by (2). The braid limit excludes it. This proves (3). The reversed cut states satisfy the same conclusions by reflection.


At either Laurent extreme of one variable we further claim, for generic fixed other variables,

$$
H_0=O(1),\qquad H_j=O(|a_r|^{1/2})\quad(1\le j\le3).          \tag{5}
$$

The bound for $H_0$ follows from sa10 and the monic leading coefficient property of $p_N$. Initially its one-source estimate only gives $H_1=O(|a_r|)$. The coefficient of this leading power is supported on states with slot $r$ vacant, by the change of occupancy sign under $x_r\mapsto x_r+\pi$. In (2) the source and ordinary matrices stay bounded at either extreme for regular $t$, and the leading coefficient would thus be fixed in the charge-one sector with that vacancy. By §1 this is impossible at flat values of the other variables, and so is impossible generically by the nonzero determinant for one fixed $t$ at those flat values. A rational Laurent expansion now gives the improved exponent $1/2$. The same argument applies successively to $H_2,H_3$ without the vacancy restriction: a higher growth order would force a fixed vector in the corresponding sector.

## 3. Scalar interpolation

The scalar quantities $G_3,D_{22}$ are symmetric in the rows, by moving an exchange box through the strip as in sa10 (12)–(17). Both have the reductions below.
* At $a_i=c$ delete the flat row. The deterministic shift of all top indices leaves both sums unchanged.
* When $u_{i+1}=u_i+2\lambda$, merge into $u_i+\lambda$. When $u_{i+1}=u_i+3\lambda$, delete both.

For example, on the incoming cut of each forced column a splitter $S_s$ is inserted at a reduction. It passes through the column with the same boundary occupancies. The projection of the opposite incoming half under the transposed splitter is the reduced state. All these assertions hold for any fixed assignment of finitely many top and bottom terminals, by uniqueness of the stationary vacua on the two sides. In the two half-strip sectors used for free top terminals one can pass through each column of the convergent geometric series before continuing rationally. For a required adjacent top pair lying entirely beyond the forced bottom columns use the geometric series for an adjacent pair followed by an arbitrary vacant gap. The mixed-parameter open sets justifying specialization are as in sa10, taking the two affected $u$'s near $0,s\lambda$. These arguments do not require the splitter to be isometric.

The sign change under shifting an angle by $\pi$ cancels between consecutive columns. For $G_3$ the top free-boundary reflection in the companion note gives invariance under changing the top $u_i$ to $b-u_i$. Use row symmetry to do this separately to any row. This gives rationality in the cosines $a_i$. For $D_{22}$ a convenient proof is the formula

$$
D_{22}=\eta^{-1}\left.\partial_\tau h_{01}(X,y)\right|_{\tau=0},\qquad
                   \tau=(a(y)-c)/(a(y)+C),                              \tag{6}
$$

where $h_{01}$ is the same-wall mass between the adjacent fixed bottom ports in a strip with one extra row $y$ on top. An excursion in the extra row of gap $l$ has weight $\eta(1-\tau)\tau^l$, so the linear term comes from one adjacent pair. The fixed-width derivative about a flat row is justified as above. The ordinary same-wall mass is invariant under separate reflections by moving the affected row to the top with no exterior terminals. This gives the remaining assertion of rationality.


Multiply both scalars by

$$
Q_N=p_N^3\prod_i (a_i+C)^3.
$$

To evaluate $G_3$ expose the three consecutive columns containing its bottom sources. Each uses at most one factor $(a_i+C)^{-1}$ per row. On either side there are free-terminal states (3) with a total of at most three terminals. Their two denominators together require at most $p_N^3$. Hence $Q_N G_3$ is Laurent polynomial, so by the two angle symmetries it is polynomial in the $a_i$. By (5) its individual degrees are at most $3(N-1)+3+1=3N+1$, since a column stays bounded at either extremity.


For $D_{22}$ separate the positions of the top pair relative to the two forced bottom columns. When they overlap in at least one column, there are at most three consecutive forced columns and the two vacua $P_N$. When the pair lies entirely on one exterior half, tie its ends and take the coefficient

$$
\eta^{-1}\left.\partial_\tau (P_{N+1})_{\rm vacant}\right|_{\tau=0}
$$

on that half as in (6). Tying the top ends is legitimate here since an internal top-to-top connection would make a closed loop, and otherwise both ends have to reach the two bottom sources. This vacant component has denominator $p_{N+1}(X,a(y))$ and at $\tau=0$ equals $P_N$. Consequently its derivative needs only the denominator $p_N^2\prod_i(a_i+C)$, by the quotient rule and sa10 (19). Combining with the opposite vacuum and two forced columns proves that $Q_N D_{22}$ too is polynomial in the $a_i$. Its degree is at most $3N$ in each: (6) stays bounded as $a_r$ tends to infinity for generic other variables. Indeed $h_{01}$ uses two columns and the enlarged vacua, bounded uniformly for the added row in a sufficiently small neighborhood of a flat angle by the Laurent bounds and the leading coefficient $p_N(X\setminus a_r,a(y))$, generically nonzero there by (19).

Let $\Delta_N=Q_N(G_3-D_{22})$. Once equality has been proved at smaller widths, the reductions and symmetries imply divisibility by

$$
\mathcal D_N=\prod_i(a_i-c)\prod_{i<j}
   (a_i^2+a_j^2-1)(a_i^2+a_j^2+2d a_i a_j-d^2).
$$

Indeed each other argument $a_j=\cos w$ gives the four roots $\cos(w\pm4\lambda),\cos(w\pm6\lambda)$ and these are all distinct for generic remaining variables. The normalizer is not identically zero at these specializations by sa10 (19)–(21). The polynomial factors are relatively prime, or one can use the separate generic roots successively. The assertion at width zero is immediate. The divisor has individual degree $4N-3$, so the assertion follows for $N\ge5$.

For $N=1,2,3,4$ the symmetric quotient has individual degrees at most $4-N$. We checked a Cartesian grid of $5-N$ values per variable using exact arithmetic, keeping one representative of each orbit under permutations. The accompanying [script](exact3.py) uses the field generated by $2\cos\lambda$ with minimal polynomial $w^4-4w^2+2$. The grid consists of the first $5-N$ choices of $\tan(u/2)$ in $(1/4,1/3,2/7,3/8)$. All cosines are distinct and the script checks that no factor of $\mathcal D_N$ vanishes. It enumerates tile choices through a column, uses the stationary equations for its half strips and glues the finite intervening part. There are $4,6,4,1$ exact comparisons respectively. Ordinary polynomial interpolation gives the result. The supplied calculation requires Python 3 and SymPy with assertions enabled.

This completes the working proof of (1). Its inputs are finite strip identities. The use of the recent estimates to turn it into an asymptotic upper bound is a distinct step.
