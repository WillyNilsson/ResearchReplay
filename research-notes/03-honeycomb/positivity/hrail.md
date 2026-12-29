# From finite aspect to the half-plane for the homogeneous rail

Research proof under review. Inputs are ../rail.md (R),
../deformation/reflection.md (F), the formulas of sa7 used there, and
the real decay and tail estimates below. Here the rail crosses an
otherwise unmodified half-plane. No arbitrary obstacle claim is made.

Use $p=5/4,\ \alpha=3/4,\ \lambda=\pi/8,\ \nu=8/3$.
Let $P_{\infty,n}(s)$ be the ordered-arch partition in R §1 on
$2n$ consecutive ports of the upper half-plane, with $B=1-s$.
Use $P_{N,n}(s)=P_{N-n,n}(1-s)$ for its circumference $2N$
analogue, with the right side in R's notation. Then the scaling limit

$$
\mathcal H(\zeta)=\lim_{n\to\infty}P_{\infty,n}(n^{-\alpha}\zeta)
$$

exists locally uniformly on the complex plane. The target estimate is

$$
|\mathcal H(\zeta)|\le C_\epsilon(1+|\zeta|)^{-5/3},\qquad
                   |\arg\zeta|\le3\lambda-\epsilon.                 \tag{1}
$$

The two limits in this statement matter. This argument does not give
the corresponding joint finite-size estimate at arbitrarily large
$\zeta$.

## 1. Fixed aspects and the real comparison

We need only local boundedness in the scaling variable for the
half-plane. This follows from ../tracecheck/exponential-row.md (2)
by exhaustion. For any fixed underlying list use larger and larger
polygonal boxes on the supporting side with the sum of exit
probabilities uniformly bounded, and pass in the finite-degree
polynomial by dominated convergence of the coefficients. The same
argument gives

$$
|P_{\infty,n}(s)|\le C\exp(C n|s|^{4/3})\quad (|s|\text{ small}).
$$


For sufficiently small real $s=t>0$, $r=t^{-1/\alpha}$, put
$f(a)=(1+a/r)^{-p}$. We have, with uniform constants, for all
sufficiently large $N/n,\ n/r$,

$$
|P_{N,n}(t)-P_{\infty,n}(t)|\le C (r/N)^p.                       \tag{2}
$$

Indeed the half-plane partition on a list of length $a$ is at most
$C_0 f(a)$ by ../deformation/sector.md (10). Call an arch regular
if its lift from the indicated starting site ends in the given list
and has diameter less than $N/4$. For any pair in the list, the
total weight of all other choices is $O(N^{-p})$, for the plane or
the cylinder. Use the pointwise tail in ../deformation/profile.md
§3 for those on the native lift. For other lifts, each is a planar
arch with displacement of absolute value at least a constant times
$N$ times the absolute deck index. Sum the ordinary pointwise
bound. All configurations consisting only of regular arches are
identical for the two geometries, including their disjointness
condition.

Induct in $a\le2n$ to prove a bound $2C_0 f(a)$ on the cylinder.
Mark any nonregular arch. Drop disjointness constraints between the
left and right lists and between these and the marked arch, then
bound the two shorter intervals. The total is at most

$$
C(2C_0)^2 t N^{-p}\left[\sum_{b\le a} f(b)\right]^2
                 \le C'(r/N)^p
$$

since $tr^2=r^p$. This is at most $C_0 f(a)$ for $N/n$
sufficiently large. The regular terms obey the original bound, and
applying the same marking on the plane finishes (2).


It is convenient to put

$$
\zeta=2(c+C)e^{2d},\quad
  W=\nu^{-1}\log n-d,\quad
  L=\nu^{-1}\log(N/n).
$$

Here $c,C$ are the two fixed cosines in R §1. In R §3 the
actual $s=(c+C)/(\cosh(2W)+C)$ differs from
$n^{-\alpha}\zeta$ by $O(n^{-2\alpha})$ for fixed $d$.
For $L$ tending to any fixed sufficiently large number and
$4\mid N-2n$, the reflected formula has a limit
$F_L(d)$ for

$$
\Re d>d_0,\qquad |\Im d|<(3/2-\epsilon')\lambda,               \tag{3}
$$

with $\epsilon'>0$ arbitrarily small. We will verify its precise
properties in §§2–5. It is the ordinary fixed-aspect limit in F,
now with the moving source a fixed distance $L+\Re d$ from
the end in R. Congruent $N$'s with the desired limit of the ratio
can be chosen for every sequence of $n$'s.

By (2) and the compact scaling bound, every subsequential entire
limit of the half-plane polynomials must satisfy

$$
|\mathcal H(2(c+C)e^{2d})-F_L(d)|\le C e^{-10(L+d)/3}
                         \quad (d>d_0\text{ real}).                \tag{4}
$$

Here and below $\nu p=10/3$. Thus every subsequential limit
coincides on a real interval. Normality gives the asserted entire
convergence. The problem is to transfer (4)'s control of the
**limit** off the real interval. The constants for finite aspect
in R cannot directly be used uniformly in $L$.

## 2. A discrete spectrum criterion

Choose a sufficiently large, fixed real $h$ and take only
$L=(M+4)h$ for positive integers $M$. We will show that on
overlapping open charts covering (3), with uniform bounds and a
small margin by taking $\epsilon'$ smaller, one has

$$
e^{10d/3}F_{(M+4)h}(d)=
 \sum_{\lambda_*\in S} \lambda_*^M
       \sum_{j=0}^{k_*} M^j f_{\lambda_*,j}(d)+o(1),             \tag{5}
$$

where $S$ is finite and $|\lambda_*|\ge1$.
Each coefficient is holomorphic and bounded on its chart with bounds independent of location,
including for arbitrarily large $\Re d$. All bases and degrees are
independent of $d$. There is no assumption of positivity of the
reflected series.

Such an expansion is unique, even pointwise in $d$. For a finite
sum tending to zero, divide successively by the largest modulus to
the power $M$ and the largest polynomial degree at that modulus.
A sum of distinct unit-modulus exponentials tending to zero has
every coefficient zero by Cesàro projection. This also proves
agreement on overlaps, with absent entries set to zero.
By (4), for real $d$ only the constant term at base one can
survive. The identity theorem kills all other terms throughout (3),
including the terms first computed on a different substrip. The
constant coefficient agrees there with
$e^{10d/3}\mathcal H(2(c+C)e^{2d})$, again by the identity theorem.
Its boundedness proves (1).


## 3. Transfer facts

Here are details on the compactness argument we use. No assertion
about a spectrum of the original walk transfer matrices is needed.

### 3.1 Analytic tails between cells

Cut a half-line into a left cell $[0,2h)$, $M$ consecutive
ordinary cells of length $h$ numbered $1,\ldots,M$, and a right
cell $[L-2h,\infty)$ numbered $M+1$. A cell carries finitely
many particles of finitely many species and an integer incoming
charge. Neighboring charges must match after adding all particle
charges in the earlier cell. We start and end at charge zero.
Use counting measure on the integers and species, and ordinary
ordered coordinate integration for $n_i$ particles of a cell.
Isolated fixed residues in an end cell may also be used. We allow
bounded additive shifts of individual coordinates into the complex
plane, fixed by the particle species in ordinary cells.

The logarithms of far interactions will have expansions of the form

$$
b(t)=\sum_{m\ge1}e^{-m\kappa t}p_m(t),\qquad \Re t\ge h,          \tag{6}
$$

where $\kappa>0$, the polynomial degrees are bounded, and the
coefficients grow at most polynomially in $m$. A finite sum of
such families with different rates is harmless. The coordinate
argument $t$ is the distance from left to right with bounded
imaginary shifts. Signs and coefficients may depend on the pair of
species. For any particles in cells $i,j$ with $j-i\ge2$, split
the distance as

$$
\text{distance to right end of }i +(j-i-1)h
             +\text{distance from left end of }j .
$$

Then the total such log interaction between these cells has the
form

$$
\langle B_j,P^{\,j-i-2} A_i\rangle_{\rm bil}.                 \tag{7}
$$

Here and for complex analytic kernels we use bilinear coordinate
pairings. The matrix $P$ is trace class with norm less than
$1/4$. The vectors $A_i,B_i$ have norms at most
$\epsilon_h n_i$ on ordinary cells, with
$\epsilon_h=O(e^{-c h})$. On end cells allow
$\epsilon_h(n_i+1)$, to include one-body profiles located at or
beyond that end, with bounded coefficients. For left-end profiles
apply (7) for $j\ge2$, including the right cell. For right-end
profiles use $i\le M-1$, including the left cell. Handle the two
remaining cells locally.

For the construction, expand the bounded-degree polynomial in the
three pieces of the distance, separating out also powers of
$j-i-2$. Every such power of a nonnegative integer $d$ is a
linear combination of entries of $e^{dJ}$ for a fixed nilpotent
Jordan block $J$. Use blocks $e^{-m\kappa h} e^J$ and factor
the spare $e^{-m\kappa h}$ equally between the vectors. Their
series converge with the claimed bound since all powers of a
nonnegative distance times its exponential decay are uniformly
bounded. The end-cell vectors may include the corresponding
one-body source as if a fixed particle were there. A real shift of
such a source further **away** from the ordinary cells, even by an
unbounded amount, obeys the same bound.


There are also mirror interactions with argument the **sum** of
distances from zero, including half the diagonal. For pairs
involving the left cell use (7) for separated cells by replacing
the left coordinate by its negative, and handle all other terms
involving that cell locally. For the remaining pairs the log is

$$
\tfrac12\langle Z,U Z\rangle_{\rm bil},
       \qquad Z=\sum_{i=1}^{M+1}\widetilde P^{\,i-1} Z_i .        \tag{8}
$$

Indeed use the two positions
$2h+(i-1)h+x$, with $x\ge0$, and expand the polynomials of
their sum. The two fixed $2h$'s give spare decay
$e^{-4m\kappa h}$. Assign $e^{-m\kappa h}$ to each vector
and the rest to the symmetric matrix $U$, using copies of the
same blocks as for (7). Thus $\widetilde P$ satisfies the same
trace bound, each $\|Z_i\|\le\epsilon_h n_i$, and $U$ may be
taken to have Hilbert–Schmidt norm less than $1/4$. This
construction works on the elementary species before combining
into bounded-size particles.

The exponentials of (7)–(8) are implemented on two symmetric Fock
spaces with constant transitions in the middle. In the first,
when moving from $i$ to $i+1$, apply

$$
{\rm Exp}(u)\mapsto
     e^{\langle B_{i+1},u\rangle_{\rm bil}}\,{\rm Exp}(Pu+A_i),
       \qquad
 {\rm Exp}(u)=\bigoplus_{j\ge0}u^{\otimes j}/\sqrt{j!}.            \tag{9}
$$

Start and end on the vacuum. Iteration gives all (7). On the
second space use the transpose of the backwards operation
${\rm Exp}(v)\mapsto {\rm Exp}(\widetilde P v+Z_{i+1})$,
with vacuum on the right, and evaluation at the left by the
functional with value $\exp(\langle v,Uv\rangle_{\rm bil}/2)$.
This gives (8). That functional is bounded: the norm of its
degree $2j$ component is at most
$\sqrt{(2j)!}\|U\|_{\rm HS}^j/(2^j j!)$.

The tensor product of the two transitions has Hilbert–Schmidt norm
at most

$$
C\exp[C\epsilon_h^2(1+n_i^2+n_{i+1}^2)] .                      \tag{10}
$$

For (9) factor the map as a creation exponential, second
quantization of $P$, and an annihilation exponential. Split the
middle term as second quantizations of $I/2,4P,I/2$, in that
order. The middle factor is Hilbert–Schmidt by
$\prod_j(1-16s_j(P)^2)^{-1}<\infty$, using the singular values.
A creation exponential times second quantization of $I/2$ has
operator norm at most $C e^{C\|A_i\|^2}$, by the norm bound
$\sqrt{(n+k)!/n!}\|A_i\|^k/k!$ from level $n$ to level
$n+k$ and $\binom{n+k}k\le2^{n+k}$. Transpose for the
annihilation factor. The same proof applies to the second channel.
The bounds also justify holomorphic parameter changes in the
vectors by finite-rank truncation and the same estimates on
slightly expanded neighborhoods.


### 3.2 A bound on complete strings suffices

For clarity, one need not assume any individual short interaction
is a contraction. Use $Q_i$ for the incoming charge of an
ordinary cell. Suppose the remaining scalar weights consist of a
transition between adjacent cells, assigning all internal weights
to the outgoing cell of a transition, together with the final
internal weight at the right. Suppose they have nonnegative
majorants, with a common majorant on the ordinary transitions,
whose product on **every complete matching string** is at most

$$
\exp\left[
 C_h(M+1)-\sum_{i=1}^M w_i-w_0-w_{M+1}\right],\quad
  w_i=a_h(n_i^2+Q_i^2).                                        \tag{11}
$$

The end penalties are allowed to be different. They must control
(10) with room for integration, as specified below. Absorb half
of $w_i$ at each incident transition, and absorb the full end
penalties at their only transitions. Divide each transition by
$e^{C_h}$. For the resulting scaled majorants the product on
every complete string is at most one.

On an ordinary state $X$ let $g(X)$ be the supremum of the
scaled weight of any left history reaching $X$, allowing any
positive number of transitions. On states that can be reached and
also continued, $0<g(X)<\infty$, by appending one admissible
continuation. Unusable states can be discarded. The majorants
below may be chosen continuous on the open coordinate simplices,
with parameters ranging over separable sets, so these suprema
can be taken over countable dense subsets for each fixed discrete
pattern. Zeros at coincidences may equivalently be assigned by
limits. The function is measurable. Multiplying an internal
transition by $g(X)/g(X')$, the left one by $1/g(X')$, and the
right one by $g(X)$, leaves every complete weight unchanged.
By the definition of the supremum each scaled and conjugated
majorant is now at most one.

Consequently, after restoring the penalties and the $e^{C_h}$,
the ordinary transitions tensored with (9) are Hilbert–Schmidt
kernels on the cell $L^2$ space tensored with the Fock spaces.
Here we require $a_h\gg\epsilon_h^2$, satisfied below with
$a_h\ge c/(1+h)$. The Gaussian damping in $n_i,Q_i$ suffices
since a length $h$ cell carries at most $C^n h^n/n!$ measure
at count $n$, per incoming charge. The left and right vectors
obtained by integrating the end cells are uniformly bounded
provided

$$
\int e^{-w_i+C\epsilon_h^2(1+n_i^2)}\,dX_i\le C_h
                 \qquad(i=0,M+1).                             \tag{12}
$$

For an infinite right cell one small refinement is needed:
every factor involving that cell in the Fock vectors actually
uses $\widetilde n_i=\sum_{\rm particles} e^{-c x}$, where
$x\ge0$ is distance from its left edge. This follows by keeping
half the exponential in the construction of (7)–(8). Use this
count in place of $n_i$ in (10), (12) at that end. Fixed
additional particles in a residue change the count by $O(1)$.
Any extra uniform small factors saved separately from the
majorants in (11) also survive in the transition bounds.


### 3.3 Finite exponential expansions

Suppose, after the above construction, that all ordinary transitions
are a fixed compact operator $T$ plus $E_i(q)$ with

$$
q=e^{-\nu L},\qquad \|E_i(q)\|\le C_h e^{-c_h e^{\nu h i}}
$$

uniformly holomorphic on a fixed disk $|q|<q_0$.
The end vectors may depend boundedly and holomorphically on $q$
and $d$ there and on one chart of (3). Mere bounded,
measurable dependence on a compact extra integration parameter is
allowed. The operator $T$ is independent of every parameter.
Write the product in row-vector convention and expand at the
**last** occurrence of an $E_i$:

$$
\ell(q)\prod_{i=1}^{M-1}(T+E_i(q)) =
                  \sum_{j=0}^{M-1} u_j(q) T^{M-1-j}.
$$

The term $u_0=\ell$ and the other terms include $E_j$ on
the right. Their norms decay superexponentially in $j$, uniformly
in the parameters.

For any specified exponential precision $O(e^{-K M})$, the
spectral theorem for compact operators gives a finite expansion of
$T^k$ in terms $\lambda_*^k k^a$ times bounded operators,
plus $O_K(e^{-(K+1)k})$. Indeed remove the finite-dimensional
generalized eigenspaces outside a circle of radius less than
$e^{-K-1}$, then use the spectral radius formula on the
remainder. Substitution and extension of the resulting finite
spectral sums over all $j\ge0$ gives the same kind of expansion
for the displayed product times the right vector, with bounded
holomorphic coefficients. Taylor-expand those coefficients in
$q=e^{-\nu(M+4)h}$ to any needed exponential precision.

Multiplication by scalar factors with expansions of this same form
to arbitrary exponential precision and integration over the
compact extra parameter are thus permitted. In particular (5)
follows whenever this describes $e^{10d/3}F_L(d)$. This
argument requires no assertion of a simple leading eigenvalue or
an overlap with any chosen eigenvector.


## 4. The limiting reflected gas

We spell out the passage from R to the form needed for §3.
On the nome circle take

$$
T=2\nu^{-1}\log N+i b',\quad |b'|\le3\pi,\qquad
  D=T/2-W=L+d+i b'/2 .
$$

The end chart is the chart at $iT/2$ of F. Use a representative
of each compound on the half-line of **inward distances** $y\ge0$
in that chart. An elementary constituent at transverse offset
$t\lambda$ has variable

$$
v=i(T/2-y^c)+t\lambda,\qquad
 y^c=y+i b'\chi(y),
$$

where $\chi(0)=0$, increasing to $1/2$ on a bounded interval
of sufficiently large fixed length with arbitrarily small slope,
and identically $1/2$ thereafter. This is the bend of F §9.
Reflecting a representative to keep $y\ge0$ also negates its
offset, preserving the doubled list. At a pole continuation we
will allow a second small bend or one extra residue near
$y=\Re D$, as in R §5.

At fixed $L,d$, pass to the limit at each $b'$ by F §§9–10,
R §§3–5. Here are the details needed about that operation.
Cauchy extraction is applied to

$$
N^{-5/48}e^{-A_T-F_T} Z^W_{mn,T}
$$

as in R §3. Its constant term is
$N^{-5/48} e^{-A_\infty} Z_{mn}\,P_{N,n}(s)$, with the
prefactor tending to a positive constant independent of $L$ by
F §10. In the integrand, $N^{-5/48}\mathcal P_T^W$ has a limit
of the form

$$
c_*(b') e^{-10 D/3}\exp\{b_1(D)+b_2(2D)\},                    \tag{13}
$$

where $c_*$ is bounded and the $b_j$'s have expansions (6)
on a right half-plane. Indeed in the Poisson formula in R §4 the
only surviving images besides the constant and the linear term
come from distances $D$ and $2D$. The powers of the symmetric
zero-frequency pole give exactly the linear term there. Off that
pole the inverse transforms have expansions (6), by the argument
of F (12): shift across the nonzero poles on the imaginary
arithmetic lattice. Orders are bounded and the principal parts grow
at most polynomially since the numerators and denominators are
rational in exponentials of a common scale, up to powers of the
frequency. The same reasoning will apply below to the pair kernels
and linear factors. Bounded imaginary shifts preserve these
expansions by absolute convergence sufficiently far to the right.
The original remaining factor from F (8) contributes its limit
times $\exp(5i b'/36)$. Thus after multiplication by
$e^{10d/3}$ the scalar (13) admits the expansions required in
§3.3, uniformly on (3).


The limiting field sum is an ordered particle integral. Its species
are the compounds listed in F §6, including the free outer letters,
each with a label $A$ or $B$. Call an empty or singleton
$\gamma_J$, or a free outer letter, a damped particle. The other
two types are undamped with strictly positive total scalar charge.
The sum of all scalar charges is zero as in F §4. Write $r$
for a compound charge and $\rho\in\{-1,1\}$ for an elementary
charge in this discussion.

There is only a fixed scalar weight per species besides the
one-body, pair and self factors below. To make clear why no
global enumeration factor is left, start with the separate
factorials for outer and central elementary letters in F §4.
When the contours move, a central letter can receive one bound
outer letter at each of its two designated offsets, with no free
choice of any further letter there. An outer pair consumes two
outer letters, with the one moved later taking the residue. Given
a disjoint assignment of these types to the original indices
there is one such choice in the fixed contour order: skip all
other poles and take just the assigned residues when that
outer variable is moved. Previously bound pairs cannot create
new choices by the cancellations in F §6. Residues involving
different groups commute for generic distinct longitudinal
coordinates. For a double binding at a center the two designated
offsets are distinct and taking either first gives the same
product with the two singular factors removed. For an outer pair
the ordering convention can be fixed using the earlier variable,
since after relabeling the integral is unchanged. The internal
orientation and multiplicity factors are consequently constants
per group. Counting partitions cancels the elementary factorials
and leaves the factorial of each number of indistinguishable
groups and a fixed internal symmetry factor per group. Equivalently
integrate on the ordered simplex, summing over species at each
position. Reflection across the center of the chart contributes
only finitely many local choices. This reasoning can be applied
before continuation past the moving source pole.

For every fixed order and bounded $y$ the following formulas
result directly from the image formulas F §§8–9, now including
the two images from the moving source. At fixed $L,d$ the
bounds (9) of F and §5 of R justify passage to the integral and
summation, with constants allowed here to depend on $L,d$.
This gives a limit by dominated convergence at generic positions,
including the local finite parts of simple residues as in F §9.
Thus the procedure actually constructs the fixed-aspect $F_L$
used in §1.


### 4.1 Volume

With $q=e^{-\nu L}$, $a_A=1-q,\ a_B=q$, a constituent of
label $X$ contributes in the log

$$
8\cos(\pi/6)\,a_X\rho\, e^{-i\nu b'/2}
       \big(e^{\nu y^c+i\nu t\lambda}
                         +e^{-\nu y^c-i\nu t\lambda}\big).          \tag{14}
$$

This follows by retaining the first exponential in $\log G$
at the two nearest images. Undamped compounds have zero sum in
(14), by $2\cos(\pi/3)=1$ and $\cos(\pi/2)=0$.
For a damped particle beyond the left bend, the growing exponential
has strictly negative real coefficient after removing $a_X$:
the transverse phase has angle $0$ or $\pm\pi/3$ for the
effective minus, and the free plus offset is $3/2+\delta$
in absolute value. The small second bend preserves these signs.
The displaced residue of R §5 has the same strict inequality
by its offset bound.

For $A$, the damping $\exp(-c e^{\nu y})$ holds throughout
the sufficiently large $y$ range and uniformly for an independent
complex $q$ in a sufficiently small disk. For $B$, keep the
first term as a right source with exponent proportional to
$e^{\nu(y-L)}$ and regard only the second term's $q$ in
(14) as a small Taylor variable. On the left cell the first term
can also be written with that variable; in the calculation below
we treat it as a right source reaching that cell. On the right
cell there is damping $\exp(-c e^{\nu(y-L)})$ on damped $B$'s.
We may discard any configurations with a damped $A$ in the right
cell when proving (5). As verified in §5 their total cost is
$\exp[O_h(M+1)-c e^{\nu(L-2h)}]$.

### 4.2 Pair and one-body factors

Use $u=y^c+i t\lambda$ for the complex inward coordinate.
By F (6) and sa7 §6.2.4 the pair exponent is the sum of a direct
and a mirror log, with arguments $u_i-u_j$ and $u_i+u_j$.
It includes half the diagonal, with finite parts and the internal
binding conventions of F. For large positive real separation the
kernel is

$$
k_{\ell\ell'}(u)=a u+b_{\ell\ell'}(u),\qquad
                  a=\pi/(2c_s\lambda),                          \tag{15}
$$

multiplied by the product of the elementary charges. Here
$\ell,\ell'$ are labels and $b_{\ell\ell'}$ has form (6)
of this note. Indeed the matrix of the linear term in sa7 is
$\pi P_s/(c_s\lambda)$, with $P_s$ the rank-one projector
onto the common direction. One lifts both members of each
mirror pair about the same end at finite period, so there is no
remaining common-channel quadratic correction by charge and
dipole cancellation. The regular zero mode has already been
included. For small separations use the combined meromorphic
kernels, which have the aligned orders of F §6.


Take out the linear terms in (15) according to increasing real
$y$, even inside a short-range piece. Writing $Q(y)$ for
the cumulative charge to the left of $y$, the real-coordinate
part is

$$
-a \int_0^\infty Q(y)^2\,dy .
$$

Indeed at a particle $y_i$ the coefficient before $a y_i$
is $2Q(y_i-) r_i+r_i^2$, including the self mirror and
intra-compound mirror interactions. Sum by parts. The imaginary
offset and bend terms are phases depending locally on the particle
and the incoming cumulative charge, since the earlier coordinate
cancels between direct and mirror in the linear terms. Within a
compound the direct differences are local.

The one-body static factors have a log linear in $u$ plus
a left-end tail (6). The moving-source log has two tails, with
arguments $D+u$ and $D-u$, using the opposite sign of the latter
argument when on the other side. Its linear term is proportional
to $(D-u)_+$, using this notation for the two affine pieces
continued from separated real positions. Combined with the
static term the real-coordinate contribution is

$$
a\int_0^\infty
      \big(\tfrac12+\tfrac32 {\bf1}_{y<\Re D}\big)\,Q(y)\,dy .     \tag{16}
$$

To see this use F (11)–(12), R (4) and write
$Q(y)=-H(\mathcal T/2-y)$, with $H,\mathcal T$ there.
These linear terms also hold as complex identities with the
indicated continued coordinates. The Poisson remainders for
the shifted cosines have exactly the stated two distances,
since the half-period shift becomes the endpoint at zero
in this chart. The mean and quadratic terms cancel as in R §5.

Here is an explicit convention avoiding any nonanalytic split
in $d$. Before the right cell write the full linear one-body
terms as
$a\rho(-u/2+3(D-u)/2)$ whenever the images are separated.
Remove the common $3a\rho D/2$ by neutrality over the entire
list. Retain the remaining linear term on all cells, integrating
its real-coordinate part by parts to $2a\int Q$. Use local
remainders at the left endpoint. On the right cell include the
difference between that extended formula and the actual continued
one-body term, still after removing the same constant. This
difference depends on $u-D$, with the other distant tails
retained as usual. In bounds its linear contribution restores
(16), up to a bounded cost per particle near the chart. Thus the
only middle dependence on $L,d$ in the linear-source
remainders is via right and left tails and the distant image
$b(D+u)$. No choice depending on a particle's comparison
with $\Re D$ is used for holomorphy.


For the last distant image $b(D+u)$ use finitely many
additional Taylor variables

$$
q_j=L^j e^{-\kappa L}\quad (0\le j\le j_{\max})
$$

with $j_{\max}$ the degree bound in (6). In that series replace
$L^j e^{-m\kappa L}$ by $q_j q_0^{m-1}$.
The result is a left tail with coefficients holomorphic and
bounded in a fixed small polydisk and uniformly bounded in $d$
because $\Re d>d_0$. The other factors of the polynomial use
$u,d$ separately with exponential decay. This modification of
the end vectors is permitted in §3.3: multivariate Taylor
expansion to finite degree still gives finite exponential-polynomial
terms to arbitrary exponential precision.

### 4.3 Charts at the moving pole

Take $\Re d$ sufficiently large depending on the fixed sector
margin. Work on small neighborhoods of each $d$ with the
contours fixed throughout a neighborhood. Use the straight
prescription where separated from the moving pole and the small
common deformation of R §5 when $|\Im d|/\lambda$ is near 1.
It is supported in bounded neighborhoods of the moving chart,
inside the right cell and far from its left boundary. Beyond
the crossing restore the straight contours and include the one
possible distinguished residue described in R §5. With a fixed
small margin from the crossing, the pole in that representation
is separated, and the same holds on the locally bent contours
in the intervening charts. These choices give a cover with
uniform constants. The new data are confined to the right cell,
whose coordinates are measured from $L-2h$, independent of
$M$. A distinguished residue has an offset moved by less than
$1/2-\epsilon'$ in the units of R after slightly reducing the
margin, and remains damped. All interactions with distant cells
retain (6). Comparisons with a real-coordinate site for the
estimates below may choose its real longitudinal position
separately at each parameter. Analytic formulas use its actual
continued position.


## 5. Compactness in the long interval

We prove the string bound (11) and specify all dependences in
the transfer. Constants below need only be uniform on the charts
of (3), for the chosen sector margin. We take $h$ large enough
to contain the left bend well within the left cell.

### 5.1 Stability with a linear loss

For unit bins let $m_b$ count particles in bin $b$, and
let $k$ be the total number. The pair factors including self
finite parts, with any endpoint logarithms combined as in F §8,
have log modulus at most

$$
C k-c\sum_b m_b^2-c\int_0^\infty Q(y)^2\,dy .                 \tag{17}
$$

Here the combined endpoint logs exclude the one-body linear
parts already in (16). We explain the improvement from the
$O(k\log(k+2))$ convenient in F to $O(k)$, important when
the active region grows in length.

First take the straight rows. On a given finite list take the
real-period estimate F (10) and then let the period tend to
infinity in the end coordinates. Use the same truncated Poisson
smoothing with **fixed** small width $\eta$, and the fixed
larger smoothing used for the retained low modes there. The
positive bin-square coefficient can be taken uniform over
sufficiently small $\eta$: the positive bump comparison in sa7
§6.2.3 uses only that the smoothing puts a fixed amount in a
fixed neighborhood of zero. Instead of the crude
$O(k^2\eta\log(1/\eta))$ error, use

$$
O_\eta(k)+O(\eta\log(1/\eta))\sum_b m_b^2 .
$$

Indeed at longitudinal distances up to a fixed constant the
comparison in F §8 is already $O(\eta\log(1/\eta))$ per
distinct pair, after combining all aligned orders. The ordinary
orders are nonnegative and remain so after the indicated
grouping. Internal finite parts and self-mirror effects combined
with the fixed endpoint logs cost $O_\eta(1)$ per particle.
At greater distances the real parts of linear tails are
unchanged by even compactly supported smearing. The remaining
kernels have exponentially decaying derivative by (6) and
(15), so the per-pair comparison gains $C e^{-c|s|}$ in the
longitudinal separation $s$. These comparisons apply in the
infinite-period limit, hence there is no periodic polynomial
error. Summing by bins gives the asserted improvement, including
mirrors. Choose $\eta$ first to absorb the bin error.

The retained pole in F (10) controls the squared $L^2$ norm
of the doubly smoothed staircase by Parseval as in F §8.
The squared norm of the difference from $Q$ is at most
$C\sum_b m_b^2$, since every convolution has bounded support
and every staircase jump has bounded size. Use a sufficiently
small fixed fraction of this control to get (17), retaining a
positive bin coefficient.


At bends the comparison of F §9 costs at most an arbitrarily
small multiple of the bin squares and $O(k)$, by taking the
slope small. This uses the nonnegative aligned orders and the
relative change of separations. For the one possible off-axis
residue of R §5 compare with the smeared list in its undisplaced
row. The grouped interactions in its local chart are bounded
above by the separation and cancellation checks there, and the
smeared local logarithms bounded below at fixed $\eta$.
Beyond that chart the change of real parts is bounded per
pair. Thus the loss is $O_\eta(k+1)$, sufficient for (17).
These arguments also apply to continuous majorants obtained by
taking the indicated uniform comparisons on the bends or residue
charts. In particular analytic estimates of the short-range
factors do not require individual signs.

Put $Y=L-2h$. On $0<y<Y$, bound the linear term in (16)
by half the remaining $Q^2$ penalty plus $C Y$. On $y>Y$
the adverse part is bounded by

$$
2a\int_Y^\infty Q_+(y)\,dy
    \le 2a\sum_{\rm damped} (y_i-Y)_+ ,
$$

using neutrality and the signs of the charges. This cost can be
absorbed by a fraction of the volume damping (14) with an
$O_h(k)$ error. Also

$$
\sum_{\rm undamped} (y_i-Y)_+
 \ \le\ \int_Y^\infty |Q(y)|\,dy+
             \sum_{\rm damped} (y_i-Y)_+ .
$$

This follows by summing the signed distances and using charge
at least one on undamped particles. The first term is at most
$\int_Y^\infty Q^2$ by integrality. Thus a small part of the
penalties controls $\sum_i(y_i-Y)_+$. More precisely, for the
right cell one may retain the weight

$$
w_{M+1}=c_h\left(\sum_{b\ {\rm right}}m_b^2+
                        \sum_{i\ {\rm right}}(y_i-Y)\right),
                                                               \tag{18}
$$

where the coefficient of the bin squares can be kept bounded
below independently of large $h$. To absorb any $O_h(k)$
loss there, first use the distance term sufficiently far from
$Y$, and on the remaining bounded number of bins use a part
of the squared counts and an additive $O_h(1)$. This proves
(12) since the effective count there has square at most
$C\sum_b m_b^2$, and integrating a decaying factor on the
ordered simplex gives a factorial denominator. A fixed residue
does not require a separate position integral.


Take $h$ integral for convenience. In an ordinary cell,
$n_i^2\le h\sum_{b\ {\rm in\ cell}}m_b^2$, and its incoming
charge squared is at most twice the integral of $Q^2$ on the
first unit bin plus $C$ times the squared number of particles
in that bin. Use the same count estimate in the left cell with
$2h$. Linear losses in counts are absorbed by parts of the
bin costs with an extra $O(h)$ per ordinary cell and $O(h)$
on the left. The result is (11) for the full interactions with
$a_h=c/(1+h)$, $w_0=a_h n_0^2$ after reducing $c$.
There is spare damping $\exp(-c e^{\nu y})$ for each damped
$A$ beyond the left bend. Integrating (11) on ordered cells
and summing charges therefore justifies dropping all damped
$A$'s in the right cell at the cost claimed in §4.1.
This last estimate uses the original positive $q$, before
separating the Taylor variables.

### 5.2 Local majorants and the constant middle operator

Use (7) for separated direct interactions, (8) for all mirror
interactions beyond the left cell and the left-cell prescription
there for the others. Treat the static and moving one-body tails
as described in §4.2, using (7). The growing term of (14) for
$B$ is a right profile of precisely the permitted type for
cells through $M-1$; retain it explicitly on the last ordinary
and right cells. Its decaying term is a left tail with a small
Taylor parameter. Static endpoint tails in the first ordinary
cell can be included in the left transition, as can any
left-tail corrections there. The $A$ volume term is retained
locally in every ordinary cell, even though its coefficient
depends on position. It is zero except for damped $A$'s.
All remainders for the right cell are kept in its analytic
endpoint factor. In particular one may combine all internal
and linear factors there before integrating a distinguished
residue. The internal part does not need an ordering of that
moving complex coordinate through the other points. The
cumulative charge identity is used there just for the bound;
cross-cell linear terms depend only on the incoming charge
and the actual positions in the later cell, as in §4.2.

Removing the log tails represented by the Fock factors changes
the log bound by at most

$$
C\epsilon_h\left(1+M+\sum_{i=0}^M n_i^2+
                                     \sum_{b\ {\rm right}}m_b^2\right).
$$

For (7) this follows by the geometric series of operator norms
and $2ab\le a^2+b^2$, and for (8) by Cauchy–Schwarz. This
cost is absorbable in (11). The same estimates allow any of
the Taylor variables in their fixed small polydisk in the
remaining left data.


Here are more details that ensure the common majorants required
by §3.2. In the middle use the absolute values of the
**grouped** unchanged pair kernels, including the nearest
interactions, the common linear energy, and fixed per-particle
bounds for the remaining local factors. The middle linear term
is $2a\int Q$, independent of the two ends. All transverse
phases from constant shifts have modulus one. For a damped $A$
keep the small factor $\exp(-c e^{\nu y})$ separately, outside
that majorant. In the end transitions retain the grouped kernels
near alignment. Take uniform bounds on the other one-body
factors using the corresponding local logarithms and bounds on
linear terms just proved, retaining right damping and using
(18). The left and right contour deformations are supported a
fixed distance from the ordinary cells, and have bounded transverse
size. Their effects on nearest interactions across end cuts
cost at most $C e^{-c h}$ per such pair by taking $h$ large,
with exponential decay also into the infinite cell. In particular
one may take the left and right maxima independently. This is
also immediate by applying the fixed-smearing comparison directly
to the combined arbitrary end choices. The two comparisons need
no relation between the two bends or between their parameter
values, since the bulk coordinates only have a constant transverse
shift. For the right endpoint one can take a supremum over
$\Re d$ in its one-body bound after retaining the adverse term
$2a\int_Y^\infty Q_+$ and absorbing it there as above.
These are majorants satisfying (11) on every string, uniformly
on (3).

For completeness, at a possible moving residue the interaction
with ordinary cells is exponentially small after the linear
part, except for the charge matching. The fixed position can be
handled as an extra discrete species in the end contraction,
summing its possible labels. The incoming charge $Q_{M+1}$ is
fixed by the right particle content and neutrality, hence incurs
no independent infinite sum. The integral bounds (12) are
unchanged. For analyticity one can keep the residue coordinate
unsorted as above and order the remaining particles. The
grouped meromorphic kernels remain analytic through any alignments
encountered on a chart by R §5.


We have now verified §3.2, with a single conjugation for the
middle transitions. On passing from ordinary cell $i$ to
$i+1$, attach its full internal weight to cell $i$, and
the nearest pair weight to the transition. Include the two
Fock factors. Excluding damped $A$'s in cell $i$ gives the
fixed compact operator $T$. The difference $E_i$ is
uniformly holomorphic in the small Taylor variables and bounded
in norm by $C_h e^{-c_h e^{\nu h i}}$, using the extra damping
saved outside the majorant. The last ordinary cell is treated in
the right contraction; there we can also exclude damped $A$'s
with superexponentially small error by the same estimate, so
the right contraction has no remaining ordinary dependence on
$M$. The end vectors have the stated boundedness and
holomorphy. Indeed use coordinates measured from the left edge
of each end cell, so the profile variable $u-D$ inside the
right cell has no large $L$ left. The fixed-bend and residue
bounds are uniform on neighborhoods of each point, and the
bounds (10)–(12) give the needed integral domination. In the
right vector the last ordinary cell's growing $B$ term has
the same position relative to $L$ for every $M$.

All bulk matrices and the compact operator are independent of
$b'$: the bulk bend is constant, cancels in direct differences,
and enters mirror tails only by a bounded shift of the
**sum**. In (8) put this last constant shift into $U$ at the
left end by expanding the polynomials of that sum and including
the scalar exponential phases there. Its small norm is unchanged
up to a fixed factor. The bulk linear term is also unaffected. More explicitly,
in the complex linear sums from (15)–(16) subtract the common
$i b'/2$ from every $u$, using neutrality for the linear sum and
$\sum_i(2Q(y_i-)r_i+r_i^2)=0$ for the quadratic. This leaves
only the species offsets in the ordinary cells. Similarly all left and right profile coefficients in
(7) are at their respective end vectors. The leading part of
the growing $B$ source in (14) has no $b'$ in the bulk
because $y^c=y+i b'/2$.

It follows that the field integral after the two end contractions
has exactly the form in §3.3, up to superexponentially small
errors. Multiply by (13) with the normalization in §2 and
integrate over the fixed nome circle parameter. This proves
(5), hence (1), under the stated inputs.
