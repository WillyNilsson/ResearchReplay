# An exact marked-loop elimination and its redundancy

Internal note, 29 December 2026. Finite simply connected honeycomb domains, boundary port $a$, regular weights $\rho$ per visited vertex. This identity removes both the inner antisymmetric term and the unsigned Y bottleneck in a particular linear combination. The leading coefficient appears to be *exactly the one of the original defect*, hence it does not prove a moment estimate.

Use angles in units of $\pi/3$, and set

$$
p=e^{i\pi/8},\ v=p^2,\ \kappa=p^6,\ U=e^{i\pi/3},\ \omega=U^2,\ e=e^{i\pi/12}.
$$

Write $u_\eta=p^{W_\eta}$ for the phase of a directed path. Let $f$ be any complex function of lattice vertices. Orient a simple polygon $\ell$ counterclockwise and lift its tangent angle $t$. At each vertex $j$ let $s_j=\pm1$ be its turn, $t_j$ its incoming angle, $\alpha_j=t_j+s_j/2-3/2$, and $n_j=U^{\alpha_j}$. This is the exterior bisector normal. For a positive vertex this is its unused stub, for a negative one the unused stub points along $-n_j$. Write $g_i$ for the sum of arms from $a$ to a positive $i$ disjoint from $\ell$, stopped just before taking the vertex $i$, with weight $\rho^{|\gamma|}p^{W_\gamma}$. Allow a zero-vertex arm if $a$ is at the free stub. Work with

$$
P_f=\sum_\ell \rho^{|\ell|}\sum_{i:+}g_i n_i f_i,\qquad
 Q_f=\sum_\ell \rho^{|\ell|}\sum_{i:+}g_i
                  \sum_{j\in\ell}n_j f_j.
$$

Only polygons in the domain are used.

On an ordinary chord $\Gamma:a\to b$, write $n^\Gamma_j$ for the actual unused outward ray at each visited vertex, of direction $t_j-s_j$. Put

$$
L_s(f)=\sum_{\Gamma:a\to b}\rho^{|\Gamma|}u_\Gamma
               \sum_{j:s_j=s} n^\Gamma_j f_j ,
$$

where $b$ is free. Let

$$
d_0=1-1/(2\cos(\pi/12)),\quad
 \Lambda=(1+\sqrt2)d_0-1,\qquad
 A=-\frac{1+d_0}{4\cos(\pi/12)}+\frac i2,\qquad B=\overline A.
$$

The candidate exact identity is

$$
\Lambda P_f+ Q_f=A L_+(f)+B L_-(f).
 \tag{1}
$$


## Inner part

For a fixed polygon, stem and active positive vertex $j\ne i$, emit ordinary DCS from its free exterior stub, avoiding both the stem and the polygon. Multiply by

$$
C_{ij}=d_0 n_i f_i E_{ij}+n_j f_j,\qquad
 E_{ij}=v^{\alpha_j-\alpha_i-3}
$$

with $j$ lifted after $i$. Self-block pairs cancel because the stem connects the starting polygon to the outside, so the active self-loop cannot enclose the starting polygon. The other outcomes are an outer exit, a hit at another positive polygon vertex $k$, or a first contact with the stem. All multiplied weights include the polygon and stem, with the central contact vertex paid once. We do **not** make the two assignments at the stem contact cancel.

Fix the resulting larger polygon, with stem arriving at a positive vertex $x$, and interior chord between two negative vertices $j,k$ in order $x<j<k$. Abbreviate $u=p^{\alpha_k-\alpha_j-3}$ for its phase from $j$ to $k$; the reverse phase is $\bar u$. Interior zero-length links between facing stubs are allowed. There are four preimages. They are obtained by replacing either of the two outer arcs between $j,k$ by this interior chord, and choosing either active endpoint. Every weight agrees including when one of the replaced arcs has no internal vertices.

* If the old polygon retained the arc through $x$, the old positive normals at $j,k$ are $U n_j,U^{-1}n_k$ respectively. The exterior excursion from old $j$ to old $k$ has phase $i u$, since the winding of the new CCW arc excluding the two endpoints is $\alpha_k-\alpha_j+1$. Reverse phase is $-i\bar u$. The combined coefficients relative to the marked new stem are

$$
i d_0 n_x f_x\big(v E_{xj}u-v^{-1}E_{xk}\bar u\big)
       + i\big(U n_j f_j u-U^{-1}n_k f_k\bar u\big).
$$

Here $E_{xr}=v^{\alpha_r-\alpha_x-3}$ uses the **new** negative angles. Since $E_{xk}\bar u=\kappa E_{xj}u$ and $i(v-\kappa/v)=1+\kappa$, the first term equals $d_0 n_x f_x(E_{xj}u+E_{xk}\bar u)$.
* If the old polygon instead retained the arc from $j$ to $k$ not through $x$, old $j,k$ have positive normals $U^{-1}n_j,U n_k$. The old stem reaches $x$, then continues to old $j$ while the active branch runs from old $k$ to $x$, or the reverse. In the first assignment the full CCW arc $k\to x\to j$ has phase $i\bar u$, and the turn at $x$ changes from $+1$ to $-1$ when the stem goes toward $j$. Thus the relative phase is $i\bar u p^{-2}=v\bar u$; the other assignment gives $v^{-1}u$. For the coefficients one uses $E^{\rm old}_{jk}=v^{\alpha_k-\alpha_j-1}$, $E^{\rm old}_{kj}=\overline{E^{\rm old}_{jk}}$. The two terms sum to

$$
(1-d_0)\big[v^{-1}U^{-1}n_j f_j u+v U n_k f_k\bar u\big].
$$

In particular the test $f_j$ stays at the same vertex $j$ throughout the regrouping. No macroscopic shift to $x$ is made.

Now $iU+(1-d_0)v^{-1}U^{-1}=-1$, and likewise for the conjugate. Sum the interior returns by DCS in the interior of the fixed larger polygon. One obtains

$$
d_0 n_x f_x\sum_{j:-} E_{xj} - \sum_{j:-}n_j f_j
$$

times its marked stem. On the other hand the initial term at $x$ was
$d_0 n_x f_x\sum_{j:+,j\ne x}E_{xj}+\sum_{j:+}n_j f_j-n_x f_x$.
The difference of the two $E$ sums is $1+\sqrt2$: indeed $v^{t_j+s_j}-v^{t_j}=2i\sin(\pi/8)\,p^3 s_j v^{\alpha_j}$, and starting from immediately after $x$ and ending just before its return gives $(v^7-v^2)/(2i\sin(\pi/8)p^3\kappa)$. The total initial term less the interior outcomes is exactly the left side of (1). Thus only the outer exits remain.


## Outer part

On a fixed ordinary chord $\Gamma$, emit DCS from the free stub of a marked vertex. Multiply the initial term by $n^\Gamma_j f_j$ and the chord amplitude. The active branch lies in one of the slit domains and returns to a different free stub of the same turn sign, or exits to a third boundary port $c$. Write $F_s,G_s$ for the returns with active vertex earlier or later on the chord than its partner respectively. Write $Y_s$ for the third-port exits. Consequently $L_s=F_s+G_s+Y_s$.

An outer exit from the polygon calculation has exterior arms $a\to i$ and $j\to b$ at positive vertices $i,j$, plus an unmarked polygon between them. There are exactly two ways to write it as a chord from $a$ to $b$ and an alternative between the stubs at $i,j$, choosing either arc of the polygon for the chord. Set $r=p^{\alpha_j-\alpha_i-3}$ with $j$ lifted after $i$. Both chord choices have phase $u_\Gamma=u_{a\to i} r u_{j\to b}$. Relative to this common phase the original multiplied outer exit has coefficient

$$
d_0 X+Y,\qquad X=n_i f_i r,\quad Y=n_j f_j/r.
$$

We distinguish this local $Y$ from the sums $Y_s$. In the CCW choice both turns are negative. The stubs of the chord are $\omega^{-1}n_i,\omega n_j$, and the omitted CW arc has phase $r/v$ in the forward direction, by counting turns strictly between the two vertices. Thus $F_-,G_-$ contribute $-eX,-e^{-1}Y$. The CW chord has both turns positive, stubs $\omega n_i,\omega^{-1}n_j$ and complementary phase $rv$, yielding $-e^{-1}X,-eY$ for $F_+,G_+$. Hence the original outer sum is

$$
A(F_++G_+)+B(F_-+G_-)
$$

by $-Ae^{-1}-Be=d_0$ and $-Ae-Be^{-1}=1$.

For each exit in $Y_+$, exchange the roles of the final arms to $b,c$, resulting in a term of $Y_-$. The new unused stub rotates by $\omega$, and the new chord turn changes by $-2$ while the product of the other phases stays fixed. The same test $f$ occurs on the same vertex. Thus $Y_-=(\omega/v)Y_+$. This accounts also for branches exiting directly along their initial stubs. The exact equality $A+(\omega/v)B=0$ now eliminates $Y_s$ and gives (1).


## Why it cannot resolve the chord moment on its own

A direct one-source calculation gives all of (1). Take each DCS prefix arriving at a vertex $j$ in unit direction $t$, and insert $t f_j$ times its signed weight. The sum over unblocked arrivals will be denoted by $S$. There are two ways to evaluate it.

* Launching at $a$, allow the walk after this arrival to run to its first outer exit or first self-block. Each unblocked prefix has its full weight as the sum of all descendants by $2\rho\cos(\pi/8)=1$. On a full chord this gives the sum of $t f_j$ at each arrival. A pair of self-blocks at $i$ gives the difference of the two opposite traversals of a polygon. The stem, including the first arrival at $i$, cancels. Relative to the marked stem the two phases are $+i$ for the CCW traversal and $-i$ for the CW one, since the total turns after arrival are $4$ and $-4$. At every other vertex the difference of incoming unit directions is $t_{\rm in}+t_{\rm out}=i\sqrt3\, n_j$. Therefore

$$
S = \sum_\Gamma \rho^{|\Gamma|}u_\Gamma\sum_{j\in\Gamma}t_{{\rm in},j} f_j
        -\sqrt3(Q_f-P_f).
$$

* Instead sum the **outgoing** directions over unblocked arrivals at $j$, with the outgoing phase increments and the same $f_j$. This gives $K S$, $K=2\rho\cos(\pi/8+\pi/3)$. The full descendant evaluation likewise gives the sum of $t_{\rm out} f_j$ along a chord. For the self-block pair every vertex of the loop, now including $i$, contributes the direction difference $i\sqrt3 n_j$. Thus

$$
KS = \sum_\Gamma \rho^{|\Gamma|}u_\Gamma\sum_{j\in\Gamma}t_{{\rm out},j} f_j
        -\sqrt3 Q_f .
$$

Here the final attempted arrival at a visited vertex is never counted as a new unblocked arrival.

Eliminating $S$ gives

$$
\frac{K}{1-K} P_f+ Q_f=\sum_\Gamma \rho^{|\Gamma|}u_\Gamma
     \sum_{j\in\Gamma}\frac{t_{{\rm out},j}-K t_{{\rm in},j}}
                               {\sqrt3(1-K)} f_j.
$$

Since $t_{\rm in}-t_{\rm out}=n_j^\Gamma$ and $t_{\rm in}+t_{\rm out}=i\sqrt3 s_j n_j^\Gamma$, the coefficient on the right is $\big(-\frac{1+K}{2\sqrt3(1-K)}+i s_j/2\big)n_j^\Gamma$. It agrees with $A$ or $B$, and $K/(1-K)=\Lambda$. Thus the entire loop calculation above, even with arbitrary complex test $f$, is algebraically redundant with this direct source computation. Neither the elimination of $Y$ nor passing to higher terms of a Taylor expansion of the test removes that redundancy.
