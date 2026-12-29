# Partial mixed Hodge–Riemann and the enlargement construction

**Willy Nilsson** · Research draft · 29 December 2026

Developed with substantial AI assistance. This is a proposed proof, open to correction. No claim of priority or independent verification.

This argument addresses [Xiangru Zeng, Remark 5.7(1)](https://arxiv.org/abs/2611.17841v1). It establishes the enlargement construction for every partial range of mixed Hodge–Riemann relations. Question 5.7(2) about closedness of the resulting class needs a separate argument.

## Adding a degree-one direction without changing the volume

Let $A$ be a real Poincaré duality algebra of degree $d\ge2$, with open convex cone $K\subset A^1$ and mixed Hodge–Riemann relations through degree $q\le\lfloor d/2\rfloor$. The corresponding mixed hard Lefschetz maps through degree $q$ are automatically invertible. If $S$ is the relevant product of $d-2i$ ample factors, then $Su=0$ implies $u$ is primitive with respect to any additional ample factor, with zero signed pairing. Thus $u=0$, and duality gives surjectivity.

Put $B=A[x]/(x^2)$ with $\deg_B(xa)=\deg_A(a)$ on the top degree. This is a Poincaré duality algebra of degree $d+1$. Its cone is $K+\mathbb R_{>0}x$. For $0\le i\le q$, let

$$
 S=(\ell_1,\ldots,\ell_s),\qquad s=d+1-2i\ge1,\qquad \ell_j\in K,\quad a_j>0.
$$

Write $T_U$ for the unsigned intersection pairing on appropriate graded pieces of $A$ with the factors indexed by $U$. The form on $B^i=A^i\oplus x A^{i-1}$, signed by $(-1)^i$, attached to the product of the $\ell_j+a_j x$ is

$$
 (-1)^i\begin{pmatrix}
  \sum_j a_j T_{S\setminus j}& T_S\\
  T_S^\top&0
 \end{pmatrix}.
$$

In this display the upper-right block is viewed as a map from $A^{i-1}$ into $(A^i)^*$. It is injective, since testing against $\ell A^{i-1}$ for any $\ell\in K$ gives mixed hard Lefschetz in degree $i-1$. The kernel of the transpose in $A^i$ is primitive for every deleted product with its deleted factor reinserted as the extra primitive direction. Thus the signed upper-left block is positive definite on this kernel. By splitting off the kernel and completing the square on the other two spaces, the signed form has inertia

$$
                   (\dim A^i,\ \dim A^{i-1}).
$$

This convention extends to $i=0$ with all negative pieces zero.

For any extra ample $b_0$ in the cone of $B$, restriction to $b_0 B^{i-1}$ has the negative of the previous signed form with two additional copies of $b_0$. The previous form is nondegenerate by the same block argument, so multiplication by $b_0$ is injective there. The restricted inertia is $(\dim A^{i-2},\dim A^{i-1})$. Its orthogonal complement is the primitive subspace by duality. This complement is positive definite. Hence $B$ satisfies mixed Hodge–Riemann through degree $q$.

For fixed $h\in K$, set $C=B/\mathrm{ann}(h+x)$, endowed with $\deg_C(\bar u)=\deg_B((h+x)u)$. This is a Poincaré duality algebra of degree $d$ using the image cone. Appending $h+x$ to the products on $B$ proves mixed Hodge–Riemann through degree $q$ in $C$. Indeed, a primitive element in $C$ lifts to a primitive element for the augmented product on $B$, and the forms agree. The map on $B^1$ is injective because $(h+x)(u+a x)=0$ implies $u=-ah$ and $ah^2=0$, forcing $a=0$. This works also for $d=2$. The images of $K$ with zero $x$-coefficient belong to the closure of the new cone, and all their degree-$d$ intersections are unchanged. Repeating increases the degree-one dimension arbitrarily, so the two classes with and without Zeng's dimension proviso coincide.
