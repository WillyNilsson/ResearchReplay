# First derivative of a rail in the full interval

Working proof. The claim is for a contiguous interval I on a convex pure wall disk. Use DCS emission as in dimers.md and the rail polynomial in moments.md with $B=1-p,\ L=\eta Bp,\ u=\sqrt2-1$. On any ordered interval J (including the reverse order), $F_J$ is the rail with vacancy weight B and arch factor L. In any expression with several such factors or with specified chords, integrate jointly over mutually compatible paths before evaluating. To justify signs of expressions containing differences, condition first on the specified exterior paths, as detailed below.

For an ordered list J define recursively

$$
W_J=u\frac{1-F_J}{p}
       +\sum_{a<b\in J}h_{ab} F_{J_{<a}}
          \left(\eta p + L\, W_{\overleftarrow{(a,b)}}\right).
$$

Here the order on $(a,b)$ is reversed relative to J. For I in left-to-right order one has

$$
\begin{split}
 \partial_B F_I={}&
  \sum_{i\in I}\sum_{d\notin I}\lambda_R(i,d)\, h_{id} F_{I_{<i}}F_{I_{>i}}\\
 &+\sum_{a<b\in I} h_{ab} F_{I_{<a}} F_{I_{>b}}
       \left(\eta p+L W_{\overleftarrow{(a,b)}}\right).
 \end{split}                                                    \tag{1}
$$

In particular $\partial_B F_I\ge0$ for $0\le B\le 1$. Indeed, even under arbitrary restrictions the rail on any residual list satisfies $0\le F_J\le 1$ by first-site recurrence, using $\sum_{b>a}\eta h_{ab}\le1$ and $B+Bp\le1$. Evaluate each W recursively holding all exterior paths fixed. The nested argument lies in the chamber enclosed by its specified arch. Convexity ensures $\lambda_R\ge0$. Endpoints in p follow by polynomial continuity.

## Proof of (1)

At each $i\in I$ use the rightward DCS emitter with both $F_{I_{<i}}$ and $F_{I_{>i}}$ present as passive systems. As in moments.md, cancel every collision with a passive arch ab via the child with i joined to the farther endpoint and the nearer endpoint active facing back toward i. In the emission order $i<a<b$, this means new chord ib, extra factor L and emitter a. Retain the passive intervals beyond b and the earlier fixed data. The open interval $(i,a)$ now supports a rail in reversed order and $(a,b)$ is dormant, meaning no passive sites but exits are allowed. The nesting and cancellation are local as in moments.md. In particular a visible collision against the enclosing chord is exactly the reverse of the one with the parent's arch. Each child has only its active rail ahead and its dormant gap behind. Keep distinct histories even if they yield the same set of roots.

Write the complex DCS multiplier in the basis of forward and backward emitters as $(f,b)$, so the real start coefficient is $f+b$, a forward base exit has coefficient $\eta f$, and a backward one $\eta b$. On reversing the direction in a child, cancellation sends

$$
(f,b)\longmapsto(-f-\sqrt2\,b,\ b).
$$

Indeed for a rightward parent the new multiplier is $-q^{-1}$ times the old one; apply it to $g=1+iu,\bar g$ and express in $\bar g,g$. The leftward case is its conjugate. For collisions in the left half of the initial state its rightward coefficient is initially the pure backward one.

For a one-sided emitter with site i and ordered forward rail J, first exclude its own backward exits but include all descendant exits. Let T be its formal start-minus-exits expression after block cancellation for $(f,b)=(1,0)$, and V that for $(0,1)$. These symbols are formal combinations of paired systems, treating a chord with the starting root as an additional passive system. The forward calculation of moments.md gives

$$
T(i;J)=F_J-\eta B\sum_{j\in J}h_{ij}F_{J_{>j}},\qquad
 p\,T(i;J)=F_J-F_{(i,J)}.                                      \tag{2}
$$

For the backward coefficient, every child has $(-\sqrt2,1)$, so

$$
V(i;J)=F_J-L\sum_{j\in J} h_{ij}F_{J_{>j}} W_{J_{<j}},            \tag{3}
$$

where the form arising directly in the recursion for W on an arbitrary ordered list K is

$$
\sum_{a\in K}
  \left[\sqrt2\, T(a;\overleftarrow{K_{<a}})
        -V(a;\overleftarrow{K_{<a}})
        +\eta\sum_{b>a}h_{ab} F_{K_{<a}}\right].
$$

The last summand is essential: it counts exits into the dormant gap. Substitution of (2) and (3) yields the W displayed at the start, using

$$
\sum_{a\in K}T(a;\overleftarrow{K_{<a}})=(1-F_K)/p,\qquad
 \sum_{a\in K}F_{K_{<a}}=(1-F_K)/p+\eta B\sum_{a<b\in K}h_{ab}F_{K_{<a}}.
$$

This derivation uses finite recursion starting with the empty list.

In the initial sum the rightward side uses (2), and the leftward side adds the correction $V-F$ from (3) without another start term. Thus

$$
\begin{split}
 \sum_{i\in I}F_{I_{<i}}F_{I_{>i}}
 &-\sum_{a<b\in I}h_{ab}F_{I_{<a}}F_{I_{>b}}
      \left(\eta B+L W_{\overleftarrow{(a,b)}}\right)\\
 &=\sum_{i\in I}\sum_{d\notin I}\lambda_R(i,d)h_{id}F_{I_{<i}}F_{I_{>i}}.
 \end{split}
$$

Differentiating a rail directly gives the same first sum with the coefficient in parentheses replaced by $\eta(2B-1)$ in the subtracted term. This proves (1).

The calculation by itself does not prove complete monotonicity in p. The derivative of the positive factor $\eta p+L W_J$ need not be positive in B, even for an empty J. Furthermore the derivative claim has not been made under general slit restrictions.
