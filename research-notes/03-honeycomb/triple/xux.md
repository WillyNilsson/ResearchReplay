# A second tangential difference as a triple with one exterior energy insertion

Finite algebra; no conformal or scaling conclusion. Use the notation of three-id.md. A planar spin tangle $T$ has all lower sites in a flat row, with the upper sites in any exterior contour, and intertwines the four charges $E,F,J,H$. Each lower spectral angle is zero. At an upper site of angle $t$, the local scalar in the charge is $e^{-it}$ for $E$, $e^{it}$ for $F$, one for $J,H$. Finite stacks of the tiles there are examples, allowing incoming and outgoing side legs as bends with shifted arguments. The trivalent splitter $W|0\rangle=|00\rangle+\rho\omega,\ W|\pm\rangle=\rho(|\pm,0\rangle+|0,\pm\rangle)$, with $\omega=q|+,-\rangle+q^{-1}|-,+\rangle$, intertwines input angle $t$ to outputs $t+\lambda,t-\lambda$, its transpose takes $t-\lambda,t+\lambda$ to $t$. This follows by the three local inputs. More generally the formulas hold for any such angled intertwiner with the link interpretation.

Write $v_j$ for the one plus at lower site $j$ and $V_i$ for three pluses at consecutive lower sites $i,i+1,i+2$, remaining lower sites vacant. Write $\psi_f$ for the row projecting on a single upper plus with weight $f$ at its site. Set

$$
{\cal N}=\frac{X U X}{r_1r_2}.
$$

Then

$$
J {\cal N} V_i=J(v_i-2v_{i+1}+v_{i+2}),\qquad
 \psi_f T(v_i-2v_{i+1}+v_{i+2})=\psi_f {\cal N} T V_i .                 \tag{1}
$$

For the first identity it suffices to check up to seven lower sites with every possible position of the triple. Indeed each monomial has exactly four $E,F$ factors. Any nonempty history can touch at most four initially vacant sites. Prove the identity first restricted to substrings with no such sites, then with one, two, three, four, subtracting histories that touch a proper subset at each stage. Untouched vacant sites never affect any tail. The finite check with coefficients in $\mathbb Q(e^{i\pi/8})$ is in xux.py. For the second identity on every nonempty occupancy pattern $\ker J=\operatorname{im}J$ (use the raising operation on its first occupied site). The spin-one inputs have nonempty occupancy. The row $\psi_f J$ is zero, and $T$ commutes through all four charges.

For the expansion of its right hand side take a triple of disjoint strands from the indicated adjacent sites to $x<y<z$ in the upper contour. It has weight the product of its path weights. The only other possibilities in $T V_i$ that survive projection have **one** additional arc in a chamber of this triple. Indeed all three initial plus strands must cross, and reducing the upper occupancy to one takes at least two of the four single-charge moves. The extra arc has two ends $p<r$ in the same one of the four intervals separated by $x,y,z$. Let $h^\Gamma_{pr}$ be its partition sum disjoint from the fixed triple $\Gamma$. It accounts for any interaction weight in models with shared tiles. Define the following finite coefficients for the three marked sites and their values of $f$.

* $A$ is $\psi_f{\cal N}$ on just three pluses with their angles.
* $K(p,r)$ is $\psi_f{\cal N}$ on these three pluses with the two inserted sites in state $\omega$, at the specified positions and angles. Define $K(p,p)$ by inserting two neighbors with the same angle and the same value of $f$ at the location of $p$.

Then the multiplier for this triple in (1), including its possible extra arc, is

$$
A+\sum_{S}\left[\sum_{p<r\in S} h^\Gamma_{pr}K(p,r)
               -\eta^{-1}\sum_{p\in S}K(p,p)\right],\qquad
              \eta=2\cos(3\lambda).                                     \tag{2}
$$

For the three pluses with no extra arc at most one initially vacant site may be used, since a vacant site requires at least one move and its activation raises occupancy. Its contribution is exactly $-\eta^{-1} K(p,p)$. This latter identity is also checked coefficientwise in xux.py as a Laurent polynomial of all four angles. An initial five occupied sites allows no use of other sites.

For instance if the whole upper contour has angle zero, put $u=\sqrt2-1$ and

$$
C(S)=|S|-\eta\sum_{p<r\in S} h^\Gamma_{pr}.
$$

The multiplier (2) simplifies to

$$
(f_x-f_y)(1+u C((y,z)))+(f_z-f_y)(1+u C((x,y))).                      \tag{3}
$$

The two exterior gaps have zero coefficient in this special case. For a finite strip with vertical side legs the side angles are **not** zero. Their gap terms can survive even if the three terminal strands are all far from the sides. Thus one cannot apply (3) directly to an infinite strip by sending the side legs to infinity.

This calculation explains an obstruction to just discarding all energies after a triple estimate. In flat charts with $O(R)$ sites, a residual energy of order $R^{3/4}$ is natural after cancellation between the two terms in brackets. For example even the full half-plane arch kernel on a single interval gives that size by its $n^{-5/4}$ mass bounds and saturation. A three-crossing mass of order $R^{-3}$ would then contribute order $R^{-9/4}$, exactly the expected scale of the second difference with a free terminal weight. The sharp triple bound does not by itself supply a BPZ closure.
