# The absolute second pairing on the varying radical

The target is `eq:witt` in §6 of `research-notes/historical-problems/selmer-patterns/selmer.tex` at revision `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`. Build with `lake build Nilsson.WittFamily`. The main result is `Nilsson.Hessian.witt_formula`. It complements the mixed-difference calculation in [SelmerHessian.md](SelmerHessian.md).

## Statement

Let I be a finite ordered coordinate set, B a finite bit set and Zₛ a family of `Selmer.Fiber I 2` objects indexed by all s in 𝔽₂ᴮ. The underlying groups and coordinate maps may vary. Write Mₛ for the residual test matrix of each fiber. In the row convention of §6 set Cₛ(i,k) equal to Mₛ(k,i) modulo two. For X in the total group with 2X equal to the class of x, the theorem gives

$$
 \langle X,y\rangle = \operatorname{bit}
 \left(\frac{\widehat{x}^{\mathsf T}\widehat C_s\widehat y}{2}
    + x^{\mathsf T} Q(s)y\pmod 2\right).
$$

A single Q of integer polynomials in the bits, each of total degree at most two, works for **all** s and all x,y in the corresponding radical. Here y in the left hand pairing denotes the class of y under the fiber's base map. The theorem proves that X exists, that the integer numerator is even and that every choice of X gives this value. The statement covers an affine section of the first pairing, with the independent entries of C as the bits, as a special case. It does not require the first pairing to be a surjective parameter.

## Inputs and proof

Each fiber supplies the arithmetic model in [Selmer.md](Selmer.md). In addition, `Hessian.WittData` requires a common signed cochain family Dₛ of the form D₀ + 2 ∑ⱼ χ̂ⱼ(s) Hⱼ for finitely many binary linear characters and fixed additive operators. The source and target groups can be infinite. The chosen lifts of the input basis have constant kernel coordinates. A fixed inverse is a left inverse on the complementary block at zero and annihilates each eliminated residual. Fixed additive row tests of the residuals agree with the fiber evaluations of Φ on the basis columns. No polynomial description of any pairing or tested matrix is assumed.

* `Nilsson.Selmer.Data.pair_first` proves that Cₛ represents the first pairing via the bit embedding. `Nilsson.Hessian.first_alternating` proves alternation and `radical_pairing` identifies the radical. `Data.radical_iff` and `Data.half_level` use the duality and elimination hypotheses to obtain a four-lift at the fixed integral coordinates. `Data.pair_second_fixed` proves independence of the lift on the radical.
* `Data.residual_moment` evaluates the residual modulo eight on the entire lifted input vector. Splitting each entry into its low bit and twice its integer half gives the carry term in `Data.second_formula`. The formula here is pointwise before any assumptions on parameter variation.
* `Nilsson.Hessian.Signed.eliminated_good` obtains the weighted polynomial expansion of a fixed test at any precision by iterating the complement equation. This works even for columns outside the radical. `WittData.weighted` applies it to every tested entry.
* `WittData.affine` obtains the affine dependence of the low bit from the weighted expansion modulo four. `low_good` gives the weighted expansion of twice its 0,1 lift. Subtracting and dividing by four in `next_quadratic` produces the quadratic next bit. `witt_formula` then combines all the entries.

These results retain the arithmetic cochain, duality and fixed-test inputs. In particular identifying the fixed tests with the actual Cassels–Tate pairing and constructing the affine section by varying twists remain external. No proportion or existence statement for elliptic curves follows from the formal calculation alone.
