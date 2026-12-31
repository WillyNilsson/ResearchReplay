# Selmer cochain Hessian and joint prescription

**Main result.** [Nilsson.Hessian.joint_signed](Nilsson/CochainPrescription.lean) starts with signed cochain operators, a fixed linear test, first-pairing data on the original spaces and arithmetic models of the switches and Selmer fibers. It proves simultaneous prescription of the first pairing and every needed higher digit. It derives the mixed differences, weighted bounds, divisibility of the selected entries and all high ranks. The initial parameter may have an arbitrary pairing.

This is a conditional sufficiency result for `thm:allsha` at depth $q=L+2\ge 2$. The source is `research-notes/historical-problems/selmer-patterns/selmer.tex` at `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`, §§6–8, especially lines 2662–2773, 2929–2961 and 3052–3168. The namespace below is `Nilsson.Hessian`. The proof uses the [uniform random-subspace lemma](Ramsey.md), the [weighted and digit arguments](Weighted.md) and the [whole-group deduction](Selmer.md).

## Scope and quantifiers

Assume `Digits.TensorInverse` and fix a finite family of ordered `Selmer.Plan` objects. In a plan the coordinate indexed by $i$ has desired order $2^{d_i+1}$, with the order bounds, sorting and fixed-point-free pairing of equal exponents required by the plan. Lean chooses a dimension threshold. For every family of finite binary spaces $W_t$ above that threshold, take the full control space $C=\prod_t\operatorname{Alt}(W_t)$ and an original `Source` for each twist. The hypothesis `First` identifies the first variation on that source with the corresponding component of each control. Lean then chooses a single family of linearly independent tuples $\omega_t$ of the required sizes.

For those tuples supply a finite bit set, a family `Y` of `Selmer.Fiber` objects over the bit assignments, a linear map $f$ from the full controls to the bits, the switch data for each twist, and `EntryData` for every strict upper entry. The precise conditions are described below. The conclusion produces **one control** $A$ such that `Plan.success` holds for every `Y (f A) t`. In particular, the whole group is isomorphic to the prescribed product, its quotient to the product of two copies of the paired half, and the specified quotient map is injective.

The intermediate [joint_cochains](Nilsson/CochainRealization.lean) takes a map from the allowed controls only. It needs the prescribed strict upper triangle modulo two at zero and the residual comparison at zero. Its conclusion uses one allowed control. The map into the bits need not be onto. `EntryData.restrict` and a basis of the allowed controls give a bit chart for its image.

## The Hessian calculation

* [SignHessian.lean](Nilsson/SignHessian.lean) groups the rows by their varying characters. A `Rows` object consists of finitely many binary linear characters $\chi_j$ on $C$ and mod-two operators $H_j$. It gives $L_A=\sum_j\chi_j(A)H_j$ and $N_{AB}=\sum_j\chi_j(A)\chi_j(B)H_j$. Theorems `Rows.symm` and `Rows.diag` prove symmetry and $N_{AA}=L_A$. In the integral operator the fixed sign and minus sign are absorbed in the coefficients. `Column.sign_face` derives the integral linear and mixed terms on a square using the binary carry identity. The two directions may coincide.
* [LiftSquare.lean](Nilsson/LiftSquare.lean) proves `Column.lift_square`. The lift keeps its kernel coordinates fixed, an inverse at the origin is a left inverse on the complementary summand, and applying it to every eliminated residual gives zero. These equations force the lift at the fourth vertex to have the form $x_0+2a+2b+4c$, with the two edge lifts $x_0+2a$ and $x_0+2b$.
* [CochainSquare.lean](Nilsson/CochainSquare.lean) proves `edge`, `square` and `Column.obstruction` for `eq:obshess`. When the four residuals are divisible by four, reduction gives $D\bar a=L_A\bar x_0$ and $D\bar b=L_B\bar x_0$. The mixed difference of the residual divided by four reduces to $N_{AB}\bar x_0+L_A\bar b+L_B\bar a+D\bar c$. The fixed test kills the last term. The scalar output is $2M$ at precision $q+1$, so `recover` gives even $M$ and the reduction of the integer half $M/2$. This works at every precision $q+1\ge 3$.
* [SwitchHessian.lean](Nilsson/SwitchHessian.lean) constructs `Frame.b` before choosing the tuples. A linear section $S$ of the old differential on its range, extended to the full target by `inverse_on_range`, determines the bilinear expression

$$
 b(A,B)(y,x)=\operatorname{test}_y
 \big(N_{AB}w(x)+L_A S L_B w(x)+L_B S L_A w(x)\big).
$$

Here $w$ gives the normalized old kernel representatives. `Frame.b_symm` and `Frame.b_diag` prove symmetry and the first-variation diagonal, which is $A_t$ by `First`. The formula is defined on **all** vectors and directions. The choice of $S$ matters only outside the comparison proved in `Switch.hessian`.

* [HessianCoordinates.lean](Nilsson/HessianCoordinates.lean) gives the coordinate version `Frame.coordinates` of `eq:hessian`. For any basis of the original space and ordered basis of the joint controls, the matrix of $b$ is the entrywise product of the first-variation matrices plus a matrix of alternating forms on the joint controls. `triangular_polar` constructs a quadratic refinement of each remainder via the strict upper triangle. Under `First` this is exactly the $A_t\circ B_t+\mathcal Q(A,B)$ expression with output row $y$ and input column $x$. This route obtains the Hessian directly from the cochain square. It does not construct an absolute formula for the values of the second pairing in `eq:witt`.

## Simultaneous switches

`Source` requires the old normalized representatives to cover the kernel of the old mod-two differential. It assumes that $L_A w(x)$ is in the image of that differential if all its old row tests vanish. This is the old lifting-to-four input. It has no higher-pairing hypothesis.

`Switch` specifies the new differential in common coordinates, the subspace of target rows with zero switched components, and the invisible changes of local auxiliary coordinates. The old joint localization map on kernel classes is onto. Reciprocity pairs the complementary local coordinates of a new cocycle trivially with all old localizations. The two conversion rules permit changing local representatives at zero local class. The new cocycles have zero old local coordinates. The coefficient operators have zero switched rows and ignore the auxiliary changes. These are precise linear hypotheses on the local comparison.

`Switch.kernel_old` uses reciprocity and surjectivity to remove every complementary coordinate simultaneously. `Switch.retained` identifies the surviving old classes with the common localization kernel. `Switch.solvable` and `Switch.compare` correct an old solution at every switched prime by subtracting one old kernel vector. `Switch.lift_independent` shows that testing on a row killed by the direction removes the ambiguity of the new solution. `Switch.hessian` combines this with `Column.obstruction`. Only the input needs a lift. The output row can be elementary, as required in §8.2.

## Integral inputs and elimination

For each tested entry the hypotheses of `EntryData` in [EliminatedEntry.lean](Nilsson/EliminatedEntry.lean) concern the actual operator and lift before applying the scalar test.

1. The source and target are additive groups with reduction maps to the common mod-two spaces. A target with zero reduction is twice another element. Cancelling four in an equality determines the reduction. `joint_signed` also requires the source killed by $2^{L+3}$.
2. The operator at zero reduces to the switched differential. The integral operator varies as $D(s)=D(0)+2\sum_j\widehat{\sigma_j(s)}H'_j$ for linear bit characters. The $H'_j$ reduce to the old $H_j$ and the characters agree with the old ones along $f$. An arbitrary constant sign is permitted in each integral coefficient.
3. The eliminated lifts differ from the zero-parameter lift only in a fixed complementary subgroup. The inverse block at zero is a left inverse there and kills the eliminated residuals. Its reduction splits the switched differential on its image. The initial input reduces to its old representative up to the invisible local changes.
4. An additive output map to $\mathbf Z/2^{L+3}$ sends the actual residual to $2M$. Its reduction kills the new differential and agrees with the old row test on the unchanged target. This last agreement is an explicit compatibility requirement on the chosen extensions of the arithmetic functionals.
5. For the selected columns, the abstract residual in each relevant fiber maps additively to the untested cochain residual on that column. The full theorem requires this for assignments $f(A)$ only. The maps may depend on the assignment and entry. The usual inclusion of the residual block into the full target is sufficient.

[CochainWeights.lean](Nilsson/CochainWeights.lean) proves `factor_good` for twice a linear bit and `Column.good` for the entire tested residual. Its finite geometric iteration approximates the eliminated lift with error divisible by $2^k$ after $k$ steps. Scalar testing at precision $L+3$ makes the expansion exact. This proof allows infinite cochain groups.

[ShiftedEntry.lean](Nilsson/ShiftedEntry.lean) proves `EntryData.variation` even for directions that change the first pairing. `extend_upper` extends prescribed changes on the chosen tuples to full alternating controls. `EntryData.translate` uses `series_inverse` to rebuild the inverse block at this new starting parameter. `first_lift` then uses alternation, sorting and the fiber duality argument to get a four-lift at the starting parameter. `EntryData.initial_four` allows a change of integral representative. `EntryData.unchanged` propagates divisibility modulo four in every allowed direction. `EntryData.selected` supplies all three inputs of `Weighted.joint_controls` on the selected entries, including the mixed differences on elementary rows.

## External tasks and verification

The arithmetic construction of the sources, the affine family of twists, the available simultaneous switching primes, the local reciprocity and conversion inputs, the normalized cochain models and their comparison with the actual Selmer fibers remain external. In particular the proof assumes the arithmetic first-pairing formula and the existence of compatible fixed test maps. It does not establish a positive lower proportion of curves, the necessity argument, or the arithmetic case $q=1$. The argument uses the explicit analytic-to-partition-rank implication `Digits.TensorInverse`. No rank, evenness, weighted expansion, mixed derivative or success of any plan is assumed by `joint_signed`.

From the project directory, `lake build Nilsson.CochainPrescription` builds all ten modules with the shared pinned dependencies. The main declarations, including `joint_signed`, `joint_cochains`, `Frame.coordinates`, `Switch.hessian` and `Column.obstruction`, were checked with `#print axioms`. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`.
