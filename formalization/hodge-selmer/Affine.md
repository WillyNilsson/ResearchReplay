# Affine tori and late obstruction orders

Source `gln-research/hodge/affine-waves/curves.tex` at `957cca67fb07f643250f0ca341704e6d008496ef`, labels `th:arblate`, `th:latefull` and `eq:mixedlate`. All declaration names below are in `Nilsson.Affine`. Build the complete dependency chain with `lake build Nilsson.AffineWitness`.

## Models and hypotheses

The paper assumes m ≥ 2. Lean uses indices in `Fin m`, so j in the formulas here corresponds to j+1 in the paper. `Letter.o` is the constant parameter. `Letter.u i` is the parameter numbered i+1. The axes `g j` and `k i` in the tangent chain model refer to the horizontal and central generators, and also to the tangent directions f and h when used as the second index.

* `AffineCells` works over any commutative ring R. `cycle_iff` computes the kernel of the actual tangent boundary. `faces_eq_ker` computes the span of all degree-two face boundaries with arbitrary tangent coefficients. `normalEquiv` identifies the quotient `TangentH1 R m` with the independent coordinates `Normal R m`. `tangent_free` and `tangent_rank` give freeness and rank 2m²+2m. The rank statement requires the strong rank condition, which holds over ℤ and ℚ.
* The lifting problem uses rational coefficients. `AffineWords` and `AffineShears` define the exterior power `D m`, the span filtration by at least r+1 tangent factors, the actual shear actions on all parameter and tangent basis letters, and the sum `boundary` of generator differences on `Chain m`. The two-component chain has one D-valued row for each generator.
* `AffineBridge` projects by extracting the coefficient of all parameters. `project_surjective` realizes arbitrary tangent chains. `ClassLift P q` requires an actual D-valued chain whose projection is a tangent cycle in homology class q and whose boundary satisfies P. No auxiliary restriction is made on the representative of q.

## Exact conclusions

For every rational cubical tangent homology class q and every r ≥ 2, `class_page_iff` characterizes a lift with boundary in filtration r. Write J for the horizontal block. Write d and b for the g-to-h and k-to-f blocks. The tests on the normal coordinates are

1. d(j,i) = b(i,j) when i = 0 or i = j+1, the equations of `eq:mixedlate`.
2. J is symmetric. The cycle condition already forces J(j,j) = 0 unless j+1 = m.
3. J(j,t) vanishes when `depth j t < r`. Depth is j+1 for t ≥ j and j−t for t < j. Thus the two tests on an off-diagonal symmetric entry j < t require r ≤ j+1 and j+r ≤ t, with the last diagonal available exactly for r ≤ m.

`class_full_iff` characterizes a lift with zero boundary by the mixed equations and J = 0. The stronger representative statements `page_iff` and `full_iff` work for every exterior chain with only changes of coefficients in filtration one. `stable` identifies the two problems once r > m and r ≥ 2.

`recurrence` in `AffineLadder` is proved by pulling back determinant coordinate functionals on the full exterior power. Missing parameters are replaced in their original slots, fixing the sign convention. `obstruction` follows by iterating the recurrence from a missing predecessor or a repeated factor. `AffineCorrection`, `AffineHead` and `AffineSurvival` construct corrections directly for the group actions. In particular `arbitrary_late` and `pair_survival` prove both directions of the sharp bounds on every nonzero rational multiple of the corresponding chains. `AffineVertical`, `AffineFill`, `AffineProjection` and `AffineRelations` handle all remaining terms, including the unused vertical coordinates. `AffineTests` and `AffinePage` establish necessity and sufficiency on arbitrary chains.

`AffineWitness` includes the explicit real coordinate test `WaveTest`. It sets the skew differences of J and each surviving d(j,i)−b(i,j)−τᵢJ(i,j) equal to zero. `wave_class_iff` proves equivalence to the filtration-two lift assuming each τᵢ is irrational, a weaker hypothesis than joint rational independence with 1. `whole_wave_iff` identifies full lifts with this coordinate test plus J = 0 for arbitrary τ. `lift_final` proves survival through precisely page m on the quotient for each nonzero rational multiple of the final diagonal when m ≥ 2. `strict_drop` finds a homology class with a lift through r and none through r+1 whenever r ≥ 2 and either 2r ≤ m or r = m.

## Remaining comparisons

These are filtered-chain and cubical homology results. The manifold construction, comparison to ordinary homology with local coefficients, spectral sequence and its differential maps, identification of the real coordinate test with the geometric wave in exterior-square coinvariants, geometric lifting criterion and integral realization of signed balanced curves remain outside these statements. This checkpoint does not compute the page dimensions or establish the effective-curve assertion.

