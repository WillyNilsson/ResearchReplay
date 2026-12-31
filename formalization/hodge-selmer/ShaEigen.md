# The squareclass in a residual eigenline

The source is `research-notes/historical-problems/selmer-patterns/selmer.tex` in WillyNilsson/ResearchReplay at `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`. The target is [`eq:evaleigen` in `sec:quaternary`](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L1678-L1790), with the application to [`eq:ctbits` in the proof of `thm:shabase`](https://github.com/WillyNilsson/ResearchReplay/blob/2da74a88ff8fc46bc67cbf6aa111aa5d31206035/research-notes/historical-problems/selmer-patterns/selmer.tex#L1478-L1600). The namespaces are `Nilsson.ShaBase` and `Nilsson.ShaBase.Pencil`.

## Local theorem

Let B/k be a finite separable field extension, θ a power-basis generator, g its minimal polynomial and α in B. Let K be an extension of k equipped with the **unique** k-embedding f of B into K. Take R an integrally closed Henselian local domain with fraction field K and residue field κ of characteristic different from two. The degree and residue field cardinality are unrestricted. The symmetric matrix A in the power basis represents

$$
 (u,v)\mapsto\mathrm{Tr}_{B/k}(\alpha uv / g'(\theta)).
$$

`Pencil.Model` supplies two integral matrices T,G and an invertible K-matrix D. It assumes that det G is a unit and that, after mapping entries to K,

$$
 G=D^t A D, \qquad D T=M_\theta D,
$$

where Mθ is multiplication by θ. Thus these are coordinates of a θ-stable, unimodular lattice for the trace form. Self-adjointness, integrality of f(θ), and the characteristic polynomial identity follow in Lean.

Write bars for reduction modulo the maximal ideal and h for the characteristic polynomial of the reduction of T. `Pencil.Model.evaleigen` proves that for **any** simple root t of h and **any** nonzero vector z with T̅z = tz,

$$
 \operatorname{IsSquare}(f(\alpha))\quad\Longleftrightarrow\quad
 \operatorname{IsSquare}\big(h'(t)\,z^t\bar Gz\big).
$$

`Pencil.Model.readout` uses only separability of h in addition to the field, model and uniqueness inputs. It proves existence and uniqueness of t, existence of a nonzero eigenvector, nonvanishing of the tested value for every such eigenvector, and equality of the resulting binary bit with the square test in K.

## Derivation

* `Pencil.supported` proves that evaluation of an eigenvector at every other embedding vanishes. The trace expansion then gives the quadratic value on its eigenline over an algebraically closed extension. `Pencil.row_embedded` descends this identity to an arbitrary extension field. `Pencil.coord_ne` uses nondegeneracy of the trace matrix to prove that the surviving coordinate is nonzero. `Pencil.evaluate_first` proves the exact identity with f(α) times that coordinate squared.
* `Pencil.projection` constructs a projection numerator from the characteristic polynomial divided by X − t. `Pencil.line` bounds geometric multiplicity by root multiplicity. `Pencil.nonisotropic` applies the projection numerator and its adjointness to exclude a zero quadratic value on a simple eigenline.
* `Pencil.lift_vector` uses Hensel lifting for a simple root. It divides the residue vector by the derivative, lifts the resulting coordinates, then applies the projection numerator over R. The resulting integral eigenvector reduces exactly to the original vector. `Pencil.square_residue` uses integral closedness and Hensel lifting of a square root of a unit. `Pencil.transfer_value` combines these steps without assuming a compatible lift of z.
* `Pencil.Model.embedding` constructs a k-embedding from a lifted root. Uniqueness identifies it with f. `Pencil.Model.generic_test` transfers the characteristic-zero or positive-characteristic field identity through the basis change D.

## Scope of the application

`Nilsson.ShaBase.eigen_ctbits` starts with all the global and local inputs of [`quartic_ctbits`](ShaKummer.md), together with a Henselian integrally closed local ring for each Kₚ and the residue characteristic condition. It returns one nonscalar α of square norm and the unique family of embeddings with the pairing formula. For that same α, at every selected place, every power basis and every compatible model with separable reduction, it gives the residual reading described above. No identification of a supplied residue bit with the local squareclass is assumed.

This leaves open the existence of the normalized global Galois data, construction of the required lattices from the different and even valuations, separability of the chosen reductions in the arithmetic family, the density and height estimates, and the remaining inputs listed in [ShaKummer.md](ShaKummer.md). It does not by itself prove `thm:shabase`.

## Reproduction

Lean 4.36.0 and Mathlib v4.36.0, from the project root.

```bash
lake build Nilsson.ShaEigenCt
```

All eleven modules built, with 4,423 Lake jobs including cached dependencies. The axiom audit on the 42 theorems returned only `propext`, `Classical.choice` and `Quot.sound`.
