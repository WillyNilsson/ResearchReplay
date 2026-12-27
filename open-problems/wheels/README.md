# Multiple Borsuk covers in three dimensions

**Research draft for independent review. We make no claim of priority.** Literature searches are incomplete.

[Manuscript](wheels.pdf) · [LaTeX source](wheels.tex) · [Source checks](literature.md) · [Formal declarations](lean/axioms.txt)

Prepared for Willy Nilsson, December 2026. AI-generated research draft for expert review.

## Questions and claims

[Hujter and Lángi](https://arxiv.org/abs/1206.0892v2) asked two of the questions treated here in a 2012 preprint published in 2014. Both concern the diameter graph of a finite subset of three-dimensional Euclidean space. Two points are adjacent when their distance is the diameter of the set.

- **Problem 1.** Their proposed implication holds. The fractional Borsuk number is four precisely when four points form a regular tetrahedron of full diameter. In its absence seven sets of strictly smaller diameter cover every point at least twice. This is sharp for a regular pentagonal pyramid with unit lateral edges and base of diameter one. More generally the sharp universal bound on the number of sets in a k-fold cover is ⌈7k/2⌉.
- **Problem 3, including the Vázsonyi-critical case.** Both proposed implications fail. For each odd h ≥ 5 the construction in Section 7 gives infinitely many finite configurations with exact symmetry group D_h, Borsuk number four, and no generalized Mycielskian of any odd cycle as a subgraph. Every configuration has 2n−2 diameters, minimum diameter degree three, and every proper subset of s ≥ 4 points spans fewer than 2s−2 diameter edges.
- Problem 2 concerns a different symmetry group. A recent preprint by [Pullagurla](https://doi.org/10.5281/zenodo.24864361) reports its negative resolution.

There are further results in the paper. The sharp seven-set double cover holds for arbitrary bounded sets of positive diameter provided the **closure** contains no regular tetrahedron of full diameter. Excluding also the five-spoked wheel gives the sharp fractional upper bound 10/3. In the finite case the latter bound has denominator three, and ten sets suffice for a triple cover. The same triple cover is proved for infinite sets when the diameter graph on the closure has a finite four-chromatic subgraph, or when that graph is triangle-free. For the remaining infinite cases the fractional statement alone is claimed at this threshold. The triangle-free bound is ⌈19k/6⌉. If there are no odd cycles, 2k+2 sets suffice. Another result identifies the fractional parameter exactly with the supremum of fractional chromatic numbers of finite induced subgraphs of the diameter graph on the closure.

## Formal verification

The finite positive answer to Problem 1 is proved in Lean, including the Euclidean geometry. The main declarations use an arbitrary finite set in EuclideanSpace ℝ (Fin 3) of positive diameter. Covers are indexed, allow repetitions, and require every member to have strictly smaller metric diameter. The theorem statements and printed definitions are in [axioms.txt](lean/axioms.txt).

- [Main.lean](lean/Wheel/Main.lean) proves the fractional equivalence, the sharp double-cover criterion, the k-fold upper bound for sets without the tetrahedron, equality at 4k in its presence, and the bound ⌈19k/6⌉ without a diameter triangle.
- [Sets.lean](lean/Wheel/Sets.lean) identifies the finite covering problem after scaling with graph multicoloring. [Finite.lean](lean/Wheel/Finite.lean) proves the graph statements.
- [Exterior.lean](lean/Wheel/Exterior.lean) proves odd-cycle separation directly from the three-dimensional diameter constraints. [Cone.lean](lean/Wheel/Cone.lean) through [OddRing.lean](lean/Wheel/OddRing.lean) develop the inner-product and determinant proof described in Appendix A.
- [Orth.lean](lean/Wheel/Orth.lean) proves the four-cycle exclusion inside any neighborhood. [TriCover.lean](lean/Wheel/TriCover.lean) handles diameter triangles.
- [Walk.lean](lean/Wheel/Walk.lean), [Short.lean](lean/Wheel/Short.lean), [Modulo.lean](lean/Wheel/Modulo.lean) and [Reduction.lean](lean/Wheel/Reduction.lean) reduce the remaining case to a 27-vertex template. The six rows of colorings are certified with ordinary Lean kernel reduction. A separate [Python check](check_template.py) verifies the table printed in the manuscript using integer set operations.

The Lean project does not cover the sharp examples, the ten-class bound, the compact extensions, the general fractional formula, or the symmetry construction. Those are written mathematical arguments. A second AI reviewer checked the manuscript through Section 7, with attention to the meridian order and limiting cases in the compact triangle argument.

## Reproduction

Run the independent table check in this directory.

    python3 check_template.py

The formal project uses Lean 4.28.0 and the pinned mathlib revision in [lakefile.toml](lean/lakefile.toml). With its dependencies installed, run the following in the lean directory.

    lake build Wheel
    lake env python3 verify.py

The supplied [Lake log](lean/lake-build.txt) uses locally staged dependencies. The [replay log](lean/replay.txt) records fresh compilation with warnings treated as errors and kernel replay of the project. The 12 named results report only propext, Classical.choice and Quot.sound.

