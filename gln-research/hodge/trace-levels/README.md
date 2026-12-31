# Trace-class lifts and the Hodge filtration

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Paper](levels.pdf) · [LaTeX source](levels.tex)

The proposed result concerns the image of algebraic K-theory with discrete operator coefficients in periodic complex K-cohomology of a smooth projective complex variety.

* For any ideal containing a Schatten class and missing the weak Hilbert–Schmidt ideal, the image in degree i consists of the integral topological K-classes whose rational Chern character has Hodge level at most −i. This includes all torsion. In degree zero it means precisely the Hodge condition.
* For varieties with a model over the algebraic numbers there is a formula for all larger ideals as well. If the ideal contains the weak Schatten class of exponent 3k−1 and misses the one of exponent 3k+2, the allowed level is 2k−i.
* For any smooth projective complex variety and any ideal between two finite Schatten classes, Theorem 6 describes the remaining obstruction by a specific map on cyclic homology. We give an absolute differential criterion for lifting and an elliptic example distinguishing the level of a vector from the level of a Hodge substructure.

The order of the comparisons matters. We compute the periodic character on an ambient pair, use excision in periodic theory, and only then pass to the obstruction in the ordinary cyclic theory of the split fibre.

The proof uses the companion drafts on [Betti comparison](../betti/), [rapid operators](../rapid-homology/), [negative degrees](../decay/) and [positive degrees](../positive/). It gives a route to the trace-class image without assuming the full Deligne comparison in [Hexagon 2612.11875](https://hexagonmath.org/abs/2612.11875v1). The coefficients are infinite dimensional. The ordinary Hodge conjecture remains open.

Build with `latexmk -pdf levels.tex`. Run `python3 checks.py` for checks of the grading, filtration, thresholds and cubic calculation. These tests do not check the comparison theorems. A separate AI audit found no substantive gap. Independent expert review is needed. No priority claim.
