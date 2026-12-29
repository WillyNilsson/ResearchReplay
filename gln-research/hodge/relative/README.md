# Two outer perverse degrees in relative Chow motives

**Willy Nilsson** · Research draft developed with substantial AI assistance

[Read the paper](relative.pdf) · [LaTeX source](relative.tex) · [Finite checks](check_relative.py)

For a projective map $Y\to X$ with smooth connected source write $d=\dim(Y\times_XY)-\dim Y$. A projective family of surfaces with all fibers of dimension two has $d=2$. The question is whether the splitting seen in perverse cohomology can be realized by algebraic cycles that satisfy the projector equations modulo rational equivalence.

The proposed proof constructs the two outer Lefschetz strings for any $d$. It uses the two highest relevant Borel–Moore homology groups to prove injectivity for projected divisor correspondences, including on singular supports. That gives three consequences.

- For $d\le2$ it constructs a grading and projected Lefschetz isomorphisms in relative Chow motives. The resulting perverse truncations are functorial for all Chow correspondences between these presentations and their summands.
- Under a further dimension bound on proper subsets, it separates all strict supports. This applies to every equidimensional surface fibration. Applications include strong motivic intersection complexes of threefolds in positive characteristic and fully faithful extension of fixed-degree pieces of surface motives from function fields of curves.
- Between members of the outer strings of the same effective degree the realization on Chow morphisms is an isomorphism onto the arithmetic morphisms after extending coefficients. There is also a rational Hodge module version over the complex numbers. The outer Chow objects and the specified proper-support objects of a fixed effective degree generate a semisimple abelian category after taking sums and summands.

The paper works with rational cycles, geometric étale cohomology at invertible primes, and Betti cohomology over the complex numbers. It uses classical results and has no dependency on the recent arithmetic archives. The argument does not provide a functorial choice of complements. Separating arbitrary middle supports for defect two would already imply the Lefschetz standard conjecture on threefolds, as explained by the cone example.

The source cites the overlapping results of Corti–Hanamura, de Cataldo–Migliorini, Müller-Stach–Saito, Rastogi–Vaish and others. No priority claim is made. Literature searches and AI-assisted checks are incomplete. This draft has no external peer review.

Run `python3 check_relative.py` with SymPy installed. It checks 48 exact two-channel matrix models of the self-dual orthogonalization and 31,487 integer cut inequalities. These tests cover the algebra in the specified examples only. They cannot verify the sheaf or Chow arguments.
