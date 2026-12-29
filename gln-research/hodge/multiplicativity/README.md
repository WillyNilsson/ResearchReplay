# Local and global products for perverse filtrations

**Willy Nilsson** · Research draft developed with substantial AI assistance

[Read the paper](local-global.pdf) · [LaTeX source](local-global.tex) · [Finite checks](check_examples.py)

Zili Zhang's [Conjecture 1.1](https://arxiv.org/abs/2504.19439v1) asks whether multiplicativity of a perverse filtration on the total space of a proper flat map is equivalent to multiplicativity on every fiber. We propose counterexamples to both directions, with the following sharp ranges. Here $b$ is the dimension of the smooth complex base and $r$ the relative dimension. The source is smooth, and cohomology uses rational coefficients.

| Implication | Holds for every such map exactly when | First counterexample |
| --- | --- | --- |
| Global implies all local | $b\le1$ or $r\le1$ | A pencil of cubic surfaces twisted along an elliptic curve, with $(b,r)=(2,2)$ |
| All local implies global | $b\le2$ or $r\le3$ | A Poincaré line bundle on two elliptic curves, with $(b,r)=(3,4)$ |

Both examples have smooth projective source and base and connected fibers. In the first example, monodromy prevents the offending local products from being seen by global classes. Pullback by a connected étale cover of degree three restores the failure globally. In the second, a mixed Chern class vanishes on each individual curve fiber and gives a nonzero global triple intersection. The same local filtered rings and direct image object can give opposite answers globally.

For projective surface fibrations with connected general fiber, the all-fiber question reduces to triple intersections on transverse threefold slices. The last section uses the [companion Chow paper](../relative/) to give the same criterion for motivic multiplicativity. The counterexamples and the dimension classification are independent of that input. The paper addresses Zhang's general conjecture. His positive results for Hilbert schemes remain intact.

The reference for the formulation is the April 2025 preprint, page 2. Searches of related work are incomplete. No priority claim is made. These are written arguments with AI-assisted adversarial checks and no external peer review.

Run `python3 check_examples.py` with SymPy. It checks the plane configuration, the rank minors in the second construction, polynomial identities, a model Poincaré pairing and 64,680 index triples. It cannot certify the geometric or sheaf-theoretic steps.
