# Recovering canonical models from triangulated orthogonals

Willy Nilsson · Research draft with substantial AI assistance · 30 December 2026

[Read the paper](orbit.pdf) · [LaTeX source](orbit.tex) · [Finite checks](check_orbit.py)

## Proposed result

Let the canonical bundle of a smooth proper complex orbifold of dimension at least two be big and semiample. We allow its map to the canonical model to contract subvarieties. Given a nonempty exceptional sequence of vector bundles, form its right orthogonal. Under (H) and (L) of the paper, an ordinary complex-linear exact equivalence between two such orthogonals forces an isomorphism of the canonical models. The reconstruction retains every degree of the canonical ring. It recovers smooth minimal surfaces and, in the ample case, orbifolds including the orders of ramification.

The proof develops the orbit-algebra method of [Lin and Zhang, §§6–12](https://arxiv.org/abs/2612.41236v1). Two evaluations introduce a third tensor factor of large dimension, giving a count that replaces their condition (5.3) on pairs of stabilizers. We allow intrinsic collections on stacks and account for cancellations between consecutive degree-one arrows. The proof only uses the ordinary triangulated equivalence to pass between the two geometric categories.

In particular the argument covers all nonempty exceptional sequences of line bundles on all complex fake quadrics, including the possible negative-curve case. This uses [Cascini–Catanese–Chen–Keum](https://arxiv.org/abs/2501.15589v1) and the cup-product argument of the [Hochschild–Serre paper](../serre-algebra/). The latter paper works with a different algebra and a different trace hypothesis.

The same criterion gives a shorter proof for the ordinary Barlow cases using Lin–Zhang Proposition 18.1, with no separate local calculation at the nodes. In higher dimensions with contracted curves the conclusion concerns the canonical model. Even in the ample case it does not specify the equivalence itself or recover a chosen global cover. The existence of a fake quadric with a negative curve remains a separate question.

## Checks and limitations

Run `python3 check_orbit.py` with Python 3.10+ and assertions enabled. It tests the bar signs on 1,016 parity words and both coefficient cuts on 74,176 insertions. It also checks the necessary lattice patterns for 1,198 even and 649 odd normalized numerical lists with coordinates of absolute value at most 50. These finite checks cannot prove the unbounded statements, decide which lists are exceptional, or verify the sheaf and category arguments.

Build with `latexmk -pdf orbit.tex`. This is a written proof for scrutiny. No priority claim, formal verification or external referee report.
