# Minimum spherical null designs and extremal Veronese circuits

[Read the paper](null.pdf) · [LaTeX source](null.tex) · [Finite checks](check.py)

How few points on a sphere can carry nonzero real weights such that the weighted sum of every polynomial through degree `t` is zero, if the points must span an affine space of dimension `d`? Hirao, Imamura, Nozaki, Sawa and Tamaru [ask this on page 23](https://arxiv.org/pdf/2611.16178v1#page=23). They also ask about equal absolute weights. This is a modern question that came up while studying Matthew Stewart’s distance identities.

For `t ≥ 2` and `d ≥ 2` both minima are the same.

| Affine rank | Minimum |
| --- | --- |
| `d + 1 = 3k` | `2k(t + 1)` |
| `d + 1 = 3k + 1` | `2k(t + 1) + 2t − 2` |
| `d + 1 = 3k + 2` | `2k(t + 1) + 2t` |

For degree one the minima are `d + 2` with arbitrary weights and the next even integer at or above `d + 2` with signs. For affine dimension three and `t ≥ 2` the answer is `4t`. At degree three, two parallel regular hexagons with alternating signs in each and opposite signs vertically attain the minimum of twelve.

## Contents

* Sections 2–4 derive the lower bound on each component, treat the three-dimensional case by duality on a curve and give constructions.
* Sections 5–6 classify equality. In dimension three the configurations are reduced complete intersections of degrees `2, 2, t` with all points real. There is an explicit test for equal magnitudes of the weights.
* Section 6 also proves a geometric classification in every rank over any field. For degree at least three, sharp Veronese circuits are assembled from samples on rational normal curves by canceling common points. The quadrics through the surviving points recover the curve components and the canceled nodes. On spheres, finite Blaschke products describe the equal-magnitude samples.

The unrestricted circle result, the general tensor dimension estimate, the numerical Veronese bound, the Hilbert-function criterion and the single-curve examples have precedents. See [Hirao et al.](https://arxiv.org/abs/2611.16178), [Lovitz and Petrov](https://arxiv.org/abs/2103.15633), [Li and Liu](https://arxiv.org/abs/2606.24349) and the paper’s references. The classification addresses abstract configurations. Placing such an exchange in a particular existing design is a separate problem.

Run `python3 check.py` with standard Python 3.8 or later. This checks finite instances of the component count, exact polynomial cancellation, ranks and the two-hexagon Jacobian. These checks illustrate the proof. To build the PDF use `latexmk -pdf null.tex` with TeX Live.

Research draft by Willy Nilsson with substantial AI assistance. No priority claim, independent peer review or formal verification.
