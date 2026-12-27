# Small Schreier graphs and failure of extensive amenability

**Research draft for independent review. We make no claim of priority.** Literature searches are incomplete.

[Read the paper](canopy.pdf) · [LaTeX source](canopy.tex) · [Questions and prior work](literature.md) · [Lean audit](lean/axioms.txt)

Prepared for Willy Nilsson, December 2026. This is an AI-generated research package for expert review.

## Main claims

A finitely generated group can act transitively with rooted ball volume of order $r^2\log^{1+\delta}(2+r)$ and fail extensive amenability, for any $\delta>0$. Theorem A gives the exact threshold for arbitrary nondecreasing upper bounds on rooted ball volume. This addresses the rooted interpretation of [Juschenko, Matte Bon, Monod and de la Salle, Question 1.11](https://arxiv.org/abs/1503.04977v1). The constants depend on the center. The **uniform** polynomial problem, the lattice wobbling question and interval exchanges remain open in this work.

Theorems B–D address questions in [Chaudkhari, Juschenko and Schneider](https://arxiv.org/abs/2212.00348v3).

- An ergodic hyperfinite probability-preserving action can have every orbit fail extensive amenability, with one exponential estimate on inverted orbits valid at every point. The associated full measurable lamplighter fails the Kesten property and skew-amenability. These conclusions answer Questions 5.5, 5.6 and 6.2 and the problem stated at the start of their Section 6.
- A modification makes both inverted-orbit rates depend on the initial point. This answers Question 6.7(1) and the amenable-graph case of Question 6.7(2). The uniform-growth clause remains separate.
- A Polish group can be both amenable and skew-amenable and fail the Kesten property. This answers Question 4.14. For locally generated groups the implication is true, as it is for a walk whose atoms generate a dense subgroup.

The mechanism for the first two results is a potential on finite configurations. Finite projective planes carry a common horizontal action of a Kazhdan group. A single vertical involution reverses the increment of the potential. Its horizontal orbit mean detects occupation at the chosen point and the second moment stays bounded, using orthogonal Walsh rows even for repeated horizontal actions.

## Exact scope of the Lean proof

The included project has two parts.

1. [Walk.lean](lean/Skew/Walk.lean) proves **Skew.counterexample**, the elementary negative answer to Question 4.14 from Section 6.1. It constructs a Hausdorff topological group with an invariant mean as required for skew-amenability, four involutions as a uniform symmetric step law, and an open identity neighborhood $U$. The explicit recursion for the probability of $U^n$ after $n$ independent uniform steps is at most $(7/8)^n$ for every $n$. Thus the limit superior of its $n$th root is at most $7/8$. The proof includes the group topology, the ultrafilter construction of the mean and the exact recursive probability bound. It uses the elementary finite-law formulation. It does not import an abstract definition of the Kesten property for all Borel measures.
2. [Layer.lean](lean/Skew/Layer.lean) proves **Canopy.layer_pin**, the finite matrix estimate at the center of Lemma 2.1 and Proposition 2.2. The hypotheses explicitly include the horizontal approximation bound, the decomposition of the potential increment into layers plus a remainder, and the moment identities. The conclusion bounds occupation mass independently of the size of the finite state space. [Canopy.lean](lean/Skew/Canopy.lean) proves the drift and norm estimates. [Moments.lean](lean/Skew/Moments.lean) and [Orbits.lean](lean/Skew/Orbits.lean) handle Gram matrices, two-orbit symmetry and cancellation. [Walsh.lean](lean/Skew/Walsh.lean) verifies balance and orthogonality for arbitrary binary Walsh rows with the stated hypotheses.

For the matrix estimate one takes the state set to contain the finite support of a real test vector and its horizontal orbit, enlarged by their vertical images. The projected vector is denoted by $g$. Its zero extension outside the horizontal orbit allows the finite state sum. Occupation vectors in the Gram calculation are multiplied pointwise by $g$. The remainder includes the initial block and the seams.

The Lean files do **not** formalize the construction of the graphs or the measured relation, property (T), the deduction of the complete Theorems A–C, the Polish refinement in Section 6.2 or the positive results of Section 6.3. Those arguments are in the manuscript.

## Reproducing the checks

Use Lean 4.28.0 and the mathlib revision pinned in [lakefile.toml](lean/lakefile.toml). From the lean directory with dependencies installed run

    lake build Skew
    lake env python3 verify.py

The verifier compiles all 11 local modules afresh with warnings treated as errors, checks the named theorem dependencies, and replays local declarations through the Lean kernel. See the [build log](lean/lake-build.txt) and [replay log](lean/replay.txt). All named declarations depend only on propext, Classical.choice and Quot.sound.
