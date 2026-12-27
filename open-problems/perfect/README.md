# One null set for all dilates of a perfect set

**Research draft for independent review. We make no claim of priority.** Literature searches are incomplete. Prepared with AI assistance for Willy Nilsson.

[Main paper](perfect.pdf) · [LaTeX source](perfect.tex) · [Proof and literature notes](literature.md)

The main paper treats affine images on the line. The proof is self-contained through the principal theorems. The optional final sentence on analytic sets invokes the classical perfect set theorem.

## Results

* Jung and Lai, arXiv:2410.01275v2, Conjecture 4.8, equivalent to Jung, Lai and Mooroogen, arXiv:2412.11062v2, Conjecture 3.4. One null set M has P + λM equal to the real line for every λ ≠ 0, for any given nonempty perfect P. The same M can be taken σ-compact.
* A stronger uniform compact conclusion than the hypothesis of Jung and Lai, Proposition 4.9. Over a compact family of nonconstant affine maps one compact null set meets each image in a set containing a Cantor set.
* The Erdős similarity conjecture for every pattern with uncountable closure. This includes Jung, Lai and Mooroogen, Conjecture 3.1. No claim is made for all countable patterns. In particular the general case of a rapidly decreasing sequence converging to zero is outside these results.
* The null-set conclusions hold for every prescribed Borel measure finite on compact sets of the line.

## Machine verification

The Lean sources in lean/ use Lean 4.28.0 and mathlib revision 8f9d9cff6bd728b17a24e163c9402775d9e6a365. The root file Perfect.lean states the four central results using only standard mathlib notation. The primary theorem names are PerfectCopies.jung_lai, PerfectCopies.uniform_intervals, PerfectCopies.perfect_intersections and PerfectCopies.uncountable_closure. The general-measure results are in Perfect/Compact.lean and Perfect/Sums.lean. Perfect intersections imply the Cantor-subset formulation by the classical perfect set theorem, available for closed perfect sets as Perfect.exists_nat_bool_injection in mathlib.

For a fresh build inside lean/, use an environment with the pinned mathlib dependencies and the leanchecker executable on PATH. The verification script compiles into a fresh temporary directory with warnings as errors and checks kernel replay and dependency reports.

    lake exe cache get
    lake env python3 verify.py

The formal proof uses finite counting arguments for the two small-cost estimates. The paper's appendix explains their relationship to the random-shift proof. The final countable-pattern corollary concerning Cantor–Bendixson rank and the extension to uncountable analytic sets are proved on paper only.

The verification concerns validity of the formal statements. The literature search and historical attribution are separate from that check.

The enclosed [replay record](lean/replay.txt) records a fresh build of all 17 modules with warnings as errors, followed by kernel replay. The audited dependency reports contain only propext, Classical.choice and Quot.sound.

## Related manuscripts

- [A null set for analytic images of a fixed set](analytic.pdf) · [TeX](analytic.tex). One null set in the target meets every uncountable real analytic image of the specified analytic set in a Cantor set. The dimensions are arbitrary. A separate theorem handles smooth bi-Lipschitz maps when one prescribes a countable list of moduli of continuity for the derivative.
- [A Cantor set inside every set of positive measure](smooth.pdf) · [TeX](smooth.tex). Here the diffeomorphism may depend on the target. An explicit Cantor set, and also a sum of any fixed number of sufficiently sparse geometric sequences, fit into every positive-measure Lebesgue measurable set via an increasing C¹ diffeomorphism whose distortion can be arbitrarily close to one.

Both companions are written proofs. The Lean project is for the main paper. The analytic result explains why prescribing the regularity of the derivative changes the answer for Cantor sets. Compile the individual manuscripts with three pdfLaTeX passes.

The original similarity question is [Erdős Problem 120](https://www.erdosproblems.com/120). Rank 453 is a separate ProofAtlas label for the general problem. The [geometric sequences paper](../orbits/) tackles another special case.

See also [Splitting scales and bi-Lipschitz universality](../splits/), which gives a sufficient condition for a compact null set to admit a continuously differentiable image in every set of positive measure, and a separate obstruction to bi-Lipschitz universality.
