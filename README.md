# Mathematical manuscripts and reproducible checks

**[GLn-inspired mathematics](gln-research/)** · [Four-site inequality](gln-research/crossing/SharpCrossing.pdf) · [Five-site networks](gln-research/applications/five-point/) · [Hodge estimates and arithmetic](gln-research/hodge/)

**[Quantum information · seven research drafts and checks](quantum-information/)** · [Binary tests and quantum evolution](quantum-information/binary.pdf) · [Entanglement and channel order](quantum-information/order.pdf)

**[Open problems and related results](open-problems/)** · [Public version history and private working dates](open-problems/HISTORY.md)

**[Banach geometry and finite Ramsey theory](banach-geometry/embeddings/)** · [Mixed-norm classification](banach-geometry/embeddings/papers/patterns.pdf) · [Sharp bounds for mixed Lebesgue targets](banach-geometry/embeddings/papers/suffix.pdf) · [Finite-depth sequence targets](banach-geometry/embeddings/papers/levels.pdf)

[Markov type and martingale type](banach-geometry/embeddings/papers/separation.pdf) · [Maximal Markov type](banach-geometry/embeddings/papers/maximal.pdf) · [Quantile criterion](banach-geometry/embeddings/papers/quantile.pdf)

[Linear and metric KS inequalities](banach-geometry/embeddings/papers/ks.pdf) · [Cotype and universality](banach-geometry/embeddings/papers/endpoint.pdf) · [Lipschitz surjections](banach-geometry/embeddings/papers/simplex.pdf) · [Density Ramsey theorem](banach-geometry/embeddings/papers/lines.pdf) · [Monochromatic or rainbow](banach-geometry/embeddings/papers/canonical.pdf)

[Six earlier nonlinear geometry drafts](banach-geometry/) · [Uniform and coarse universality](banach-geometry/papers/universality.pdf) · [Net distance zero](banach-geometry/papers/nets.pdf)

**[Research notes and review history](research-notes/)** · [Planar transport](research-notes/01-bourgain/) · [Markov type](research-notes/02-markov/) · [Honeycomb walks](research-notes/03-honeycomb/)

These are AI-assisted research drafts for independent review. **We make no claim of priority for any result.** Literature searches are incomplete. Each project distinguishes formal proofs from written arguments and finite checks.

Willy Nilsson, with AI assistance from ChatGPT and Codex. The [Borel equidecomposition project](proofatlas/borel) contains two research manuscripts and a Lean 4 project with its own [reproduction instructions](proofatlas/borel/README.md#reproduce). The main theorem in Lean proves a conditional deduction from the measurable matching and null-charge hypotheses. The analytic inputs and the full manuscripts have not been formally verified.

- [Exact Borel equidecompositions by null-set compression](proofatlas/borel/paper.pdf) addresses ProofAtlas 466 and develops applications to flows and group actions.
- [Exact Borel equidecompositions over local fields](proofatlas/borel/fields.pdf) uses Hall matchings on finite residue quotients.

[Hodge and Selmer proofs in Lean 4](formalization/hodge-selmer/) include finite rank estimates, the uniform random-subspace lemma, and conditional deductions for Selmer groups, Hodge signs and real characters. See the [proof index](formalization/hodge-selmer/README.md) for precise hypotheses and [verification instructions](formalization/hodge-selmer/BUILD.md) for local replay.

## Finite checks for seven other manuscripts

The root manifest runs the Python checks below. The Lean project runs separately. No GitHub Actions are needed.

| Directory | Manuscript | What the scripts check |
|---|---|---|
| firstbit | A first-bit construction for Schatten bounds on triangle-free graphs | Direct spectra, triangle avoidance, fractional moments and Walsh ranks |
| cycles | Exact Schatten graph bounds on cycles and a weighted substitution law | Angular identities and sampled Hermitian pencils and cyclic representations |
| square | Crossing wires on a square | Signed gate identities, rectangular covers, label copying and dimension recurrences |
| turan | Adding vertices to the cyclic Turán triple system | Optimal links for m through 3, sampling and integer rounding |
| currents | Comparing endpoint laws by preserving probability currents | Exact flow constraints and numerical entropy bounds |
| [proofatlas/pisot](proofatlas/pisot) | Boundary dimensions of Pisot substitution windows from a pair of words | Discrepancy graphs, exact characteristic polynomials, Perron roots and counts through depth 14 |
| [proofatlas/causal](proofatlas/causal) | The two-atom threshold for identification in hierarchical causal models | Rational measurement identities, mixing weights and examples |

The [four earlier ProofAtlas studies](open-problems/earlier/) include the papers corresponding to the Pisot and causal checks. [The Pisot and causal checks](proofatlas/README.md) run on their own with the Python standard library. Run `python3 proofatlas/replay.py` to compare the outputs to the recorded results.

Use Python 3.12 with assertions enabled and NumPy 2.2.6. From a clean checkout run

    python3 -m pip install numpy==2.2.6
    python3 -c 'import json,sys,subprocess; [subprocess.run([sys.executable,c["run"]],check=True) for c in json.load(open("certxiv.json"))["checks"]]'

The graph scripts include floating-point comparisons. The small errors near equality reflect numerical rounding. The programs do not verify the general analytic arguments, limiting steps or prior-art claims.
