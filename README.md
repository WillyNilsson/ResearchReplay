# Finite checks for five mathematical manuscripts

Willy Nilsson, with AI assistance from ChatGPT and Codex. The repository contains finite diagnostics supporting five written proofs. Each folder corresponds to one paper. The root manifest runs all folders. No GitHub Actions are needed.

| Directory | Manuscript | What the scripts check |
|---|---|---|
| firstbit | A first-bit construction for Schatten bounds on triangle-free graphs | Direct spectra, triangle avoidance, fractional moments and Walsh ranks |
| cycles | Exact Schatten graph bounds on cycles and a weighted substitution law | Angular identities and sampled Hermitian pencils and cyclic representations |
| square | Crossing wires on a square | Signed gate identities, rectangular covers, label copying and dimension recurrences |
| turan | Adding vertices to the cyclic Turán triple system | Optimal links for m through 3, sampling and integer rounding |
| currents | Comparing endpoint laws by preserving probability currents | Exact flow constraints and numerical entropy bounds |

Use Python 3.12 with assertions enabled and NumPy 2.2.6. From a clean checkout run

    python3 -m pip install numpy==2.2.6
    python3 -c 'import json,sys,subprocess; [subprocess.run([sys.executable,c["run"]],check=True) for c in json.load(open("certxiv.json"))["checks"]]'

The graph scripts include floating-point comparisons. The small errors near equality reflect numerical rounding. The programs do not verify the general analytic arguments, limiting steps or prior-art claims.
