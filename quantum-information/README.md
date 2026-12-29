# Quantum information · 29 December 2026

Willy Nilsson, with substantial AI assistance from ChatGPT and Codex in the mathematical exploration, writing and checks. These are proposed proofs offered for independent scrutiny. No priority claim, human peer review or formal certification is claimed.

| Manuscript | Main question | Source |
|---|---|---|
| [What binary tests miss in quantum evolution](binary.pdf) | Can every two-message test miss a failure that three messages detect? | [TeX](binary.tex) |
| [How entanglement orders quantum channels](order.pdf) | How often can one device reproduce another, and can entanglement measure that probability? | [TeX](order.tex) |
| [One maximally entangled input for every Rényi order](channels.pdf) | Can a common input witness an unbounded gap against separately regularized minima at all orders? | [TeX](channels.tex) |
| [How much entanglement of formation can a small correlation hide?](formation.pdf) | What is the leading term at each mutual information budget? | [TeX](formation.tex) |
| [The entanglement cost of states close to white noise](cost.pdf) | Can preparation remain expensive as a system approaches white noise? | [TeX](cost.tex) |
| [An additive comparison for the regularized relative entropy of entanglement](comparison.pdf) | How small can the joint quantity be given the marginal values? | [TeX](comparison.tex) |
| [Collective simulation and exact parallel recovery](repetition.pdf) | How does the best simulation error behave under joint decoding? | [TeX](repetition.tex) |

Each TeX file is self-contained. The papers share some arguments. The channel and cost papers and the sharpness examples in the additive comparison depend on recent preprints identified in their references. The binary counterexamples and finite entanglement tests can be read independently of those inputs. The [reference index](references.tsv) identifies the cited records and the drafts using them. Its metadata checks do not verify the cited proofs.

The [revision history and diagnostic index](HISTORY.md) links the initial public snapshot, identifies prior results and describes the expanded proofs in the first two papers. The new checks were also run separately with Python 3.12.8 and NumPy 2.2.6. Use `--same-logs` on the recorded platform to require byte-for-byte agreement in every available test log.

## Reproduce the checks

From this directory, before recompiling any files, run

~~~sh
shasum -a 256 -c SHA256SUMS
python3 replay.py --tests-only
python3 replay.py --same-text --verbose
~~~

The last command includes the tests and builds each draft three times in a fresh temporary directory. The strict comparison uses Poppler's pdftotext and may depend on the TeX distribution. Use `python3 replay.py` to run the full build with a report of any text differences. Set `PDFLATEX` to an executable path if needed. The release was checked with Python 3.13.5, NumPy 2.3.1, Node 22.17.0, TeX Live 2026 and Poppler 25.07.0. TeX packages used are amsmath, amssymb, amsthm, geometry, hyperref and xcolor. Node is optional for the calculator check.

- [Operator and coding checks](check_baseline.py), [information and channel examples](check_new.py), [constants and partial transpose tests](check_sharp.py) and [exact identities](check_exact.py).
- [Binary comparisons](check_binary.py) and [collective simulations](check_parallel.py), including exact integer brackets at 752, 1,344 and 3,204 uses for three different examples.
- [Two-signal calculator](compare.html) and [decision checks](check_compare.cjs). Open the HTML locally. It works offline.

The scripts check finite examples and individual identities. The universal and asymptotic results depend on the written proofs. No workflows or services are required. The repository's root verification manifest is separate from these checks.
