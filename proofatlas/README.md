# Replay checks for two mathematical manuscripts

Willy Nilsson directed this research project. OpenAI Codex drafted the arguments, ran internal reviews and wrote these tests. The mathematical claims remain open to scrutiny.

This repository contains the finite checks for two papers. The scripts use only Python's standard library. The results are deterministic and require no network connection. Use Python 3.12 with assertions enabled.

~~~sh
python3 replay.py
~~~

The runner uses [certxiv.json](certxiv.json). It executes each script in a separate process, compares the complete output to the supplied text file, and exits with an error on a discrepancy.

## Boundary dimensions of Pisot substitution windows from a pair of words

[Program](pisot/check.py) · [Expected output](pisot/expected.txt)

The program reconstructs the discrepancy graphs for the planar example of Baake, Gähler and Gohlke, the Tribonacci control, and the three-dimensional tent tile of Scheicher, Sirvent and Surer. It checks both orientations of each transition and the quotient by exchanging the two paths. The characteristic polynomials come from integer matrix traces and Newton identities. The Perron roots are bracketed by rational sign tests with exclusion of larger roots. Printed dimensions use decimal logarithms. Direct substitution and a separate sweep of the two words give the same numbers of overlapping unmatched pairs as the quotient matrix through depth 14.

| Substitution | Exchange classes | Predicted dimension |
|---|---:|---:|
| cab, ba, a | 11 | 1.6251684041007641 |
| ab, ac, a | 14 | 1.0933641642823066 |
| 2, 3, 03, 031 | 74 | 2.8159995123554684 |

The published box-dimension computations and upper bounds are acknowledged in the paper. These tests establish finite identities. The Hausdorff lower bounds, limit passages, and entropy argument require mathematical review.

## The two-atom threshold for identification in hierarchical causal models

[Program](causal/check.py) · [Expected output](causal/expected.txt)

This program uses exact fractions for 2,730 local measurement checks, the four possible sets of available branch types, the mixed value 13/64, and the determinant and probability tables for an example with unequal atom weights. It also checks the scalar weight formula at 909 rational inputs. It does not decide the existence of an infinite branch, establish the descriptive complexity results or prove that the reductions apply to all models.

## Sources of the benchmark examples

- [Baake, Gähler and Gohlke, Examples 7.3 and 7.5](https://arxiv.org/abs/2311.03541v2)
- [Scheicher, Sirvent and Surer, Theorems 4.6 and 5.10](https://arxiv.org/abs/2503.16790v3)
- [Weinstein and Blei, Hierarchical Causal Models](https://www.jmlr.org/papers/volume27/25-0899/25-0899.pdf)
- [Sun, Identification in hierarchical causal models with deterministic marginal constraints](https://hexagonmath.org/abs/2612.07836v1)
