# GLn-inspired mathematics

Willy Nilsson with substantial AI assistance from ChatGPT and Codex · Started 29 December 2026

This directory records research prompted by the [anonymous GLn release](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474). The notes distinguish results already in the sources, proposed consequences and open problems. Independent review is welcome. These are working manuscripts, with no claim of priority. Dated commits preserve earlier versions and corrections.

## Reading guide

| Draft | Proposed result | Scope |
|---|---|---|
| [Accuracy thresholds for crossing two signals](crossing/Precision.pdf) | The proposed exact growth rate at each accuracy in the two earlier models and the onset of exponential growth for the GLn convention. | The bounded integer upper bound assumes a stated height allowance. For the rational span after rounding the intermediate rate is still open. |
| [A sharp four-site inequality](crossing/SharpCrossing.pdf) · [Proof status](crossing/) | A bound in terms of the cost of copying one label determines the crossing exponent $\sqrt2-1$. | Eleven scalar deductions in Lean. The projection and variance arguments are written proofs. |
| [Projection and weighted inequalities](crossing/Adaptive.pdf) | A bound in Euclidean products with a star, and in a specified case for a metric tree. | The general inequality is open. The [balance note](crossing/PartialBalance.md) records partial progress only. |
| [Three versions of the crossing problem](crossing/Comparison.pdf) | The three definitions give one limiting growth rate. The equal extra width required to eliminate exponential growth is about 12.132% per edge. | The first paper poses the problem addressed by the sharp four-site inequality. Twelve Lean lemmas. |
| [Every five-point CAT(0) metric is a spectral wire metric](applications/single/) | A proposed answer for five sites to Xu's question about one spectral point, with a sharp $\sqrt2$ comparison to routing and a support test for graph targets. | Continues the four-site work of Houlberg. The geometry and interpolation are written proofs. |
| [Extreme rays of squared CAT(0) distances](applications/extreme/) | A proposed answer to Dylan Thurston's question through five labels. For trees, a test and a face dimension formula for every finite number of marks. | Section 4.2 fixes a missing tripod case. Two exact check scripts accompany the written proof. |
| [When do cuts determine tensor conversion rates?](applications/cut-threshold/) | A proposed classification on five sites for each graph target, and on arbitrary supply graphs for the property of working for all graph targets. | Includes the arithmetic threshold, a Python test and seven scalar Lean lemmas. The geometric proof uses the five-point paper. |
| [The five-point cone](applications/book-cone/) | A proposed test for every linear inequality on ordinary distances among five points in CAT(0) spaces, with a field-independent test for all five-site graph tensor conversions. | A second variation argument treats unequal rates and arbitrary trees attached to odd cycles. The result is about sums of distance tables. |
| [Sharp five-point inequalities](applications/five-point/) | A sharp stability estimate, a nonpolyhedral region of feasible rates, and examples requiring linearly many spectral points in an optimal certificate. | The basic bound follows from earlier work by Winters. The network statements use external spectral geometry. |
| [Weighted odd spindles](applications/odd-cycles/) | For unequal demands on one odd cycle, an exact rate criterion and examples requiring $n+1$ measurements for $n$ tips. | The rate criterion assumes equal rates within each column. A two-triangle example defeats a broader guess. |
| [Finite-field cohomology on one double cover](hodge/realization/) | A proposed realization across several characteristics with a test for semisimplicity. | The reduction leaves the arithmetic input to semisimplicity open. |
| [Full symplectic monodromy](hodge/symplectic/) | A proposed simultaneous result across coefficient primes for a specified family of projective double covers. | Subject to the dimensions and degrees stated in the paper. |
| [Arithmetic comparison inputs](hodge/interface/) | Reductions from good-place polynomials to the Frobenius operator. | The Lean files check linear algebra and explicitly separate the external arithmetic assumptions. |
| [Nef descent and enlargement](hodge/) | Higher-degree estimates and a proposed sharp constant for a quartic estimate. | Written proofs addressing two questions in Zeng's paper. |
| [Frobenius semisimplicity by double covers](hodge/semisimplicity/) | A single double cover for a finite list of inputs, with a restricted test over number fields. | The semisimplicity conclusion is conditional. See the arithmetic hypothesis in that draft. |
| [Local comparison in mixed characteristic](hodge/compatibility/) | A simultaneous reduction for two coefficient primes, including one equal to the residue characteristic. | Applications of the reduction rely on separate arithmetic inputs. |

The network projects grew out of the geometry of the crossing obstruction. The Hodge and arithmetic notes explore a separate part of the GLn release. Each project lists its mathematical inputs. No work here claims independent verification of the full library or all its classical interpretations.
