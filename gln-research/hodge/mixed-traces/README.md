# Mixed Weil traces with geometric correspondences

**Willy Nilsson** · Research draft with substantial AI assistance · 29 December 2026

[Manuscript](traces.pdf) · [LaTeX source](traces.tex) · [Exact matrix checks](check_words.py)

An independent choice of symmetry on each factor of a product need not commute with a correspondence on the product. This makes it possible to test a simultaneous change of coordinates, including how it acts on tensors that mix factors. We study which of the resulting numbers are the same in different cohomology theories.

## Results in the draft

* **Theorem 1** gives common rational alternating traces at all coefficient primes, including the residue characteristic $p$. Each word can have arbitrarily many geometric correspondences and unrelated Weil elements, including wild inertia. Frobenius semisimplification can be used independently at any positions. Integral insertions give integers for nonnegative geometric exponents, with a sharp uniform denominator bound for signed exponents.
* **Corollary 4 and Theorem 5** give a reduced determinant quotient and a Hodge polygon estimate for each total degree. Algebraic degree projectors give compatible individual polynomials. The polygon at $p$ and invariance under the replacements at a fixed prime need no algebraic projectors. A polygon bound also holds for the reduced rational quotient.
* **Theorem 6** computes the optimal denominator for every array of signed exponents and dimensions. In each degree it gives a sharp uniform divisibility bound for every characteristic coefficient. The examples for higher coefficients allow disjoint unions.
* **Theorem 7** gives a single comparison preserving the geometric algebraic tensors on all powers, assuming the Lefschetz standard conjecture on the individual smooth projective varieties in characteristic zero. It compares Frobenius-semisimplified Weil actions. Weight–monodromy suffices to include the nilpotent operators.
* **Corollary 8 and Proposition 9** apply to curves, surfaces, abelian varieties and smooth scheme-theoretic complete intersections in projective space. They include the nilpotent operators. The integral conjugacy is for a fixed finite family and place outside finitely many coefficient primes.
* **Theorem 10 and Corollary 11** extend the alternating trace comparison to geometric motives and to ordinary and compactly supported cohomology of separated finite-type schemes. For a smooth open variety the compact-support application uses a cycle proper over the pullback factor. It requires no properness condition on a closure over an integral model.

The unfiltered comparison does not identify Hodge filtrations. A common alternating trace does not in general give the trace in a separate degree. The comparison with all geometric algebraic tensors does not assert algebraicity of all Hodge tensors. General weight–monodromy and general Frobenius semisimplicity remain outside the conclusions.

## Inputs and checks

The proof uses the unipotent motivic weight structure of [Binda, Gallauer and Vezzani](https://arxiv.org/abs/2306.05099v2) after finite extension. Section 4 details the comparison theorems needed to retain descent. Section 5 uses the arithmetic Breuil–Kisin–Fargues construction and proves a bound on minors by specialization. The simultaneous conjugacy argument follows [Henriksson, Appendix C](https://hexagonmath.org/2612.10554). The bibliography gives the specific versions used, including earlier results for a single Weil element. The argument does not depend on the GLn archive or the pairing hypothesis in the [ramification draft](../boundary/).

~~~sh
latexmk -pdf -interaction=nonstopmode -halt-on-error traces.tex
python3 check_words.py
~~~

Python 3 with standard library only. The script runs 17,520 polygon tests with integer or rational matrices at 2, 3 and 5, plus 2,000 tests with Jordan blocks and factor swaps. It also checks 9,159 signed array and degree pairs by direct minimization and 1,158 distinct sharpness examples modulo the indicated prime through coefficient six. It includes a sharp example and a failure of trace invariance with an unconstrained insertion. The tests cover elementary matrix steps. The motivic, geometric and period comparisons are written arguments.

There is no claim of formal verification, external peer review or priority. The literature search is incomplete.
