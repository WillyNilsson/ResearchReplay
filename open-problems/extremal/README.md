# Extremal diversity times on graphs and the barbell limit

Prepared for Willy Nilsson with AI assistance. We make no claim of priority. Literature searches are incomplete.

[The 31-page manuscript](extremal.pdf) contains two parts that can be read independently. The [TeX source](extremal.tex) is standalone. The [literature and review notes](literature.md) identify prior results and the exact scope.

The reference is [Scott Schubr, edition 3, 25 December 2026](https://research.luminaryoddities.org/LO-2026-0702/v/3/files/diversity_times_double_star_barbell_ed3.pdf), pp. 14–15. All questions here use an initially distinct color at every vertex and count every update.

| Question | Conclusion | Where |
|---|---|---|
| 7.3, sharp asymptotic maximum | The expected birth–death time maximized over connected simple undirected graphs on N vertices is asymptotic to N⁴/16. For all sufficiently large N its unique maximizer up to isomorphism is the balanced double star. | Part I, Theorems 1 and 2, pp. 1–21 |
| 7.2, two next terms on double stars | For birth–death the cubic correction is 3N³/8. For death–birth the next terms are N log N and (3/2 + γ − log 2)N, with γ Euler’s constant. | Part II, Theorem 16, pp. 22–25 |
| 7.1, the barbell constant | For birth–death on two n-cliques separated by n additional path vertices, N = 3n, the ratio to N³ tends to 2c₁/9. Here c₁ is the expected exit time of planar Brownian motion from a unit square started at its center. There is also convergence in law and of all positive moments after rescaling. | Part II, Theorems 16 and 18, pp. 22 and 25–28 |

Part I goes beyond the cubic term. Equation (37) and the final formula on p. 21 give the quadratic correction including its parity dependence. Part II supplies a separate derivation of the cubic term as an application of an estimate for two weakly coupled chains. This overlap is a single result. The general theorems in Part II are Theorem 17, with an explicit error for weak links, and Theorem 18, covering paths with arbitrary terminal attachments subject to three quantitative hypotheses.

The result gives no effective threshold for eventual uniqueness. The separate [binary companion](binary/README.md) addresses the 2014 problem of Iwamasa and Masuda. It proves an asymptotic maximum of N³/32 in their units of N steps, with the same eventual optimizer. It also treats a class of exchangeable color laws.

The [vertex-copying voter papers](voter/README.md) treat uniform selection of the receiving vertex. The [link dynamics paper](link/README.md) treats uniform edge updates on lollipops and related graph sequences. Its unrestricted maximizing-graph question remains open.

## Build and verification

Run pdfLaTeX twice. The exact Bernstein check uses only the Python 3 standard library.

~~~
pdflatex -halt-on-error extremal.tex
pdflatex -halt-on-error extremal.tex
python3 check_extremal.py
~~~

Compare the exact output with [certificate.txt](certificate.txt). The proof includes all polynomials and verification instructions in its appendix. A separate interpolation check uses SymPy. The Markov chain checks also use NumPy, SciPy and mpmath. The C++ diagnostic requires a C++17 compiler.

~~~
python3 audit_coa.py
OPENBLAS_NUM_THREADS=1 python3 check_coalescence.py
python3 check_weak.py
c++ -O3 -std=c++17 pure_check.cpp -o pure_check
./pure_check 2048
~~~

Outputs are [interpolation.txt](interpolation.txt), [coalescence-checks.txt](coalescence-checks.txt), [weak-checks.txt](weak-checks.txt) and [pure_checks.csv](pure_checks.csv), respectively. Floating-point diagnostics can vary across platforms. The limiting statements use the written proofs. Only the finite polynomial certificate is needed for the proof, and its arithmetic is exact.

Part II incorporates the same project's weak-link and decorated-path manuscript. A separate AI reviewer reproduced the exact inequalities in Part I using rational interpolation. Neither formal verification nor independent human peer review is claimed.
