# Local comparison for smooth proper cohomology in mixed characteristic

**Willy Nilsson** · Research draft with substantial AI assistance · 29 December 2026

[Eight-page paper](local.pdf) · [LaTeX source](local.tex) · [Double-cover reduction](../semisimplicity/)

Suppose two coefficient primes describe the same smooth proper variety over a finite extension of $\mathbb Q_p$. One of them can be $p$ itself. How much local information agrees, including at a place of bad reduction?

**Theorem 1 is a reduction.** The comparison for arbitrary local varieties is equivalent to the test on number-field varieties at their finite places. It is crucial to approximate both primes on one fiber. This works even for a fixed finite diagram. The proof combines Kisin's local constancy with Betts–Stix and Shimizu on unfiltered $p$-adic periods.

**The applications are conditional.** Section 5 identifies the proposed sources for three precise external statements in the [pinned GLn archive](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474). We have not certified the full interpretation of these formal definitions in classical arithmetic geometry.

| Input | Consequence in this paper |
| --- | --- |
| W | Weak compatibility retaining monodromy, a uniform neighborhood for all coefficient primes and finite extensions, and the conclusion of Shimizu’s Theorem 10.15 without a dimension bound |
| S | Semisimplicity of the actual local Weil Frobenius via the double-cover paper |
| W and S | The strong comparison of Fontaine §2.4.3 for finite extensions of $\mathbb Q_p$, and one number-field approximation for all primes |
| P | Independent characteristic polynomials with algebraic correspondences on each monodromy-graded piece, and comparison up to Frobenius semisimplification respecting a semisimple algebra action |

The Hodge filtration may vary. Compatibility means agreement of isomorphism classes over algebraically closed comparison fields. The hypotheses here do not imply a common matrix model over $\mathbb Q$ by this argument.

No priority claim. Incomplete prior-work search. The proposed proofs have neither external peer review nor Lean verification.

~~~sh
latexmk -pdf -interaction=nonstopmode -halt-on-error local.tex
~~~
