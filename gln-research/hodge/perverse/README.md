# Algebraic splittings of perverse filtrations and descent of the Lefschetz conjecture

**Willy Nilsson** · Research draft with substantial AI assistance · 29 December 2026

[Manuscript](splitting.pdf) · [LaTeX source](splitting.tex) · [Exact algebra checks](check_splitting.py)

Let $Y$ be smooth projective. The Lefschetz standard conjecture $B(Y)$ asks for algebraic correspondences realizing the inverses of the hard Lefschetz isomorphisms. The issue is algebraicity. The linear inverses already exist.

## Main claims

* **Theorem 1 and Proposition 5.** Assume $B(Y)$ and let $f:Y\to X$ be projective with projective base. Two Laurent coefficients of the ordinary lowering for $f^*H+tA$ recover both lowerings on the graded pieces of the perverse filtration. The third Deligne splitting on total cohomology is algebraic, self-dual and linear over the cohomology of the base. The other primitive-lift splitting is algebraic too.
* **Theorem 2.** For a dominant morphism of smooth connected projective varieties, $B(Y)$ implies $B(X)$, including in positive characteristic. No compatibility of the ordinary lowering with pullback is assumed. The proof gives a formula for the inverse on $X$ using two graded maps on $Y$.
* **Theorem 6 and Corollary 7.** For one ample class $D$, take the unique class $Z$ on $Y\times Y$ with $(D_2+2D_1)^2 Z=\Delta_*D$. Its algebraicity is equivalent to $B(Y)$. One can also use a symmetric construction after taking a product with a projective line.
* **Theorem 9.** Numerical nonvanishing of one specified algebraic cycle on a power of $Y$ is equivalent to $B(Y)$. This uses the Berele–Regev hook theorem and Jannsen’s semisimplicity theorem. The cycle can be very large. Its construction requires no initial algebraic degree projectors.
* **Proposition 10.** The same correspondences split the filtration defined by the nilpotent base class on rational crystalline cohomology. The proof checks the two hyperplane operators via arithmetic $\mathscr D$-modules. The crystalline conclusion for ordinary inverses in Theorem 2 is independent of this extra argument.

## Scope and checks

The geometric input is the classical decomposition and hard Lefschetz theory of Beilinson, Bernstein, Deligne and Gabber, and de Cataldo–Migliorini. Deligne’s splittings are prior work. Arapura’s results on motivation already give the descent implication in characteristic zero. The manuscript distinguishes the cohomological construction from the stronger relative question of Ancona, Cavicchi, Laterveer and Saccà. It supplies neither cycles supported over the base in general nor identities modulo rational equivalence. There is no general proof of $B$ here. No recent reciprocity archive is used.

~~~sh
latexmk -pdf -interaction=nonstopmode -halt-on-error splitting.tex
python3 check_splitting.py
~~~

The script uses SymPy (tested with 1.14.0). It checks 14,112 lowering recurrences, 8,281 hook comparisons, and 24 filtered systems using symbolic rational functions and primitive kernels. The normalized ample operator has lower terms in 22 systems. These calculations test the linear formulas only. They do not prove the geometric input or verify algebraicity.

No claim of formal verification, external peer review or priority. The literature search is incomplete.
