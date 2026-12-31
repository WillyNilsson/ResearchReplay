# Finite cycle ranks and the Lefschetz standard conjecture

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Paper](ranks.pdf) · [LaTeX source](ranks.tex) · [Small linear algebra checks](check_ranks.py)

Hard Lefschetz gives inverse linear maps on cohomology. Grothendieck's standard conjecture $B$ asks for algebraic correspondences realizing those inverses. This paper proposes two equivalent tests and connects them by the dimension of the part on which algebraic inversion is missing. **The general conjecture remains open.**

## The finite test

Take a smooth projective $X$ of dimension $r+1$ and two degrees $d,e$ as in Theorem 3. Assume $B$ for the two geometric generic hypersurface sections. For the numerical cycle ranks, work on the generic sections over their respective parameter fields. Write $v_d<v_e$ for the dimensions of vanishing cohomology.

* For even $r$, put $t=v_d+1$. On the $2t$-fold powers take the subspaces of numerical cycles alternating separately in the first and last $t$ factors.
* For odd $r$, put $t=v_d/2+1$. Take the subspaces of numerical cycles symmetric in all $2t$ factors.

Use all codimensions, with rational coefficients. The proposed formula for the rank at $e$ minus the rank at $d$ is **one if $B(X)$ holds and zero otherwise**. The first power at which the ranks differ recovers the exact defect. Section 5 gives the generating series and also a geometric alternative for even $r$ using middle projectors. For the universal statement one can induct on dimension. This gives a finite mathematical test. Computing the numerical groups themselves can be extremely difficult.

## Other statements in the draft

* Theorem 1 relates the same defect to the asymptotic growth of numerical cycle ranks over algebraic closures. Corollary 8 identifies a normality condition on connected monodromy in a tensor group formed using algebraic cycles.
* Theorem 11 gives a separate criterion for any Weil cohomology with hard Lefschetz. A failure of $B(X)$ forces a singular Lefschetz map at an explicit positive parameter on a projective bundle over $X^2$ whose positive Chern classes are numerically trivial. The test divisor can lie outside the ample cone.
* Proposition 15 relates the singular parameter and the rank comparison when the hypotheses of both arguments apply.

The finite argument uses Deligne and Katz on monodromy, numerical motives and the André–Kahn tensor section theorem. The projective-bundle argument uses the ordinary hard Lefschetz theorem and does not assume algebraic degree projectors on $X$. Neither argument proves the needed strict rank inequality or hard Lefschetz throughout the positive parameter range.

Run `latexmk -pdf ranks.tex` to rebuild. Run `python3 check_ranks.py` using Python 3.10 or later. This checks exterior-power counts for 312 small representations with trivial complements and 405 exact binomial-matrix and kernel examples. It supplies no algebraic cycle or verification of the geometric claims.

Internal AI-assisted review only. No external peer review, formal verification or priority claim.
