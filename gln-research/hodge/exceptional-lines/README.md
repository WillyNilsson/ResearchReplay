# A full exceptional collection of line bundles on a stably irrational fivefold

**Willy Nilsson** · Research draft with substantial AI assistance · 30 December 2026

[Paper](lines.pdf) · [LaTeX](lines.tex) · [Ordered line bundles](lines.csv) · [Checks](check_lines.py)

## Proposed result

[Lin, Zhang and Zhang, Question 1.12(b)](https://arxiv.org/abs/2612.20802v1) asks whether every smooth projective complex variety with a full exceptional collection of line bundles is rational. The proposed answer is **no**. The fivefold has a full collection of 212 actual lines and geometric Brauer group $(\mathbb Z/2)^2$. A rational parametrization has minimum degree two. Products with projective spaces give examples in every dimension at least five.

The fivefold and the ordered lines exist over $\mathbb Z[1/2]$. Over each number field the draft computes the closure of the rational points. Weak approximation on a finite set of places holds exactly when that set omits a place above two. Over $\mathbb Q$ one explicit Brauer evaluation excludes a nonempty open subset of the 2-adic points.

Lin, Zhang and Zhang already constructed stably irrational fourfolds with full collections of sheaves and of vector bundles. The additional condition here is that every entry is a line bundle. The argument uses their quotient resolution method and the work of Krug, Ploog and Sosna. The draft makes no Fano or strongness claim.

## Reproducing the checks

Run `python3 check_lines.py` from this directory using Python 3.10 or later with assertions enabled. Use `python3 check_lines.py --write` to regenerate the CSV. Build with `latexmk -pdf lines.tex`.

Each row records pullback to the blowup before quotient. The first five degrees are on the projective lines. Each remaining coordinate is the coefficient of the sum of exceptional divisors in one orbit. Section 8 gives the order and signs.

The script checks the finite group data, reconstructs all 212 rows, compares the CSV, tests the 212 diagonal and 22,366 backward Euler entries and checks which of three cohomological vanishing arguments applies to each backward pair. It also checks the residue table and 4,624 tuples in the four sample Hilbert spaces. Fullness uses a geometric generation and mutation proof. The code does not verify the geometry, adelic argument or cited results.

## Status

Internal adversarial reviews examined the construction and arithmetic. These are proposed proofs, without independent peer review, formal verification or a priority claim. The computations are reproducible checks of finite steps.
