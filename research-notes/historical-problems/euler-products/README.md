# Euler’s product and failures of the Hasse principle

[Read the paper](products.pdf) · [LaTeX source](products.tex) · [Exact checks](check.py) · [Euler’s E702](https://scholarlycommons.pacific.edu/euler-works/702/)

Willy Nilsson, with substantial AI assistance. Research draft dated 31 December 2026. No claim of priority or independent peer review.

Euler’s Question I in §34 asks which integers are products of two numbers of the form one plus a rational square. Euler wrote the paper in 1777. It appeared in 1798. This note studies how often local tests can miss the answer.

* **89** is the first integer that works over the reals and every p-adic field but fails over the rationals. A contradiction at 11 appears once one asks for a consistent rational squareclass.
* **194** is the first failure even after a single squareclass can be chosen for all places. The paper gives an elementary proof using tangent lines to conics.
* **Almost all** locally soluble integers in this family fail to have a rational solution. A single quaternion algebra chosen for the parameter obstructs almost every such curve. The paper proves the sharp logarithmic exponent for passing this squareclass test.
* The argument applies to two arbitrary fixed quadratic polynomials with integer coefficients, positive leading terms and negative discriminants. The upper bound and the odd-degree obstruction also apply to families of higher genus specified in the paper.

The proofs use classical inputs. No conjecture on elliptic-curve ranks or L-functions is needed. The sharp exponent counts curves surviving a descent test. The true order of the number with a rational point remains a separate question.

Bhargava and Ho already proved a 100% failure theorem for an average over even binary quartics in [Theorem 1.6](https://arxiv.org/abs/2207.03309v2). Our result fixes the polynomials and varies just the integer on the right. [Hua’s survey](https://hexagonmath.org/abs/2612.07130v3) discusses the separate simultaneous-squares question earlier in E702. The references and the literature checks are selective.

## Reproduction

Run `python3 check.py` or `python3 check.py 1000000` using Python 3.10 or later with assertions enabled. Only the standard library is needed. The program checks the witnesses and the residue calculations for the first two failures. It counts local solutions and compatible classes using the proved criteria. It also checks the linear system by direct enumeration through 10,000. For integers from 2 through 1,000,000 inclusive it finds 112,189 locally soluble curves and 65,195 admitting a common squareclass.

Build with `latexmk -pdf products.tex` in this directory. The source includes [sieve.tex](sieve.tex), [matching.tex](matching.tex), [localtest.tex](localtest.tex) and [second.tex](second.tex). The code provides finite checks. The asymptotic statements and the implications of the checks are proved in the manuscript.
