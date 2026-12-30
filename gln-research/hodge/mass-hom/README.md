# Mass and morphisms in global dimension at most two

Willy Nilsson · Research draft with substantial AI assistance · 30 December 2026

[Paper](bound.pdf) · [LaTeX](bound.tex) · [Planar inequalities](check_bound.py)

The proposed theorem applies to a smooth proper, idempotent-complete dg category over an algebraically closed field with finite-rank numerical lattice. For a numerical locally finite stability condition of global dimension at most two, the mass–Hom bound is equivalent to full numerical support. Here global dimension is the supremum of phase gaps of nonzero maps between semistables. With support there is a uniform bound

$$
\sum_i \dim\operatorname{Hom}(E,F[i]) \le D_\sigma m_\sigma(E)m_\sigma(F)
$$

for every pair of objects. At every real weight the mass of an object is comparable to its complexity relative to any split generator. This includes all supported components in the 2-Calabi–Yau case, including categories with spherical objects. The proof does not depend on the other drafts in this repository.

## Which questions this addresses

* [Dimitrov–Haiden–Katzarkov–Kontsevich, Question 4.7](https://arxiv.org/abs/1307.8418v1) asks for weighted mass versus complexity.
* [Halpern-Leistner–Robotis, Conjecture 1](https://arxiv.org/abs/2501.00710v2) allows support on an auxiliary lattice. [Zhirui Li](https://arxiv.org/abs/2612.34546v1) gave a counterexample and formulated a refined question with full numerical support in Conjecture 1.2. The paper proves the refinement in the indicated dimension range. The general question remains open here.
* [Cheng](https://arxiv.org/abs/2608.14540v1) proved necessity of full support on projective schemes. The bounded-disc step develops the argument of [Baji, Section 2](https://hexagonmath.org/pdf/2612.03261v1). The linear estimate uses a cone of a map at an acute angle. A separate estimate by iteration of the Serre functor controls the dimension of self-extensions.

## Checks and limitations

Run `python3 check_bound.py`. The script enumerates 16,202 integral splits among 1,778 parameter cases. It checks the bounds for large and small terms using integers and cross-checks the counts by Pick's theorem. No interpretation of the sites as actual stable objects is assumed. The calculation illustrates Section 4 only. Rebuild with `latexmk -pdf bound.tex`.

No priority claim. Literature searches and AI-assisted adversarial checks can miss errors. The paper has no external peer review or formal verification.
