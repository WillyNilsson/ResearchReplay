# Tropical monodromy, cup product and integral cycles in families

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Read the paper](bridge.pdf) · [LaTeX source](bridge.tex) · [Finite checks](check_bridge.py)

The tropical Hodge question asks whether a cohomological test suffices to realize a class by a signed balanced polyhedral cycle. The test uses the wave, which measures actual displacements in the space. A rational description of all directions can coexist with irrational displacements. Changing the latter can change which classes pass the test.

This draft proposes a proof for canonical compactifications in a tropical toric space as specified in §1. The underlying finite polyhedral complex has pointed cells and a fixed recession fan. The local models include integral matroidal charts. The extension to positive quasilinear charts uses the hypotheses in the paper. All conclusions about cycles concern signed cycles. The paper has had internal AI-assisted review and finite checks. It has no external peer review or formal verification. **No priority claim.**

## What the proof would give

| Result | Scope and location |
| --- | --- |
| Comparison and representatives | Theorem 1 and §§2–5. An explicit cochain comparison with the complex of Chow rings of stars. It tracks the wave, multiplication by toric classes and a trace that evaluates every balanced weight. Representatives on an arbitrary fixed simplicial subdivision here may use real directions. |
| Polarization and wave isomorphisms | Theorem 2 and §§6–8. Real offsets and real subdivisions. Hard Lefschetz and Hodge–Riemann for strictly convex toric classes. The wave isomorphisms require no projectivity of the boundary. |
| Integral tropical Hodge statement | Theorem 3 and §§9–11. Rational directions, arbitrary real offsets, integral charts, unimodular recession fan. The integral wave kernel, including torsion, is realized by signed integral cycles with product ends. This includes the projective case in the sense specified in the draft. Numerical and homological equivalence agree over the rationals. Numerical tests miss integral torsion. |
| Simultaneous construction | Theorem 14, Corollary 15 and Proposition 20. A single relative fan gives integral representatives of a class through a closed cone of parameters away from changes to the given face diagram. A common subdivision and finite list of linear vertex formulas work for the whole common kernel. |
| Ordinary Hodge realization | Theorem 21. A family of polarizable rational Hodge structures with an explicit exceptional parameter test. Rational Hodge morphisms at the indicated parameters are represented by tropical correspondences. |

The last section explains the distinction from the **classical Hodge conjecture**. For a marked family of complex abelian varieties with period matrices $zB$, the period calculation identifies Hodge classes in an exterior algebra. Producing complex algebraic cycles that realize those classes is a separate open step. This paper gives no solution of the Millennium problem.

## Where this sits in the literature

- Amini and Piquerez developed the [tropical Steenbrink and polarization framework](https://arxiv.org/abs/2007.07826v1). Their [Clemens–Schmid paper](https://arxiv.org/abs/2012.13142v1) proves the rationally triangulable projective case and states the broader question as Conjecture 1.2. See also Amini's [2024 seminar announcement](https://www.imj-prg.fr/gestion/evenement/affSeance/9851).
- The draft uses their [local Chow theory](https://arxiv.org/abs/2310.15367), [real simplicial fan comparison](https://arxiv.org/abs/2405.05014) and [homological smoothness and Deligne resolution](https://arxiv.org/abs/2405.05718). Related constructions include [Mikami's reduction and wave calculation](https://arxiv.org/abs/2605.24888v2) and the [mixed calculus of Amini, Piquerez and Wu](https://arxiv.org/abs/2612.48179).
- [Liu with Danus](https://jihaoliu.org/abs/2609.0006/) and [Adkins with OpenAI Codex](https://github.com/dannyadkins/vibemath/blob/1807be665fab3b99f04fb11414fa15e20866e5d5/collection/iv/integral-tropical/integral.tex) have earlier manuscripts on translation tori. Adkins gives the integral torus result, saturation and a Lefschetz criterion with inputs for the general projective case. The affine filtration, the weight argument and the idea of moving the offsets together are indebted to that manuscript. The present draft supplies the cochain comparison and its own relative fan lifting proof for canonical compactifications. The separate illustration on translation tori cites the earlier cycle theorems directly.

## What to check first

1. The vertex volume normalization, the two cochain filtrations, and the top trace on cells at infinity in §§2–5.
2. The real-ray perturbation, local convexity and descent through two-dimensional centers in §§6–8.
3. The lower homology vanishing after quotient by a moving face, denominator clearing in the parameter lattice, and specialization at a wall in §10.
4. The distinction between Hodge tensors in the variation and the existence of algebraic cycles on a complex variety in §12.

## Reproduction

Run in this directory with Python 3.10+ and a TeX Live installation.

```sh
python3 check_bridge.py
pdflatex -interaction=nonstopmode -halt-on-error bridge.tex
pdflatex -interaction=nonstopmode -halt-on-error bridge.tex
pdflatex -interaction=nonstopmode -halt-on-error bridge.tex
```

The script checks 13,652 basis states with multiplicity in the fixed-union calculation, 2,310 contraction tests, 16,880 trace incidence tests, 55 paired cup positions, small curves and surface subdivisions, 500 wall index examples and exterior-algebra tests through torus dimension five. The rank tests use finite-field lower bounds and explicit rational survivors. The computations test the formulas on finite examples. They do not prove the local duality results, the family construction or the all-dimensional theorems.
