# Reconstructing a canonical ring from products in a nilpotent ideal

Willy Nilsson · Research draft with substantial AI assistance · 30 December 2026

[Read the paper](serre.pdf) · [LaTeX source](serre.tex) · [Finite linear algebra checks](check_serre.py)

## What survives in the multiplication

Given the right orthogonal to a nonempty exceptional sequence of vector bundles, the draft proves a uniform nilpotence bound under the two Hom vanishings in (H). Only the scalars survive passage to the reduced quotient of the Hochschild–Serre algebra.

The products *inside* the radical still carry information. Under an additional trace vanishing, products of twisted fields determine all pluricanonical sections and their multiplication by solving linear equations. This recovers the canonical model in the crepant case and a canonically polarized orbifold as a stack in the other setting. It does not specify a chosen cover of the stack.

For a smooth variety with ample canonical bundle a single sufficiently high multiplication tensor suffices. Section 8 gives scheme-theoretic equations for products, including the universal phantoms in the [Beauville draft](../beauville/). In the fourfold example the $5\times5$ minors of one matrix of linear forms cut out the product in a pluricanonical embedding.

## Questions and scope

- The containment and high-degree algebra isomorphism in [Lin–Zhang, §22, Question 5](https://arxiv.org/abs/2612.41236v1) fail in the indicated setting. Evaluation on the positive canonical ray has zero image in the centre used for reconstruction **after** quotienting by the nilpotent ideal. Surjectivity onto the centre before that quotient is a separate question.
- For the ordinary Barlow collections specified there, the proposed answer to Question 6 is affirmative. The application uses their Proposition 18.1. The proof of the fake-quadric result includes the case where the elementary link vanishing fails.
- The reconstruction uses a bigraded algebra invariant of dg Morita equivalences. The draft makes no lifting assumption about arbitrary triangulated equivalences and does not settle Torelli for every phantom.
- These are written arguments for scrutiny. There is no priority claim, formal verification or external referee report.

## Reproduce the checks

Run `python3 check_serre.py` with Python 3.10 or later and assertions enabled. It solves 72 rational models of the balanced-operator equations, then tests 85,728 projective functional lines over three finite fields, including tangent equations at all 84 point evaluations in those tests. The examples use binary forms and trivial bundles on projective spaces. They do not check the derived category calculations or compute the algebra of an actual phantom.

Build with `latexmk -pdf serre.tex`.
