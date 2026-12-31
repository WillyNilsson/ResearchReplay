# Paired correspondences and generalized Hodge for fifth cyclotomic fourfolds

Research draft by Willy Nilsson with substantial AI assistance, 31 December 2026.

The draft is a proposed proof. It has not been peer reviewed or formally verified.

## Results and scope

The fourfolds have an action of the fifth cyclotomic field, normalized holomorphic dimensions (2,1,1,0) and the rational Hermitian datum of a compatible principally polarized variety with integral action. Section 2 identifies that datum. Isogenies are allowed.

* Theorem 1 constructs algebraic splittings from first cohomology of curves for both specified paired tensors of any two fourfolds in the datum, including CM periods.
* Theorem 2 gives the ordinary rational Hodge conjecture on products of powers of these fourfolds, the fifth cyclotomic CM surface and the associated abelian eightfolds. The generalized assertion, including splittings in the predicted dimension, assumes independence of the quadratic characters of the distinct simple CM fourfolds. This includes all powers of every individual fourfold, any collection of non-CM fourfolds and, in addition, at most two simple CM isogeny classes without further tests.
* The main statements use explicit geometric constructions, classical Hodge theory and classical results on Hermitian forms. An optional ordinary-Hodge extension with arbitrary extra CM abelian factors uses the October 2026 OpenAI preprint on CM abelian varieties.

## Files and reproduction

Open `pentagon.pdf` for the compiled draft. The main source is `pentagon.tex`, with the section files included in order. From this directory use

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error pentagon.tex
python verify.py
```

The check script requires Python 3.10 or later and SymPy. It was tested with SymPy 1.14. It verifies the elementary cyclotomic computations, character matching, quartic and Weierstrass transformations, the Dickson formula, and the invariant functions of the rational elliptic surface pencil. It checks the pulled-back two-form both by logarithmic differentiation and independently by a Jacobian calculation reduced modulo the two curve equations. It also checks the degree formula on 52,813 signed inputs with parameters of absolute value at most twelve.

The script does not check period transport, geometric dominance, algebraicity of Hodge maps, specialization or the general representation-theoretic proof. Those arguments are in the manuscript. The bibliography identifies the earlier Dickson constructions and the degree-thirty pencil used in the proof. No priority claim is made.
