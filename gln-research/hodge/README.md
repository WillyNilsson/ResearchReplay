# Hodge inequalities and arithmetic applications

**Willy Nilsson** · Research drafts with substantial AI assistance · 29 December 2026

These notes grew out of reading the higher-rank argument in [constantterm/gln](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474) and [Shunia, §§6–9](https://hexagonmath.org/pdf/2612.11294v1). The estimates below use ordinary finite-dimensional Hodge theory. They do not require a classical interpretation of the Lean archive.

| Draft | Proposed result | Scope |
| --- | --- | --- |
| [Local comparison in mixed characteristic](compatibility/) | A simultaneous number-field test for smooth proper cohomology, including the coefficient prime $p$ | The strong application to Fontaine §§2.4.3–5 uses the hypotheses W and S. Correspondence traces use P |
| [Frobenius semisimplicity by double covers](semisimplicity/) | One number-field cover carries all degrees of a finite list of smooth projective inputs in fixed characteristic, up to explicit Frobenius scalings | The deduction of semisimplicity and the consequences for intersection complexes use the explicit external Hypothesis 8 |
| [Sharp Hodge norm estimates under nef descent](nef/estimates.md) | Simultaneous sharp bounds in all degrees and an optimal constant of $(3+\sqrt5)/2$ in place of $25$ | Addresses [Zeng](https://arxiv.org/abs/2611.17841v1), Remark 3.4(3), Lemma 3.3 and Theorem 1.1 |
| [Enlarging the degree-one space](nef/enlargement.md) | The construction preserves mixed Hodge–Riemann relations through every prescribed degree | Addresses Zeng, Remark 5.7(1) |

The dates record public drafts. No priority claim is made. The literature search is incomplete. AI-assisted checks can miss errors. These drafts have neither external peer review nor a Lean verification of their proofs.

Run `python3 nef/check_quartic.py` from this folder with SymPy installed to check the Gram matrices, polynomial identity and limiting example. The script tests the lower bound in dimension four. The general upper bound is a mathematical argument.
