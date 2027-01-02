# Continuation of Heun accessory parameters and the inverse Floquet problem

**Willy Nilsson** · Research drafts with substantial AI assistance from ChatGPT and Codex · January 2027

A closed loop in the complex logarithm of a Floquet multiplier can permute the energies giving that multiplier. The two papers address the actual permutation group, including the distinction between an odd permutation and an even one. They do not address continuation of the nonlinear integral equation that inspired the problem.

## Alternating monodromy and the inverse Floquet problem

[Paper](Inverse.pdf) · [LaTeX](Inverse.tex) · [Checks](check_inverse.py) · [Recorded output](check_inverse.txt)

Theorem 1 gives the full group for an entire trace with the stated high-energy asymptotic and finitely many odd zeros of the trace squared minus four. This includes the case of two closed parities in the companion Heun paper, even at exceptional moduli. Periods of a logarithmic differential determine the orbits. Its critical values give all remaining restrictions on the signs of permutations. The rule uses exact complex data and does not decide equality of periods from decimals.

Theorems 4 and 6 give infinitely many nonisomorphic elliptic curves with alternating monodromy for the one-gap Lamé equation, and a way to prescribe an arbitrary nonzero stationary multiplier. Theorem 8 couples signs on different orbits for any longer marked period. For example, with period doubled the group can allow odd permutations on either orbit as long as they occur together.

To reproduce the checks, run `python3 -B check_inverse.py` with mpmath 1.3.0. Compile the manuscript twice using `pdflatex -no-shell-escape Inverse.tex`. The finite checks cover the commutator on permutations through seven letters and 3,240 binary ranks. The numerical examples solve in a transformed variable before checking values and slopes in the original coordinates. These point estimates have no interval certification. The analytic proofs are independent of them.

## Regular Heun and its small-cross-ratio limits

See [Heun paper](sheets.pdf), [LaTeX](sheets.tex), and the [detailed scope and test instructions](sheets_scope.md). Theorem 1 treats the cases in which one or both parities are open. Theorem 4 reduces the square obstruction for each closed parity to a polynomial calculation. Theorem 5 describes the generic case of simultaneous closure.

No claim of priority or independent verification is made. Neither manuscript requires numerical integration to prove its conclusions.
