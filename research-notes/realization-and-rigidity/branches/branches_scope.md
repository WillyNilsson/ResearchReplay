# Differential independence of inverse Heun branches

Research draft by Willy Nilsson with substantial AI assistance. No priority or independent verification is claimed.

## Contents and proof dependencies

- Theorem A concerns a fixed divergent elliptic Heun equation. The multiplier can be the exponential of any nonconstant algebraic function on the chosen curve. Distinct inverse germs, even distinct sheets with the very same multiplier, are differentially algebraically independent. The coefficients can contain gamma functions at arbitrary algebraic arguments. All modulus derivatives and certain mixed coupling derivatives enter. The independent part of the logarithmic twist is included.
- Theorem B treats different equations. Two divergent inverse energies are differentially dependent exactly when one is a constant affine change of the other. The paper gives a formal test after continuation to a pole. Its value and twist counts include equivalent presentations. The mixed-jet conclusion uses one representative per divergent class.
- Read with the companion drafts *Energy rigidity for two elliptic periods* (strip lemma, Theorem 1), *Rigidity from one elliptic period* (especially §§1–6, §8), and *Differential independence of gamma functions* (§1.2–1.3, Lemmas 4–5 and Proposition 6). No periodic-coefficient specialization theorem or classification of global inverse permutation groups is needed here. There are no private manuscript dependencies.

## What to check

1. A chosen inverse with bounded target along the approach to a pole has a convergent ramified germ. This uses absence of finite asymptotic values even when other sheets have critical values accumulating at the limit.
2. In §4.2 the negative-order tails in the exponential matter when the polynomial parts coincide. A transverse convergent tail would contradict the singularities in the longitudinal direction. The rigidity theorem enters only after that comparison.
3. At each finite endpoint in §4.3 the auxiliary perturbations must be scaled **before** inverse reversion. Check uniformity in parameter disks shrinking as the reciprocal of spectral size. The argument keeps the number of cuts finite, with no uniform bound required across different directions.
4. In §4.4 the previously extracted operations preserve the full ideal. Apply the endpoint estimate anew to each polynomial obtained by them. This is stronger than using a vanishing formal expansion to estimate an exponentially small remainder.
5. The canceled generators have a bracket correction in §5. Verify the determinant sign, use of all jet orders and passage to the finite tangent space.
6. In §7 traces of common periods agree exactly. Pass to the slope limit at fixed large spectral point to identify the actual twists, including their logarithmic ambiguity.

## Reproduction and limits

Run `python3 branches_check.py` with SymPy. The recorded transcript is in `branches_check.txt`. The checks test conic identities, the bracket through first spectral jets, finite tangent ranks and the leading Laurent coefficient of the trace recurrence for 432 directions in each parity of the basis shift. They do not prove the analytic estimates or the infinite-order assertions. Compile `branches.tex` with three passes of pdfLaTeX.

The statements concern germs of functions. No arithmetic transcendence at numerical spectral points or theorem on a quantum conformal-block limit is asserted. The formal test may involve infinitely many coefficients.
