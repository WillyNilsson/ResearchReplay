# Quadratic fields with everywhere good reduction and irrational invariant

[Paper](irrational.pdf) · [LaTeX](irrational.tex) · [Polynomial checks](check_identities.py) · [Independent conductor checks](check_global.gp)

Willy Nilsson, with substantial AI assistance. Research draft, 31 December 2026. No claim of priority, independent peer review or formal verification.

**Does allowing an irrational $j$ change the leading count of quadratic fields?** Assuming the bounded-degree truncated height inequality in [OpenAI, Theorem A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), the answer is no. This is [Matschke and Mudigonda, Conjecture 1.4](https://arxiv.org/abs/2103.09814v2). We have not independently verified the OpenAI manuscript. The deduction uses a stronger input than the $abc$ inequality alone.

For either sign, the number of fields of absolute discriminant at most $X$ that admit an elliptic curve with good reduction everywhere is asymptotic to

$$c_\pm X/\sqrt{\log X},$$

with the same constants as for rational $j$ in Matschke and Mudigonda’s Theorem A. Section 2.2 gives a short proof of this implication using the congruence argument of Lemmas 3 and 6. The rest of the upper-bound argument explains the different exponents for real and imaginary fields.

## How many fields can support an irrational invariant?

A locally realizable $j$ permits an elliptic curve of good reduction at each finite place, chosen separately. A global curve has to work simultaneously at all of them. Every row below requires $j$ to be irrational.

| Counting fields | Real quadratic | Imaginary quadratic |
| --- | ---: | ---: |
| Upper bound even with independent local choices, assuming Vojta | $X^{5/12+o(1)}$ | $X^{1/3+o(1)}$ |
| Unconditional lower bound with local choices | $\gg X^{5/12}$ | $X^{1/3-o(1)}$ |
| Unconditional lower bound with a single global curve | $\gg X^{7/24}$ | $\gg X^{1/9}$ |

The upper estimates also bound the number of conjugate pairs of invariants. The sharp exponents concern local choices. We leave the precise order for global curves open. A field in any of these counts might also support a curve with rational invariant.

## How to check it

The two norms $u=N(j)$ and $v=N(j-1728)$ determine the conjugate pair. One is a cube and the other a signed square. A congruence on $u+Tv$ forces each residue class onto a plane curve of bounded degree. The curve may depend on the class and the prime. Polynomial partitioning and a bound on how often two different points can coincide modulo large primes control this dependence. Sections 5 and 6 construct families and count distinct fields.

Run `python3 check_identities.py` with SymPy. It verifies the symbolic identities, 8,000 integer parameters and 9,983 thin intervals with 16 candidates each. Run `gp -q -f check_global.gp` with PARI/GP to reconstruct six curves and compute their conductors. All six returned norm one. The example over the field of discriminant $-172516$ has $j^2+1074j+145^3=0$. The finite checks illustrate the constructions. They do not verify the height or sieve arguments. Rebuild the paper with `latexmk -pdf irrational.tex`.

The [companion paper on a fixed invariant](../everywhere-good/) studies how often the *same* geometric elliptic curve can occur over different quadratic fields. An irrational invariant already determines its quadratic field.
