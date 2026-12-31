# How often can a large elliptic curve have everywhere good reduction?

[Paper, 7 pages](good.pdf) · [LaTeX](good.tex) · [Integer checks](check_good.py) · [Independent conductor computation](check_conductor.gp)

Willy Nilsson, with substantial AI assistance. Research draft, 31 December 2026. No claim of priority, independent peer review or formal verification.

Fix $0<\theta<1$ and choose real or imaginary quadratic fields. Among fields with absolute discriminant between $X/2$ and $X$, how many can support a model of **one and the same geometric elliptic curve** with good reduction everywhere if its stable Faltings height is at least $(\theta/4)\log X$? The maximum is

$$X^{1-\theta+o(1)}.$$

The maximizing invariant may depend on $X$. The conclusion also holds for the threshold $h(j)\ge 3\theta\log X$. Models over different fields can be different twists.

* **Unconditional lower bound.** Theorem 7 constructs many choices of the common invariant and gives a quantitative bound. A recurrence derived from a Pell equation produces small squarefree parts of $r^3-1728$. A moment estimate followed by pairing primes gives enough fields uniformly for these growing invariants.
* **Upper bound.** The matching exponent in Theorem 1 uses the $abc$ inequality, taken from [OpenAI, Theorem A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-abc-conjecture-December-11-2026/paper.pdf). The use of $abc$ to bound the squarefree part is classical in this problem.
* **Sharp coefficient with conductor one.** Theorem 2 gives the lower bound $g/2$ for the bounded-degree slope in [Goel, Open Question 6.2](https://hexagonmath.org/abs/2612.01591v2). The explicit examples are powers of elliptic curves with good reduction everywhere. The field discriminant term is counted once while the height is multiplied by $g$. This construction is unconditional. The corresponding upper bound uses Goel’s Theorem 1.1 and its inputs. This leaves the fixed-field slope and the bounded-error endpoint on this narrower family separate.

## Nearby results and scope

[Goel’s later Theorem 5(3)](https://hexagonmath.org/abs/2612.02922v2) already implies the unrestricted lower bound by taking powers. [Setzer’s criterion as corrected by Clemm and Trebat-Leder](https://arxiv.org/abs/1410.0651) describes the quadratic-field conditions. [Matschke and Mudigonda](https://arxiv.org/abs/2103.09814v2) study the union over rational invariants and count fields associated to a fixed squarefree part. Here the squarefree parts can grow with the field bound. We do not settle their Conjecture 1.4 about irrational invariants. We have not independently verified the cited preprint proofs.

## Examples and checks

| $j$ | First field discriminant | Second field discriminant |
| ---: | ---: | ---: |
| 12,167 | 41,756 | 67,185,404 |
| −15,625 | −69,412 | −70,036,708 |
| −5,545,233 | −30,436 | −20,483,428 |
| 104,487,111 | 573,308 | 248,242,364 |

Run `python3 check_good.py` for the eight sets of invariants and 1,600 polynomial specializations. In the output each pair $(a,b)$ denotes $a+b\sqrt{D_K/4}$. Run `gp -q -f check_conductor.gp` to reconstruct the curves and compute the conductor ideals with PARI/GP. Version 2.17.2 returned norm one in each case. The finite computations illustrate the proof and play no role in the asymptotic bounds. Rebuild with `latexmk -pdf good.tex`.
