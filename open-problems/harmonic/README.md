# The sharp loss in the harmonic bound for meeting times

Prepared for Willy Nilsson with AI assistance. We make no claim of priority. Literature searches are incomplete.

[Read the paper](harmonic.pdf) · [Standalone TeX](harmonic.tex) · [Sources and proof review](review.md)

For a finite irreducible reversible continuous-time Markov chain, let M be the largest expected first meeting time of two independent copies. Let g(z) be the mean time from stationarity to hit z. Replace g(z) by the larger of g(z) and the pairwise variation mixing time τ, then take the stationary weighted harmonic mean H. The paper determines the largest possible loss F = H/M as a function of the number n of states. The same orders hold with τ set to zero.

[Aldous and Fill, Open Problem 14.8](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=463) asks if F is bounded. **Earlier work already reports a negative answer.** [Sen Cao](https://api.datacite.org/dois/10.5281/zenodo.24821986) reports divergence on unweighted spiders. [Adrián Vázquez Velasco](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/analysis-probability-and-optimization/s0706-aldous-fill-harmonic-meeting-cubic/PROOF.md) gives cubic examples. Cao’s full text was inaccessible during review, so the extent of quantitative overlap is uncertain.

## Sharp orders up to constant factors

Write L = log n. The graph rows refer to continuous-time simple random walk with jump rate one on a connected simple undirected graph.

| Family | Supremum of F |
| --- | --- |
| All reversible chains | n / L³ |
| Symmetric generators, including the unit-rate restriction | √n |
| All simple graphs | n^(3/5) |
| Trees | √n / L^(3/4) |
| Regular graphs | n^(1/3) / L |
| Graphs of maximum degree at most three | n^(1/3) / L |

- **Theorem 1** has a weighted tree construction of maximum degree three for the general bound. It also gives an upper bound in terms of the smallest stationary mass.
- **Theorem 2** gives the joint dependence on average and maximum degree bounds. For 3 ≤ d ≤ Δ ≤ n with average degree at most d and maximum degree at most Δ, take the minimum of (n²d)^(1/4), (nΔ)^(1/3), √(nd)/L^(3/4), (ndΔ)^(1/3)/L and n^(3/5).
- **Theorem 3** gives the regular upper bound whenever the ratio of maximum to minimum degree is bounded. For each fixed d ≥ 3 the matching d-regular lower bound holds at every sufficiently large n with nd even. Its constant can depend on d. The degree-four case covers odd n for the supremum over regular graphs.

## Reproduce the checks

Use pdfLaTeX with AMS, Latin Modern and standard formatting packages. For the numerical checks use Python 3, NumPy and SciPy with assertions enabled.

~~~
pdflatex -halt-on-error harmonic.tex
pdflatex -halt-on-error harmonic.tex
pdflatex -halt-on-error harmonic.tex
python3 check_harmonic.py
~~~

Compare [harmonic_checks.txt](harmonic_checks.txt). The [script](check_harmonic.py) solves finite hitting and product-chain equations, checks the mixing threshold and Green identities, tests the two-edge cut estimates for degrees three through eight, and checks 528 choices of degree parameters. Last digits may vary by numerical library. The parameter sweep checks scale arithmetic and does not construct graphs of those large orders. The asymptotic results rely on the written proofs. This draft has not undergone independent journal review or formal verification.
