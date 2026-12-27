# The longest voter consensus time

Prepared for Willy Nilsson with AI assistance. We make no claim of priority. Literature searches are incomplete.

A uniformly chosen vertex copies a uniformly chosen neighbor. The graph is connected, simple and undirected. The optimization is over all such graphs of a given order, with no restriction on the number of edges.

**For sufficiently large N, a pair of cliques joined by a path is the unique maximizer up to isomorphism for each of the two main initial laws.** The clique sizes depend on the law. Each path endpoint is a designated clique vertex. The path uses every other vertex in its interior.

| Initial colors | Size of each clique | Maximum, in units of N updates |
| --- | --- | --- |
| Uniform assignment of floor(N/2) zeros and ceil(N/2) ones | floor(N/3) | asymptotic to N³/108 |
| All labels distinct | nearest integer to N/3 | asymptotic to N³/54 |

At N = 3k + 2, the balanced start favors cliques of size k and the all-distinct start favors size k + 1. The proof gives no explicit threshold in N. The eventual statement can fail for small N. For example, among the three neighboring choices tested at N = 8, cliques of size 3 beat those of size 2 even for the balanced binary start.

## Reading order

1. [Sharp asymptotic consensus times for the voter model](voter.pdf) · [TeX](voter.tex) · 21 pages. Theorems 1 and 2 give the sharp leading constants and stability. For exchangeable initial colors with pair disagreement probability q and limit inferior at least 1/2, the maximum in **individual updates** is qN⁴/54 + o(N⁴). Every asymptotically maximizing sequence has two dense end sets of size N/3 + o(N) at that same graph distance. Sections 7–9 finish the mass inequality in Proposition 7 with a finite computer-assisted proof.
2. [Which barbell maximizes voter consensus time?](optimal.pdf) · [TeX](optimal.tex) · 36 pages. Theorem 1 proves eventual uniqueness throughout a fixed neighborhood of the limiting geometry, without a computer. Corollary 2 uses the first paper for the global conclusion. Write n = N/3 and V = (n³ + n²)/2 + n log(N)/(2π). In units of N updates the all-distinct maximum is V + O(N) and the balanced maximum is qV + Hn² + O(N), with q = 2 floor(N/2) ceil(N/2) / [N(N−1)] and 1/16 < H < 1/8. Section 10 gives a determinant for H. Section 15 resolves the all-distinct tie with a gap of order log N.
3. [Which initial colors change the optimal voter graph?](exchangeable.pdf) · [TeX](exchangeable.tex) · 11 pages. Theorems 1 and 2 reduce the exchangeable problem to at most three size pairs and give the leading comparison at the transition. In particular every fixed number of independent equiprobable colors gives the balanced-start graph eventually. If the number of colors is asymptotic to γN/log N, at N = 3k + 2 the preference changes at γ ≈ 2.46875074. The comparison leaves the exact critical window unresolved. Section 2 proves a first-difference formula for general rewards on a killed coalescing interval.

The [literature note](literature.md) explains what was suggested in 2014, what was already known, and how the update rules differ. The [review notes](review.md) identify delicate steps and distinguish proof dependencies from numerical checks. The conclusions are manuscript claims developed with AI assistance. They have not been independently peer-reviewed or formally verified.

## Reproducing the proof

In a copy of this folder, run the following commands. For the finite part of the proof use a C++20 compiler with signed 128-bit integer support and Python 3. The included transcript can be checked for coverage in seconds. A full verifier run takes roughly two hours of CPU time on the test machine.

~~~
cd check
python3 transcript.py intervals.txt
g++ -std=c++20 -O3 -ffp-contract=off verify.cpp -o verify
python3 run.py > my-run.txt
python3 transcript.py my-run.txt
cd ..
~~~

[intervals.txt](check/intervals.txt) records all 242 calls. [coverage.txt](check/coverage.txt) summarizes the disjoint interiors of the tail bands and cell counts, totaling 1,736,578 base cells. Each call must terminate successfully with UNRESOLVED=0. Pending regions in intermediate lines are passed to further tests. The proof uses the C++ integer tests and the analytic boundary arguments together. The Python transcript parser checks that successful calls cover all required ranges. It cannot certify the arithmetic inside a call.

To run just one row, for example row six, use `python3 run.py 6` inside the check directory. Partial runs cannot be passed individually to the full coverage checker. For a split run, give the checker all the output paths as separate arguments. The driver accepts the rows in any order.

The [replay notes](review.md#complete-replays) describe two further complete runs. From the check directory, `python3 compare.py` compares both with the original after checking coverage.

## Rebuilding the papers

All three sources are standalone and include their own bibliographies. Use pdfLaTeX with the usual AMS, Latin Modern and formatting packages. Repeat to resolve the references.

~~~
for paper in voter optimal exchangeable
do
  for pass in 1 2 3
  do
    pdflatex -interaction=nonstopmode -halt-on-error "$paper.tex"
  done
done
~~~

## Additional tests

These diagnostics do not enter the proofs. Python's standard library suffices for the small-graph test. The other three Python diagnostics use NumPy and SciPy.

~~~
cd tests
python3 small.py
python3 lump.py
python3 interval.py
python3 flux.py
g++ -std=c++20 -O3 -ffp-contract=off -I../check \
    -fsanitize=undefined -fno-sanitize-recover=all dbtest.cpp -o dbtest
./dbtest
~~~

- [small.txt](tests/small.txt) gives exact rational answers from both forward binary and backward coalescent equations for the 142 connected simple graphs through order six, up to isomorphism, and six selected barbells. At orders four through six the path maximizes both means.
- [lump.txt](tests/lump.txt) contains the numerical comparison of three nearby barbells for each order from 6 to 22. Its columns are N, left size, right size, path length in edges, all-distinct time and balanced time. These finite examples give no estimate of the eventual threshold.
- [interval.txt](tests/interval.txt) reports the full subset-generator checks of the determinant, endpoint survival and 1,476 joint probabilities. It gives the numerical estimates H ≈ 0.08669977 and H₀ ≈ 0.29468541. Only analytic estimates for these constants are used in the proofs.
- [flux.txt](tests/flux.txt) compares the one-site cosine formula to an independent transition matrix and evaluates finite-length arrival counts.
- [dbtest.txt](tests/dbtest.txt) records a separate check of logarithm bounds, mass calculations and pair tests against long double formulas and an all-state relaxation. [sanitizer.txt](tests/sanitizer.txt) records the selected verifier runs with undefined-behavior checks enabled.
