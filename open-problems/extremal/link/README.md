# The lollipop profile for voter consensus under link dynamics

Prepared for Willy Nilsson with AI assistance. We make no claim of priority. Literature searches are incomplete.

[Read the paper](link.pdf) · [TeX source](link.tex) · [Literature and review notes](review.md)

Each update chooses a uniform edge and a uniform direction of copying. A lollipop consists of a clique and a path from one clique vertex through all remaining vertices. Write N for the total number of vertices. The maximum mean over lollipops is asymptotic to cN⁴ individual updates. In units of N updates the asymptotic is cN³.

| Initial colors | Unique limiting clique fraction | c |
| --- | --- | --- |
| Uniformly placed floor(N/2) zeros and ceil(N/2) ones | (0.5604, 0.5606) | (0.01150485, 0.01150487) |
| All distinct | (0.5652, 0.5653) | (0.02058096, 0.02058099) |

Theorem 2 gives the profile for exchangeable initial colors under a pointwise convergence condition on normalized sampling probabilities. The same sharp bound holds on a larger class of graph sequences. A vertex set of diameter o(N) must admit a shortest path from that set to a vertex using all but o(N) vertices outside the set. Within this class, asymptotic equality requires the indicated limiting proportion and o(N²) missing edges inside the set.

**The unrestricted maximum over all connected graphs remains open.** The paper determines the limiting optimization on lollipops and the broader class above. It gives no exact maximizing integer clique size at finite N. This is the third of the update rules distinguished by Iwamasa and Masuda. See the [invasion paper](../binary/README.md) for a uniform sender and the [voter papers](../voter/README.md) for a uniform receiver.

## Reproducing the proof

The analytic proof of existence, uniqueness and the limit profile is in Sections 2–4. Sections 5 and 6 derive two spectral series and prove the error bounds for the numerical intervals in Theorem 1. The proof of the decimal enclosures uses [check.py](check.py). It requires Python 3 and python-flint. In a fresh virtual environment, run

~~~
python3 -m pip install python-flint==0.9.0
python3 check.py
~~~

Compare [check.txt](check.txt). The full interval calculation took about four minutes of CPU time on the test machine. Each of four derivative signs and both bounds on each optimal value is tested by a strict interval comparison. A failed check raises an exception. The calculation uses no external inputs. Its mathematical justification depends on the series and estimates in the paper.

The TeX source includes its figure data and bibliography. It requires pdfLaTeX with the AMS packages, Latin Modern and PGFPlots 1.18 or later.

~~~
pdflatex -halt-on-error link.tex
pdflatex -halt-on-error link.tex
pdflatex -halt-on-error link.tex
~~~

## Additional tests

The optional numerical tests use NumPy and SciPy. They do not enter the proof. Single-threaded BLAS suffices.

~~~
cd tests
export OPENBLAS_NUM_THREADS=1
python3 lollipop.py
python3 finite.py
python3 continuum.py
python3 plot.py
~~~

- [lollipop.txt](tests/lollipop.txt) compares the forward binary equations on actual lollipops to the backward coalescent. The attachment is distinguished from the other clique vertices. The two middle columns count individual updates divided by N⁴.
- [finite.txt](tests/finite.txt) compares the binary determinant and direct subset equations on the finite comparison path. It also compares binary and all-distinct times on two mesh sizes with their limiting series.
- [continuum.txt](tests/continuum.txt) gives floating-point evaluations of both limiting profiles and the numerical optima at two truncations.
- [plot.txt](tests/plot.txt) supplies the curves in Figure 1. It is an illustration. The strict decimal bounds use a separate interval calculation.

This research manuscript has not undergone independent journal review or formal verification.
