# Geodesics through cubes

**Willy Nilsson** · Research drafts with substantial AI assistance from ChatGPT and Codex · January 2027

[Degree and monodromy](GeodesicDegree.pdf) · [LaTeX](GeodesicDegree.tex) · [Certificates](check_geodesics.py) · [Output](check_geodesics.txt)

[Which maximal cells can a cubical geodesic visit?](Feasibility.pdf) · [LaTeX](Feasibility.tex) · [Finite checks](feasibility.py) · [Output](feasibility.txt)

Two questions from [Ardila, Owen and Sullivant, §8](https://arxiv.org/abs/1101.2428v1) lead to the same variables. Record the time at each change of cell and regard a moving coordinate as an edge from the event where it starts to the event where it finishes. Its squared speed is a flow. See also [the distance formula in the cubical paper](../cubes/Cubical.pdf), Theorem 5.

## Proposed results

**Algebraic complexity.** Through a strict sequence with $m$ internal events, the degree of the breakpoint tuple is at most $2^m m!$. The draft gives unit-cube examples attaining this bound with full symmetric Galois group. The number of coordinates in these examples can be large. In a smaller family with a path of interior jobs the degrees are $2^{2m-1}$ for $m\ge2$, starting with the $S_8$ example of Ardila, Owen and Sullivant.

- Theorem 1 counts roots with independent squared displacements by bipolar orientations, then accounts for square roots and cuts where no job continues.
- Theorem 2 gives full symmetric monodromy for a connected interior graph with both boundary jobs at every event, even with fixed positive interior coefficients.
- Proposition 4 and Theorem 5 give a connected partition formula and a test for degree loss. A four-cycle drops from 224 to 216 when all interior lengths are one. The obstruction is an equilibrium over the complex numbers.

**Feasibility.** The second paper proposes a criterion for Problem 8.2, with no endpoint variables. It uses flow inequalities on the event graphs. For an ascending antichain poset with $k\ge3$ maximal cells, the test has $k-3$ time variables. Through four cells it always succeeds. At five cells it becomes a count inequality. In width two with consecutive maximal cells sharing an active coordinate, feasibility is equivalent to balance of a binary word, a condition from the theory of Sturmian sequences.

## Reproduction

Run in this directory with Python 3, mpmath and SymPy. The checks were run with Python 3.12.14, mpmath 1.3.0 and SymPy 1.14.0.

```sh
python3 -B check_geodesics.py
python3 -B feasibility.py
latexmk -pdf -latexoption=-no-shell-escape -outdir=build GeodesicDegree.tex Feasibility.tex
```

The first program uses high-precision predictions to place candidate balls. It then uses exact Gaussian rational arithmetic to check the original four coupled equations, their Jacobian and a derivative bound in each ball. The tests certify 216 and 224 distinct simple **complex** roots at two parameter values. These are lower bounds at explicit inputs. The general upper bounds, the branch computation and the interpretation as a field degree depend on the written proofs. There is only one minimizing geodesic between two points in the cubing.

The second program compares 4,096 strict flow tests with direct enumeration and checks all binary words through length 12. Neither script establishes priority. The general specialized Galois problem without the boundary hypotheses and a polynomial time bound for the general feasibility test remain outside these results.
