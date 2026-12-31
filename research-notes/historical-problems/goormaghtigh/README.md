# Rational points on Goormaghtigh curves and the length pair (16,5)

[Paper](goor.pdf) · [LaTeX](goor.tex) · [The lower bound](rank16.tex) · [The upper bound](upper16.tex)

Research draft by Willy Nilsson with substantial AI assistance. No priority claim, external peer review or formal verification of this paper.

The number 31 is a string of five ones in base 2 and three ones in base 5. The other known example is 8191. Goormaghtigh's conjecture says these are the only numbers with two such representations of length at least three. **The full conjecture remains unresolved by this note.**

We study the smooth complete curve associated with `1 + x + ⋯ + x^15 = 1 + y + ⋯ + y^4`. Two new graph intersections give classes of degrees 9 and 12 before subtraction of the point at infinity. Together with the six classes from [justin's paper](https://hexagonmath.org/abs/2612.03306v2), they give rank at least eight for its Jacobian. Every further rational point forces rank at least nine. These lower bounds use exact finite computation and algebraic geometry.

The matching upper bound depends on the completed-function and central-order statements in the note. We indicate precisely how we use [constantterm/gln](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474) and [the December 25 OpenAI preprint](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/paper.pdf). We have not independently verified these upstream proofs. Under these inputs the rank is eight and the rational points are exactly infinity, (0,0) and (0,−1). This conclusion for (16,5) does not use Baker's explicit abc conjecture or the previous spectral reduction.

The comparison method, original twelve other rank comparisons and conditional reduction to 17 pairs are due to justin. With the additional assumptions stated in Corollary 2, this leaves four length pairs, (14,5), (18,5), (20,5) and (22,5). We have not checked all steps of the initial reduction. We make no claim to have resolved those four.

## Reproduce the (16,5) result

Use Python 3.10 or later with NumPy and SymPy, and a C++17 compiler. Leave assertions enabled. The following commands need no external tables. Omit `-fopenmp` to run on one thread. The two longer calculations take minutes on a contemporary CPU.

```sh
python3 classes16.py
python3 check_signs.py 16
g++ -std=c++17 -O3 -march=native -fopenmp enumerate.cpp -o enumerate
OMP_NUM_THREADS=2 ./enumerate 16 1202605 > traces16.csv
python3 rank16.py traces16.csv
```

* `classes16.py` computes the eight rows and six possible extra directions in Proposition 3 by full linear algebra modulo 128. It checks all six increases to rank nine.
* `check_signs.py` imports `check_bounds.py`. It proves primality, checks the discriminant resultant and computes the two tangent signs. The expected global sign is +1.
* `enumerate.cpp` counts all affine points over each finite field. `rank16.py` checks the index set, applies the explicit formula with integer intervals and gives the upper bound 9981848 millionths before parity. The resulting CSV has 93,371 data rows.
* The calculations test the finite steps in the paper. They do not prove the cited analytic results.

## Reproduce the external comparisons

The [source archive](https://hexagonmath.org/src/2612.03306v2) of justin's version 2 supplies the ancillary tables and local programs. Read the source before running external programs. Follow Section 15 of that paper, in particular `python3 -X utf8 load_tables.py` from its `anc` directory to restore the ancillary files. Set `G` below to the absolute path of the restored `anc/Goormaghtigh` directory.

```sh
python3 check_bounds.py "$G/Formula"
python3 check_signs.py
g++ -std=c++17 -O3 -fopenmp recount.cpp -o recount
OMP_NUM_THREADS=2 ./recount "$G/Formula"
(cd "$G/Jacobian" && python3 verify.py 2)
```

The first command recomputes the original 13-unit tests using 37,308 prime powers. The second checks the nodal signs in the note. At (20,5) it omits the prime 5. The recount independently recomputes all 41,724 × 18 entries in the larger trace file, including rows outside the twelve used in our comparison. Its SHA-256 digest for `traces.csv` is `9dc2a31067579de6114b7a27e1ba56be317922a77c8eda7918aace44dc6bf20f`. The last command reruns the original author's local computation at two precisions on the supplied 13 rows, including (17,4) outside the reduction list. It rewrites local verification output in the external working copy. These reruns check reproducibility. Only the (16,5) local computation here has a separate implementation.

Build the paper with `latexmk -pdf goor.tex` from this directory. The source includes the companion TeX files here.
