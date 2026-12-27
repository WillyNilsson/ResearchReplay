# Reaching a boundary vertex whose increasing event occurs

**Research draft for independent review. We make no claim of priority.** Literature searches are incomplete.

[The six-page paper](relay.pdf) gives a candidate proof of [Flammant’s Conjecture 2.2](https://arxiv.org/abs/2609.03492v2) and the equivalent question [Physics Commons PC-90611](https://openrsi.foundation/openrsi-physics/commons/p/PC-090611/). Its [source](relay.tex) is standalone. The [literature and review notes](literature.md) identify nearby results and limits of the priority check.

## Main result

Let the conditional error δ be the probability of missing every successful boundary vertex given that the source reaches the boundary. If the increasing event attached to each vertex fails with probability at most ε, the proof gives

\[
 \varepsilon\ge \delta\exp\left[-2\sqrt{(1-\delta)/\delta}\,
                    (\pi-\arcsin\sqrt{\delta})\right]\qquad(\delta>0).
\]

In particular δ is at most \((4\pi^2+o(1))/\log^2(1/\varepsilon)\), uniformly in the instance. The sharp general rate is unknown. The tree examples already force a worst-case error of order at least \(\sqrt\varepsilon\).

## Exact match to PC-90611

* The problem allows finite undirected graphs with parallel edges, a single origin and common edge probability in (0,1). These are special cases of Theorem 1. Its reachability convention includes paths of length zero.
* The event at each boundary vertex may use auxiliary randomness shared with all the other events. The assumption only concerns the individual conditional probabilities given the edge configuration. At the start of Section 4 the function \(d_i\) is precisely the conditional error of vertex \(i\). For any dependence, the conditional probability of jointly missing every reached vertex is bounded by the minimum of the \(d_i\) over reached vertices. The empty minimum is one. A common uniform random variable would attain that bound.
* The quantity divided by the contact probability is the probability of contact without success. Formula (10) in the paper and the following argument bound that conditional ratio even when contact is arbitrarily rare. The estimate has no dependence on the number of vertices or edges.
* Theorem 1 also permits countable independent networks and directed arcs. Theorem 2 extends the finite result to random-cluster hypergraphs with cluster weight at least one, optionally equipped with extra independent arcs.

## Proof and checks

The proof attaches independent leaves in a fixed order. The increments of minus the logarithm of the avoidance probability increase as an available source edge is made more likely to open. This follows by conditional association. A quadratic inequality for the derivatives then survives each exploration step.

[An alternative derivation](alternative.pdf) for independent edges uses continuously varying terminal marks. Its [source](alternative.tex) is also standalone. These are two proofs of the same result.

Run each build command twice with a standard TeX Live installation. The finite checks use Python 3 and NumPy.

~~~
pdflatex -halt-on-error relay.tex
pdflatex -halt-on-error alternative.tex
OPENBLAS_NUM_THREADS=1 python3 check_relay.py
OPENBLAS_NUM_THREADS=1 python3 check_flammant.py
~~~

The outputs are [relaychecks.txt](relaychecks.txt) and [checks.txt](checks.txt). The numerical discrepancies can vary slightly across platforms. The proofs use no numerical checks. Separate AI review examined both arguments. No human peer review or formal verification is claimed. This work was prepared locally with AI assistance for Willy Nilsson.
