# Disjoint forward clusters in mixed percolation

**Research draft for independent review. We make no claim of priority.** Literature searches are incomplete.

The [seven-page paper](mixed.pdf) and [standalone TeX source](mixed.tex) give a counterexample to the conjecture immediately following Theorem 3.6 on p. 434 of van den Berg, Häggström and Kahn (2006). See the [literature note](literature.md) for precise journal and preprint locations and a summary of the priority check.

* Two transitively oriented triangles connected by one undirected bridge suffice. At common opening probability 9/10, write X and Y for the indicators of the arcs from the two sources to their respective middle vertices. Given disjoint forward clusters, the covariance of X and 1−Y is −2151279/195384484. The conjecture requires this covariance to be nonnegative.
* For every fixed opening probability in (0,1), the signed covariance can approach −1/4, the general lower bound for two indicators. The examples can be made simple, planar and bipartite, with any prescribed lower bound on girth.

* Section 3 gives an association theorem with an exact threshold for penalties on crossing edges. Section 4 bounds the unweighted covariance in terms of the interior undirected edge probabilities and gives matching first-order asymptotics. For functions of clusters observed after the interior undirected edges are removed, the infimum is exact at every fixed list of probabilities.

Run the following commands in this folder with pdfLaTeX, TikZ and Python 3 installed.

~~~
pdflatex -halt-on-error mixed.tex
pdflatex -halt-on-error mixed.tex
python3 check.py
python3 repair_check.py
~~~

[The checker](check.py) uses only the standard library, enumerates all 128 configurations and obtains the two clusters by reachability. [The recorded output](checks.txt) uses both conventions for isolated roots. The second theorem has a direct limiting proof in the paper.

The work was developed with AI assistance for Willy Nilsson and has not undergone independent journal review.

## Lean proof

The checked [Lean project](lean/BHK.lean) covers the six-vertex counterexample and the unequal-probability covariance formula. The root file audits eight declarations. For example, [Event.lean](lean/BHK/Event.lean) proves the disjointness criterion from the graph and [Example.lean](lean/BHK/Example.lean) states the contradiction to the proposed inequality. The covariance formula for variable probabilities is in [Covariance.lean](lean/BHK/Covariance.lean). Sections 2–4 are justified by the written arguments in the PDF.

With Lean 4.28.0 and Git installed, run the following in the lean directory. Mathlib and its dependencies are pinned in the manifest.

~~~sh
lake exe cache get
lake build BHK
lake env python3 verify.py
~~~

There are no compiled objects in the packet. We built against a local copy of the dependencies, then compiled the project in an empty directory and replayed all seven project modules through Lean's kernel. See [the build log](lean/lake-build.txt), [axiom reports](lean/axioms.txt) and [replay log](lean/replay.txt). The audited theorems use only propositional extensionality, classical choice and quotient soundness.
