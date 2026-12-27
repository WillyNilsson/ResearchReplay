# Small color classes on nonorientable surfaces

[Manuscript](small.pdf) · [LaTeX](small.tex) · [Figure](strip.tex) · [Source checks](literature.md) · [Lean declarations](lean/axioms.txt)

Prepared for Willy Nilsson, December 2026. AI-generated research draft for expert review. We make no claim of priority. Literature searches are incomplete.

## The questions

[Nakamoto and Ozeki](https://ajc.maths.uq.edu.au/pdf/67/ajc_v67_p101.pdf) asked three numbered questions in 2017, with two parts in the first. The surface is fixed. Local planarity means sufficiently large representativity, with the threshold allowed to depend on the surface and on the desired relative size of a color class. Write W for the length of a shortest noncontractible cycle and n for the number of vertices.

| Question | Result in the manuscript |
|---|---|
| 16, quadrangulations | Yes. A three-colorable quadrangulation maps to an odd cycle of length Ω(W), so three colors suffice with one class of size O(n/W). |
| 16, even triangulations | No. There are four-chromatic projective examples of maximum degree ten and unbounded W in which every color class in every four-coloring has size at least (1/6 − o(1))n. |
| 17 | Yes. A quadrangulation has a four-coloring with a singleton and another class of size O(n/W). On the projective plane the bound ⌊2√n⌋ − 2 holds with no width hypothesis. |
| 18 | Yes. Five-chromatic even triangulations have a five-coloring with a singleton and a class of size O(n/W). This uses a structural theorem of Nakamoto. For the projective plane the bound ⌊2√n⌋ − 2 is proved without a width assumption and independently of that theorem. |

For Questions 17 and 18 the manuscript follows the paper’s small-class convention of an upper bound εn. The questions print equality with εn, which is impossible for general real ε by integrality. The nonorientable questions have been treated separately from Question 15 on arbitrary orientable maps.

The main estimate is a distributional result. Each vertex receives the singleton color with probability O(1/W²) and the other designated small color with probability O(1/W). In particular there is a weight-sensitive version for the latter color. The proof uses a random vertex as a puncture and controls the periods of a height function, with a change of scale depending on distance from that vertex. The projective estimate has a separate elementary proof using planar duality.

## Verification

The negative result uses a punctured antipodal cube with an inserted cylinder. [check_tubes.py](check_tubes.py) constructs finite examples, checks the surface via circular links and Euler characteristic, checks the even degrees, the four-coloring and the integral chain identity used in Lean. On the first three examples it finds the exact edge-width by an independent parity-cover search. The fourth example has 50,164 vertices. See [examples.txt](examples.txt).

    python3 check_tubes.py
    python3 check_tubes.py 9 24 --width --save example.json

The [Lean 4.28.0 project](lean) proves the color-forcing and counting argument for every length of the cylinder under the stated chain identity and proper-coloring hypotheses. It uses only the Lean standard library. The main theorem is Tubes.tube_lower_bound. The three local source modules establish the repeated triple on the initial ring, its propagation through a layer, and the total lower bound of 2N occurrences per color in N layers. The explicit reduction to seven integral sign tests is checked by ordinary kernel reduction. The construction of the projective base, the topological proof of the chain identity, edge-width, and the positive results remain written mathematics.

    cd lean
    lake build
    lake env python3 verify.py

The [Lake build](lean/lake-build.txt) and [kernel replay](lean/replay.txt) succeeded. The three named results report only propext, Classical.choice and Quot.sound. The PDF builds with two runs of pdflatex on small.tex with strip.tex in the same folder.
