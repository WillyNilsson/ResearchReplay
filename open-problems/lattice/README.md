# Polylogarithmic dimension of integer lattices at fixed scale

**Research draft for independent review. We make no claim of priority.** Literature searches are incomplete. Prepared with AI assistance for Willy Nilsson.

The [six-page manuscript](lattice.pdf) answers two subquestions in Dranishnikov and Sapir's Question 3.9. The [source](lattice.tex) builds with two passes of pdfLaTeX. The [literature note](literature.md) explains what remains unresolved and which other works were checked.

For any fixed scale \(L\), the \(\ell_1\) lattice of rank \(k\) has a periodic coloring with only \((\log(k+1))^{O_L(1)}\) colors in which all monochromatic components at scale \(L\) have diameter at most \(2Lk(k+1)\). One step can move by any distance at most \(L\). The scale-two dimension therefore grows more slowly than every positive power of \(k\). It is strictly less than \(k\) for \(k\ge4\). Its first four values are \(1,2,3,3\). Whether it remains bounded over all \(k\) is open in this work.

## Lean proof

The dependency-pinned Lean 4.28.0 package is in [lean](lean). The entry point [Scale.lean](lean/Scale.lean) lists eight results and prints their axiom dependencies. From that directory, with Lean installed and dependencies available, use

```sh
lake exe cache get
lake build Scale
lake env python3 verify.py
```

The cache command is optional with an existing build of the pinned mathlib revision. For this run the package was built against locally staged copies of those dependencies. The verification script compiles into an empty temporary directory with warnings treated as errors, checks the axiom report, and runs Lean's kernel checker on all local modules. No compiled Lean files are supplied.

The definitions in [Basic.lean](lean/Scale/Basic.lean) use **q colors**, so the dimension bound is q minus one. The integer lattice is the type of functions from a finite index set to the integers. The distance sums the absolute coordinate differences. A chain is the reflexive transitive closure of the monochromatic step relation. `Periodic k L q D P` includes the common diameter and period bounds. `Exact k L q` asserts that q colors suffice and q minus one do not, even allowing arbitrary finite component diameter and dropping periodicity.

| Theorem | Scope |
|---|---|
| Scale.scale_two | For \(n>0\) and \(k<2^{3^n}\), a periodic coloring with \(8^n\) colors. |
| Scale.all_scales | For \(L>0\) and \(k<2^{2^m}\), a periodic coloring with \(2^{8L\,2^{L-1}(mL+1)}\) colors. |
| Scale.subpower | For every fixed \(L>0\) and real \(\alpha,c>0\), fewer than \(ck^\alpha\) colors suffice for all sufficiently large ranks. |
| Scale.save_one | At most \(k\) colors when \(k\ge 2^L\), \(L>0\). |
| Scale.exact_binomial | Exact dimension \(k\) when \(2k\sum_{j>L}\binom kj<2^k\). |
| Scale.exact_large_scale, Scale.exact_next | Exact dimension \(k\) for \(k\le L\) and for \(k=L+1,\ L\ge 2\). |
| Scale.first_values | Exact first four values of the dimension at scale two. |

For the general upper bound, Lean uses a finite counting version of the random-test argument with its own constants. It proves the exact finite bounds displayed in the table. The asymptotic statements with varying scale in the manuscript follow by elementary estimates. The lower bound uses the parity proof of Section 5. The separate continuous proof by Brouwer's theorem and the binomial tail estimate are given only in the paper.

## Finite checks

Run `python3 finite_checks.py` to test every Boolean labeling and every pair at Hamming distance one or two for binary trees of heights one to four. The script also checks every point of the rank-four period cell and all its scale-two edges for the four-color construction. The results appear in [checks.txt](checks.txt). These tests are separate from the proofs.
