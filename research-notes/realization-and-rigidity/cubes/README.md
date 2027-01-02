# Hadamard limits, barycenters and tensor prices on CAT(0) cube complexes

**Willy Nilsson** · January 2027 · Research draft with substantial AI assistance from ChatGPT and Codex.

[Manuscript](Cubical.pdf) · [LaTeX](Cubical.tex) · [Exact checks](cubical.py) · [Output](cubical.txt)

## Main claims for review

For a finite CAT(0) cubing with $n$ hyperplanes, take the usual coordinate embedding in a box, with one coordinate per hyperplane. Each hyperplane may have its own edge length. We propose an explicit bounded-curvature real analytic Hadamard metric $g$ on $\mathbb R^n$ satisfying

$$0\le d_Q(a,b)-\lambda^{-1}d_g(\lambda a,\lambda b)\le n/\lambda$$

simultaneously for all points of the cubing. This gives an isometric embedding into an asymptotic cone of one smooth manifold. The bound also applies to the usual orthants describing spaces of phylogenetic trees, by truncation.

- The geometric argument implies that the Izeki–Nayatani invariant vanishes on the completion of every nontrivial CAT(0) cubing, even in unbounded dimension. The Wang spectral gap of any finite weighted connected graph with this target equals the ordinary scalar gap. For context, [Toyoda, end of §3](https://arxiv.org/abs/1102.0729v4) records a previous bound of $1/2$ for the invariant.
- The distance formula for cubical cells with the $\ell_p$ metric, $1<p<\infty$, maximizes a weighted sum of powers of inclusion probabilities over random sets of pairwise noncrossing hyperplanes. At $p=2$ this gives a second-order cone program and recovers a geodesic from an optimal flow.
- The separate conclusion on tensor prices uses [the coordinate addition theorem](../hyperbolic/Hyperbolic.pdf), Theorem 11, and OpenAI's spectral calculus as cited in the paper. Neither the geometry nor the spectral gap argument requires this input.

## Checks and limitations

Run `python3 -B cubical.py` here with the Python standard library. The script tests 28,534 endpoint schedules, 96,672 rational calibration inequalities and two exact flow examples. Compile the paper with three passes of `pdflatex -no-shell-escape Cubical.tex`. The checks illustrate the distance argument. They do not verify curvature, the ultralimit or the tensor construction. We have no general extension to arbitrary CAT(0) complexes. No priority claim is intended.
