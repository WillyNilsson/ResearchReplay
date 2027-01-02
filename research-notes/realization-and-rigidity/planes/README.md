# Tensor spectral prices on every CAT(0) plane

**Willy Nilsson** · Research draft with substantial AI assistance from ChatGPT and Codex · January 2027

[Manuscript](Planes.pdf) · [LaTeX](Planes.tex) · [Numerical test](check_planes.py) · [Recorded output](check_planes.txt)

The paper gives a proposed affirmative answer to the two-ray price question of [Gao, §9](https://hexagonmath.org/pdf/2701.00757v1#page=18) for Hadamard surfaces, including the full hyperbolic plane. All the indicated prices are compatible over each fixed field. The geometric approximation works without any tensor results.

- Theorem 1 treats complete CAT(0) spaces homeomorphic to the plane. Theorem 4 gives a dimension-independent construction for metrics with flat slices and a convex transverse length coefficient. It gives quadratic relative accuracy in the step size on compact sets.
- Corollary 5 passes to arbitrary smooth Hadamard surfaces using Fermi coordinates. Proposition 6 gives an exact formula for a step and the direction of the error for a coefficient independent of the transverse index.
- Proposition 7 first embeds a finite sample from a singular CAT(0) plane isometrically in a Euclidean cone surface with finitely many singularities. The proof uses [Reshetnyak majorization, 9.54–56](https://arxiv.org/abs/1903.08539v6). Lemma 8 smooths the cone points.

The price assertion uses [Gluing, Theorem 1](https://github.com/WillyNilsson/ResearchReplay/blob/6d378078424c99ffeb1c40cbd455655145a0a648/research-notes/realization-and-rigidity/gluing/Gluing.tex#L97-L100) and [OpenAI’s limit construction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex#L152-L165). The paper leaves general higher dimensional Hadamard manifolds open.

Run `pdflatex -no-shell-escape Planes.tex` twice, then `python3 -B check_planes.py` with mpmath 1.3.0. The numerical test minimizes over all crossings at 16 discretizations of two endpoint pairs. It bounds the convex objective by interval evaluation of its value and gradient at the trial point. The proof does not depend on these tests.

Proposed arguments for independent review. No priority claim or formal verification.
