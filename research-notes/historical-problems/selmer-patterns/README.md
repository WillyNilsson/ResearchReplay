# Prescribing two-primary Tate–Shafarevich groups over number fields

[Read the paper](selmer.pdf) · [LaTeX source](selmer.tex) · [Independent finite checks](check_patterns.py)

Willy Nilsson, with substantial AI assistance. Research draft, 31 December 2026. No claim of priority, peer review or formal verification.

**Main claim, Theorem 14.** Fix any number field $K$ and any finite abelian two-group $G$. A positive lower proportion of elliptic curves $E/K$ ordered by naive height have both rank zero and

$$
\mathrm{Sha}(E/K)[2^\infty]\simeq G\oplus G .
$$

Here $\mathrm{Sha}$ measures failures of the local-to-global principle for torsors. The assertion specifies the **whole** subgroup of all elements killed by some power of two. It places no restriction on the other primes. The duplicated group is forced by a perfect alternating pairing when the two-primary group is finite.

The paper seeks to prove this without a finiteness assumption, a hypothesis on $L$-functions, or any of the new OpenAI Math preprints. It gives the positive-mass part of a prediction of the [Bhargava–Kane–Lenstra–Poonen–Rains model](https://arxiv.org/abs/1304.3971). The actual limiting probabilities among all elliptic curves over a fixed field remain open here.

## Consequences

* **Simultaneous twists.** Theorem 1 gives the local parity criterion for any finite list of two-Selmer dimensions, allowing dependent twists. Theorem 14 applies to simultaneous full group prescriptions. For the trivial character and an independent list, every choice of finite paired groups is possible with rank zero, even inside fixed positive-density local conditions.
* **Every level of descent.** Corollary 16 determines the possible groups at any prescribed power of two in positive lower proportion. It also gives the corank-one counterpart modulo the divisible subgroup. Interpreting this counterpart as a statement about rank one and the entire group requires finiteness, as asserted in the [OpenAI Math preprint of 19 December](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf). We treat that interpretation as conditional.
* **Quadratic base change.** Theorem 17 realizes every paired finite two-group over a prescribed quadratic extension by base change of a positive proportion of curves. Corollary 8 gives the triangle inequalities for three elementary groups over the quadratic subfields of a locally cyclic biquadratic extension when all four base two-Selmer groups vanish.

## Points for review

1. Lemma 3 counts relaxed Selmer classes, including nontrivial conic obstructions. Section 4 detects independent pairs by a squareclass read from a symmetric quaternary form. Uniformity here means that the leading constant is independent of the list of primes. The height limit comes first.
2. Proposition 11 cuts to a graph to obtain every compatible variation of the first pairings. Sections 6 and 7 track the next obstruction through the cuts. At the varying bad primes of type $I_1$ the local equations are imposed on inertia.
3. Lemma 13 uses a three-dimensional tensor obstruction and Ramsey's theorem. Lemma 15 uses the Janzer and Milićević partition-rank result. The column test in Section 8 is what allows control of the higher lifts using one triangle of a matrix.

For close precedents, see the [Bhargava–Shankar–Swaminathan second moment bound](https://arxiv.org/abs/2110.09063), the [Bhargava–Ho–Shnidman–Smith–Swaminathan listing and related computations](https://github.com/ashvin-swaminathan/2-Selmer-statistics), [Kim and Yu](https://arxiv.org/abs/2612.30264) and [van Rijn](https://hexagonmath.org/abs/2612.12593v1). The latter two vary twists of fixed curves. We have not reviewed the full preprint listed as available upon request. The literature search is incomplete.

## Reproduction

Run `latexmk -pdf selmer.tex` and `python3 check_patterns.py` with Python 3.10 or later. The script checks the matrix obstruction in Lemma 13 by a separate row reduction, tests all 30 Lagrangians in dimension six, and checks projection quartics and the profile formulas. It is optional. These finite tests cannot verify the orbit counts, Galois cohomology, or limiting arguments.
