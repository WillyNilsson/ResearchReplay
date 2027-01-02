# Counting ordinary multiple values of the elliptic Wronskian

[Manuscript](Ordinary.pdf) · [LaTeX source](Ordinary.tex) · [Reconstruction and definitions](../apparent/InverseData.pdf)

For fixed diagonal period data on a marked torus, how many configurations of $m$ apparent pairs give **exactly $m$ distinct equations** with transverse position branches?

The draft proposes the asymptotic

$$N_m=\left(1+O(e^{-\delta m})\right)\frac{2^{m(m-1)}}{m!}$$

for generic period data on every fixed torus and arbitrary weights at the four half-periods. The upper bound $2^{m(m-1)}/m!$ holds without a genericity assumption for the diagonal data in the theorem. Only admissible, ordinary values contribute. The count concerns configurations on the marked torus, without ordering the equations or the pairs.

## Where to check the proof

- **Sections 1 and 2.** Intersection theory gives an upper bound. In a product limit the squared determinants of sign matrices count transverse selections of branches. [Bourgain, Vu and Wood, Corollary 1.2 and Theorem 1.4](https://arxiv.org/abs/0905.0461v1) supply the singularity estimates for independent entries.
- **Section 3.** A selection of $m$ branches can share a limiting value with additional branches. All affine dependence on the signs cancels through second order. The proof calculates the first obstruction at order three, including clusters at the fixed sites.
- **Sections 4 and 5.** A residue and a two-coordinate averaging test show that the extra branches separate for the selected matrices. This is the step needed to count ordinary values. The proof does not assume a generic projection of the Veronese variety.

The large-$m$ threshold is ineffective for practical purposes. No formula for the exact generic count at each small $m$ is claimed. These are unrefereed arguments.

## Numerical check

Run `python3 check_cubic.py` with NumPy. [Source](check_cubic.py) · [Transcript](check_cubic.txt)

The example has ten pairs, eleven limiting sign lifts and two choices of fixed weights. The test solves the root and jet equations directly and checks the predicted third-order obstruction, both at fixed positions and along the perturbed intersection, plus its residue. It tests local expansions. The example itself has short integer relations and supplies no evidence about the asymptotic frequency of the sign conditions.
