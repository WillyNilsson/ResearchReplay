# Reconstructing equations with apparent pairs

[Manuscript](InverseData.pdf) · [LaTeX source](InverseData.tex)

An apparent pair consists of two opposite singularities on an elliptic curve, each with exponents $-1/2,3/2$ and no logarithms. We compare equations on a marked torus. The square-root lift in §1 specifies the period matrices. With fixed positions, equality of those matrices up to conjugacy gives equality of the monodromy on the punctured torus.

## Results in the draft

- **One pair.** A geometric proof of [Chen, Kuo and Lin, Theorem 1.3](https://arxiv.org/abs/2009.00840v1) uses linear vanishing conditions and a determinant. This includes Jordan data. The construction identifies eight disjoint families of missing period data.
- **Several pairs.** At fixed nonscalar diagonal periods, the position map is a quadratic map from projective space of dimension $m-1$. Generically it normalizes a hypersurface of degree $2^{m-1}$.
- **Two pairs without fixed poles.** Allowing the torus to vary, distinct equations with the same positions and a finite period character of order $L>2$ exist exactly for $L\ge5$. At order five the sole invariant is $j=-19465109/248832$. The period order refers to the lifted translations. Local monodromy also contains $-I$.
- **Every $m\ge3$.** For any fixed weights and any torus, generic characters admit an admissible configuration with exactly $m$ different equations. Their position branches meet transversely. This includes a dense set of finite unitary characters. The proof uses a multiplication limit, Abel's theorem and an explicit recursion on sign vectors.

The first uniqueness statement is known. Its authors ask for a geometric proof at the end of their introduction. Related work includes [Chou, Wang and Wu, §6, especially Example 6.19](https://arxiv.org/abs/2604.21880v3) and [Thompson and Varchenko, §§8 and 11](https://arxiv.org/abs/1810.09001v1). The multiple-value results are proposed deductions. Priority and correctness require independent review.

## Reproduction

Run the following commands in this directory with Python 3, SymPy and mpmath.

```sh
python3 check_inverse.py
python3 check_theta.py
```

[Exact script](check_inverse.py) · [Transcript](check_inverse.txt) · [Numerical script](check_theta.py) · [Transcript](check_theta.txt)

The exact script checks the Wronskian determinant, cusp coefficients, order-five invariant, triple-value polynomial with its discriminants and resultant, and the sign construction through 16 pairs. The numerical script evaluates all twelve order-five factors up to sign via Jacobi theta functions at the predicted invariant. It supplies a cross-check only.
