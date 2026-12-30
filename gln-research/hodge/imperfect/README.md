# The Brauer group and cycles invisible on geometric fibers

Willy Nilsson · Research draft with substantial AI assistance · 30 December 2026

[Paper](defect.pdf) · [LaTeX source](defect.tex) · [Finite checks](check_defect.py)

## Proposed result

Let $X$ be a smooth projective separably rationally connected threefold over an algebraically closed field $k$ of characteristic $p>0$. Put $B=\operatorname{Br}(X)[p^\infty]$. For every separably closed extension $K/k$ the paper gives a canonical isomorphism

$$
\ker\big(\mathrm{CH}^2(X_K)\to\mathrm{CH}^2(X_{\bar K})\big)
\simeq B\otimes_{\mathbf Z}K^\times .
$$

One family over an abelian variety accounts for every element of these kernels. Over arbitrary extensions there is an injection for the characteristic-primary part. The paper also computes the torsion in the two middle crystalline cohomology groups.

On **smooth test schemes** the comparison from the étale to the fppf sheafification of relative $K_0$ is surjective with kernel $B\otimes\mathbf G_m$ on the étale site. In characteristic two, the examples in Section 6 have a separable rational parametrization of degree two over the prime field and geometric Brauer group $(\mathbf Z/2)^b$ for any prescribed $b\ge 1$. This gives a proposed negative answer to [Benoist and Wittenberg, Remark 2.2](https://arxiv.org/abs/1909.12668v5). The examples build on [Ambrosi and Ancona](https://arxiv.org/abs/2503.12979v1).

## Review and reproduction

- Sections 2–3 use logarithmic duality and a family of curves. Section 4 tests an element of order $p$ with coefficients of sufficiently high order to see the full exponent of $B$.
- Section 5 compares the sheaves, describes the choices of splitting and gives bounds over function fields. Section 6 checks the local norm conditions, including at the boundary, and computes the entire geometric Brauer group.
- Inputs include the [very free curve](../very-free/), [integral incidence](../incidence/) and [Chow functor](../chow-functor/) drafts. The proof of the negative answer uses the field calculation and the examples.

Run `python3 check_defect.py` with standard Python 3. It tests the discriminant and its derivatives in 13 configurations over the field of eight elements and checks 3,056 finite coefficient pairings. These tests do not verify the geometry, sheaf arguments or duality. Rebuild with `latexmk -pdf defect.tex`.

This manuscript has not received external peer review. The literature search is incomplete and no priority is claimed.
