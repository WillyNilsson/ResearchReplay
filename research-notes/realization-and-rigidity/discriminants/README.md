# Middle discriminants of surfaces and fourfolds in positive characteristic

Willy Nilsson, with substantial AI assistance from ChatGPT and Codex. Research draft, January 2027. No priority claim.

[Paper](discriminants.pdf) · [LaTeX source](discriminants.tex) · [Finite checks](check_discriminants.py)

For smooth projective varieties over $\overline{\mathbf F}_p$ of dimension $n=2$ or $4$, the draft gives an argument for

$$
[H^n_\ell(n/2)] = \sigma\langle 1\rangle\ \text{in } W(\mathbf Q_\ell)\quad(\ell\ne p),\qquad
\Delta_v=(-1)^{(b_n-\sigma)/2}\quad(v\text{ finite}),
$$

where $\sigma=\sum_i\chi(X,\Omega_X^i)$. At $p$, $\Delta_p$ is the pairing on the semilinear Frobenius-fixed **determinant line** of the whole twisted middle isocrystal. The full isocrystal can have nonzero slopes.

The application gives a common rational quadratic space for the generalized Tate part in the middle degree. For surfaces it preserves all divisor classes. This yields a common graded rational generalized Tate algebra and proves the cubic comparison for blow-ups with surface centers in the companion [cubic criterion](../cubic/).

## Proof structure and limits

- Sections 2–4 compare two isotropic reductions across a double crossing. The proof uses [Chiarellotto–Tsuzuki](https://arxiv.org/abs/1111.0779v3) over a curve, including log-crystalline base change and weight–monodromy. A length-three Witt vector calculation handles the fixed determinant at the log point, including when $p=2$.
- Section 5 constructs an embedded model by simultaneous smooth blow-ups of a finite curvilinear projection and its target. The rank-drop argument applies through dimension five. The proof in dimensions two and four requires no general resolution or weak factorization statement.
- Section 6 uses a Pfaffian to remove the part without roots of unity and the existence theorem for rational quadratic forms with prescribed localizations. It does not give a rational Frobenius operator, a comparison for arbitrary correspondences, or a proof of the Tate conjecture.

## Verification

Run the following from this directory with a standard LaTeX installation and Python 3.9 or later.

```sh
latexmk -pdf -latexoption=-no-shell-escape discriminants.tex
python3 -B check_discriminants.py
```

The script checks first variations at 29,116 projective directions over the prime fields of orders 2, 3, 5 and 7. It takes all partitions of lengths 2 through 5 with enough distinct roots in that field, and a specified family of dependencies in the omitted rows. It also checks the rank and sign identities in finite ranges, including 5,376 pairs of isotropic reductions. These are consistency checks. They do not prove the geometric assertions or verify any comparison theorem.
