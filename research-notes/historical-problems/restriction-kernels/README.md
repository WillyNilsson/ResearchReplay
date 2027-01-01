# Direct summands and restriction kernels of Tate–Shafarevich groups

Willy Nilsson · Research drafts with substantial AI assistance · 1 January 2027 UTC

A genus-one curve may have a point over every completion of a number field and still have no point over the field itself. These drafts ask which such failures can be removed together by extending the field, and when all the other failures can be preserved.

## Cyclic growth

**[Direct summands of Tate–Shafarevich groups in cyclic extensions](growth.pdf)** · [TeX](growth.tex) · [finite checks](check_growth.py). Theorem 8 proposes that for any fixed positive-dimensional abelian variety over any number field, every nonzero finite abelian group of exponent n occurs as a direct summand after a cyclic extension of degree n. This includes mixed orders. It makes no claim that n is minimal without the specified construction. A triangular part of the Cassels–Tate pairing then gives direct factors of prescribed order. The proof follows the classes through every layer, even in a compositum with a fixed Galois extension. For elliptic curves with trivial initial p-Selmer group and the specified residual condition, Theorems 2 and 9 give exact formulas for the whole p-primary part, including a family of actions with mixed exponents. Theorem 10 rules out new rational points and attains a sharp ramification count in the single-order case with at least two ramified primes. A version works in all dimensions once there are sufficiently many primes. The field varies, the abelian variety stays fixed. The proposed advance is the splitting and simultaneous control. Growth in cyclic extensions was already known.

## Restriction kernels

1. **[Prescribing restriction kernels over a fixed number field](fixed.pdf)** · [TeX](fixed.tex). For a prime p and an elliptic curve with the specified residual image, prescribe which original classes disappear over fields and their composita. With independent Selmer lifts the formula covers every intermediate field of a product of symmetric extensions. A variant concentrates a prescribed elementary subgroup in one unramified prime-degree step over a varying field. A separate theorem gives a sharp dimension bound for realizing all increasing solubility rules on one collection of fields.
2. **[Four quadratic twists and one unramified step](example.pdf)** · [TeX](example.tex) · [PARI/GP](example.gp). A concrete real biquadratic example with radicands 21 and 53. The diagonal quadratic subfield preserves both original directions and has two cyclic factors of order four. A final unramified quadratic step kills their doubles. This computation uses exact rational descents.
3. **[Prescribing restriction kernels throughout a two-group extension](towers.pdf)** · [TeX](towers.tex). In a fixed two-group tower, impose compatible subgroups defined separately over every intermediate field after disjoint base change. The second theorem starts with a single original group and allows an everywhere unramified extension with a varying bottom field. The geometric argument in Section 7 merits particular scrutiny.
4. **[Exact restriction kernels for finite groups](finite-groups/)** · [given Galois diagram](finite-groups/exact.pdf) · [unramified realization](finite-groups/unramified.pdf). The first draft treats all intermediate fields of a finite Galois extension, with simultaneous degree valuations and control of the full old groups. The second gives a varying-base theorem for p-solvable groups and a reduced version for arbitrary finite groups. Both state the required residual hypotheses.

Read the [literature and scope note](LITERATURE.md) before citing these drafts. No general finiteness conjecture on Tate–Shafarevich groups is assumed. The proofs are written arguments under review. These are not peer-reviewed papers, priority determinations or complete formal proofs.

## Reproduction

From this directory, with Python 3.10 or later, PARI/GP 2.19.1, and Tectonic with the necessary fonts and packages available, run

```sh
python3 -I check_growth.py > actual_growth.txt && diff -u checks_growth.txt actual_growth.txt
python3 -I check.py > actual.txt && diff -u checks.txt actual.txt
python3 -I check_c8.py > actual_c8.txt && diff -u checks_c8.txt actual_c8.txt
gp -q -f example.gp > actual_gp.txt 2>&1 && diff -u example.txt actual_gp.txt
tectonic growth.tex
tectonic fixed.tex
tectonic example.tex
tectonic towers.tex
```

The growth checks test the triangular minor, local alternating blocks, mixed fields in four direct products, cyclic orbit matrices and layer multiplicities. They include a negative test for the order of multiplication in a coset sum. The other Python checks enumerate small subgroup configurations and increasing functions. The GP calculation supplies the numerical inputs to the example, including the two-descent and pairing ranks. Compare its entire transcript and reject any error. The mathematical deductions are in the papers. Finite tests cannot establish the existence theorems. A different GP version may return equivalent quartics with other equations.
