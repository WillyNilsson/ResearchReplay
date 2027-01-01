# Prescribing restriction kernels of Tate–Shafarevich groups

Willy Nilsson · Research drafts with substantial AI assistance · 1 January 2027 UTC

A genus-one curve may have a point over every completion of a number field and still have no point over the field itself. These drafts ask which such failures can be removed together by extending the field, and when all the other failures can be preserved.

## Papers

1. **[Prescribing restriction kernels over a fixed number field](fixed.pdf)** · [TeX](fixed.tex). For a prime p and an elliptic curve with the specified residual image, prescribe which original classes disappear over fields and their composita. With independent Selmer lifts the formula covers every intermediate field of a product of symmetric extensions. A variant concentrates a prescribed elementary subgroup in one unramified prime-degree step over a varying field. A separate theorem gives a sharp dimension bound for realizing all increasing solubility rules on one collection of fields.
2. **[Four quadratic twists and one unramified step](example.pdf)** · [TeX](example.tex) · [PARI/GP](example.gp). A concrete real biquadratic example with radicands 21 and 53. The diagonal quadratic subfield preserves both original directions and has two cyclic factors of order four. A final unramified quadratic step kills their doubles. This computation uses exact rational descents.
3. **[Prescribing restriction kernels throughout a two-group extension](towers.pdf)** · [TeX](towers.tex). In a fixed two-group tower, impose compatible subgroups defined separately over every intermediate field after disjoint base change. The second theorem starts with a single original group and allows an everywhere unramified extension with a varying bottom field. The geometric argument in Section 7 merits particular scrutiny.

Read the [literature and scope note](LITERATURE.md) before citing these drafts. No general finiteness conjecture on Tate–Shafarevich groups is assumed. The proofs are written arguments under review. These are not peer-reviewed papers, priority determinations or complete formal proofs.

## Reproduction

From this directory, with Python 3.10 or later, PARI/GP 2.19.1, and Tectonic with the necessary fonts and packages available, run

```sh
python3 -I check.py > actual.txt && diff -u checks.txt actual.txt
python3 -I check_c8.py > actual_c8.txt && diff -u checks_c8.txt actual_c8.txt
gp -q -f example.gp > actual_gp.txt 2>&1 && diff -u example.txt actual_gp.txt
tectonic fixed.tex
tectonic example.tex
tectonic towers.tex
```

The Python checks enumerate small subgroup configurations and increasing functions. The GP calculation supplies the numerical inputs to the example, including the two-descent and pairing ranks. Compare its entire transcript and reject any error. The mathematical deductions are in the papers. Finite tests cannot establish the existence theorems. A different GP version may return equivalent quartics with other equations.
