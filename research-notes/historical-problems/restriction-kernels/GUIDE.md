# Which genus-one curves acquire a point together?

Willy Nilsson · Guide to the restriction-kernel drafts · 2 January 2027 UTC

Some genus-one curves have points over every completion of a number field but no point over the field itself. Fix their Jacobian $E$. The locally soluble classes form its Tate–Shafarevich group. An extension can give some of those curves points. Can we specify exactly which ones?

**Read [the fixed-field paper](fixedtop.pdf) first.** Theorems 1 and 2 give the proposed classification when the final Galois group can vary. The question changes if one also specifies all the intermediate fields. For a shorter entry point, [the quadratic paper](quadratics.pdf) proves its first theorem independently.

These are proposed written proofs developed with substantial AI assistance. The finite programs check particular parts of the arguments. There is no claim of formal verification, independent expert review or priority.

## Three different choices of field

Let $S(F)$ denote the Tate–Shafarevich group and $K(B/F)$ the kernel of restriction from $S(F)$ to $S(B)$. A two-extension below is Galois of degree a power of two.

| Data fixed in advance | What the construction chooses | Result and boundary |
| --- | --- | --- |
| The original field $k$ and the curve $E/k$ | A two-extension $B/k$ | [Fixed field, Theorem 1](fixedtop.pdf). The possible whole kernels are precisely the finite two-primary subgroups stable under the endomorphisms defined over $k$. Stability is automatic over the rationals. |
| A two-extension $W/k$ and a chain of subgroups in $S(W)$ | Nested two-extensions of $k$ above $W$ | [Fixed field, Theorem 2](fixedtop.pdf). Add stability under $\mathrm{Gal}(W/k)$ and use endomorphisms over $W$. Theorem 6 gives the least losses from several old fields to one common top. |
| The original field and a specified group, with kernels demanded at all its subfields | An extension of that group directly over the original field | The usual index and symmetry rules can fail to suffice. See [the obstruction](obstruction.pdf) and [the exact example](biquadratic.pdf) below. A general classification here remains open. |
| A finite group $G$ and a diagram of losses **from the one original group** $S(k)$ | A bottom $D/k$ preserving the old group, then an everywhere unramified $G$-extension $T/D$ | [Arbitrary groups, Theorem 1](regular.pdf). The elementary rules below suffice without hypotheses on the torsion action. For two-groups one may also keep $T/k$ a two-extension, by [Sections, Theorem 6](sections.pdf). |
| A given Galois extension $W/k$, with different classes starting over each old intermediate field | A disjoint base change $D/k$, mapping each old field $R$ to $RD$ | [All fields, Theorem 1](allfields.pdf) treats arbitrary finite groups without requiring $WD/k$ to be a two-extension. [Sections](sections.pdf) and [Multiquadratic fields](inflation.pdf) address the stronger normality requirement below. |

The first result allows every elliptic curve, with no restriction on its rank or the action on its torsion points. It does not assume finiteness of the Tate–Shafarevich group. The constructions also control restriction on quotients by the maximal divisible subgroups. In general an assertion about actual kernels alone does not establish one about those quotients. Where an intermediate field is imposed, Theorem 6 takes inverse images **after** projection for the reduced minimum.

## A concrete distinction over the rationals

On the curve with Cremona label 571a1 the two-primary group is a plane over the field of two elements. It has three lines. Suppose the three quadratic subfields of a biquadratic extension are asked to kill three different lines, and the top to kill the plane. The group-theoretic rules permit this. Over the rationals it is impossible, even allowing ramification.

[Theorem 1 of the example](biquadratic.pdf) says exactly when a marked diagram occurs. The top must contain the sum of the three quadratic kernels. In addition at least one of those kernels must be zero, or two must be the same line. Of 150 diagrams passing the first test, 116 occur and 34 fail. The number 150 counts the choices at the top as well as the ordered triples. The calculation uses [the point and label checks](plane-check.gp) with [recorded output](plane-check.txt). If we allow a new bottom that preserves the original classes, all 150 diagrams occur.

## Reading the positive results

For a single original group and a variable bottom, write $B_H$ for the classes lost over $T^H$. The tests in [the arbitrary-group paper](regular.pdf) are

* $B_G=0$, and conjugate subgroups have the same entry.
* Every entry is stable under the actual endomorphisms defined over $k$.
* For $J\le H$, one has $[H:J]B_J\subseteq B_H\subseteq B_J$.

The bottom can even be chosen before the diagram. This statement concerns classes over $k$. New classes over $D$ are outside it.

For the last row of the table, put $R_H=W^H$. The entries now live in different groups $S(R_H)$. They must be preserved under restriction, corestriction, conjugation and the endomorphisms defined at the respective fields. Require $W/k$ and $WD/k$ both to be two-extensions and the entries finite and two-primary.

* [Sections, Theorem 1](sections.pdf) gives sufficiency if the curve has no rational point of order two over $k$.
* [Multiquadratic fields, Theorem 1](inflation.pdf) gives sufficiency for **every** curve if $\mathrm{Gal}(W/k)$ is elementary abelian. It includes a simultaneous result for lists of curves each having a rational point of order two, with compatibility under morphisms between curves.
* In the remaining case [Theorem 2 of that draft](inflation.pdf) bounds any excess by a specified group killed by two. The top entry is exact. The bound vanishes under additional tests in Section 8. A nonzero bound alone proves no impossibility.

In these two-extension constructions $WD/D$ can be everywhere unramified, even if the given $W/k$ is ramified. The field $D$ itself need not be Galois over $k$.

## How to check the main proof

1. Read [the fixed-field paper](fixedtop.pdf), Section 1. Its binary step makes the selected orbit disappear and excludes all other losses. The deduction of a chain uses inverse images and avoids enlarging the endomorphism ring.
2. When there is rational two-torsion, compare Sections 2–4 with [the simultaneous quadratic construction](ramified.pdf), especially the ramification sieve in Sections 9–11. The extension to an old field meeting the division fields requires the stabilizer and coefficient calculations.
3. For full symmetric action on the three nonzero two-torsion points, read [the dihedral step](dihedral.pdf). For cyclic cubic action read [the higher division argument](cubic.pdf). In the latter case an endomorphism of the binary representation can fail to arise from an endomorphism of the curve. Both arguments require [the prime and character estimates](incidence.pdf). This is a substantial analytic input.
4. For the improved degree bound in Theorem 5, the only additional input is Theorem 1 of [the quadratic paper](quadratics.pdf). Its proof uses the pencil and independent local tests. The later application there to higher powers is a consequence. [The rank inequality](orbit_rank.pdf) and [the lifting construction](lift.pdf) are used for further consequences.
5. The other papers have separate scopes. In particular [arbitrary, possibly nonnormal extensions](leaves.pdf) allow general finite endomorphism-stable kernels. This does not imply the prescribed Galois-group result.

## Reading against prior work

[Bruin, Theorem 1.2 and proof of Corollary 1.3](https://arxiv.org/pdf/math/0209162#page=2) already splits a given class through quadratic steps. Normal closures and composita then split any finite list of two-primary classes in a Galois two-extension. The part requiring proof here is **exclusion of every unintended loss**. For the related problem of visibility compare [Fisher, Theorem 1.2](https://arxiv.org/pdf/2605.31488#page=2) and [Banwait, Caro and Chidambaram, Theorem 1.6](https://arxiv.org/pdf/2601.21519#page=4). See [the literature file](LITERATURE.md) for individual comparisons and [the reproduction section](README.md#reproduction) for the programs.
