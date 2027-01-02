# Direct summands and restriction kernels of Tate–Shafarevich groups

Willy Nilsson · Research drafts with substantial AI assistance · 2 January 2027 UTC

A genus-one curve may have a point over every completion of a number field and still have no point over the field itself. These drafts ask which such failures can be removed together by extending the field, and when all the other failures can be preserved.

**Start with [the fixed-field paper](fixedtop.pdf) or [the guide to the main theorems](GUIDE.md).** The guide separates the case of a specified Galois group from the case of a specified bottom field. It includes the counterexample over the rationals, a map of proof dependencies and [the comparison with earlier work](LITERATURE.md).

## A quartic obstruction to divisibility of the ground kernel

[Manuscript](cross.pdf) · [TeX](cross.tex) · [Finite checks](check_cross.py) · [Expected output](checks_cross.txt)

For a prescribed multiquadratic field extension and rational two-torsion, Theorem 1 computes the sum of two mixed Cassels–Tate entries on labelled classes. Over the rationals it is independent of the curve and computed by quartic residue symbols. Over a general number field independent dyadic classes can change it even when the local first Kummer images on all twists agree.

Theorem 2 gives the additional condition for prescribing the **injection** of the whole ground kernel into the two-torsion of any given paired ground group while retaining a feasible system of labelled kernels and prescribing arbitrary paired groups on all other ground twists. In particular, for a free choice of injection the dimension must fit and the number of elementary pairs must be at least the ceiling of one quarter of the minimum cross rank. For $\mathbb Q(\sqrt{17},\sqrt{89})$ the maximal kernel cannot consist entirely of doubles. Replacing $89$ by $353$ permits simultaneous divisibility by any fixed power of two as the group varies.

Theorem 8 describes the exact joint changes of the first forms on all twists when the old local models are held and all other nonsplit places have good reduction. Theorem 11 gives simultaneous orders for sufficiently large counts, including the zero-increment result with a prepared starting curve. The realization statements use earlier working drafts here, particularly [the witnessed prime theorem](ray.pdf) and [the higher path construction](uniform.pdf). The symbol calculation is independent of those realization results. No formal certification or independent human review is claimed.

## A local norm criterion at primes above two

[Manuscript](dyadic.pdf) · [TeX](dyadic.tex) · [Finite checks](check_dyadic.py) · [Expected output](checks_dyadic.txt)

For a fixed quadratic extension $L=K(\sqrt w)$ of a dyadic local field, minimize the binary dimension of $E(K)/N E(L)$ over elliptic curves with all two-torsion rational. Theorem 1 gives a closed test for zero. Otherwise the minimum is one. This computes the remaining contributions to $R$ in [the paired diagram criterion](labelled.pdf) without a search over curves.

Write $e=v_K(2)$ and $f$ for the residue degree. Zero occurs for unramified extensions and for ramified unit classes of maximal depth $r>e$. For $r=e$ it occurs precisely when $f=2$, $w$ agrees with $-1$ modulo squares and units of depth $e+1$, and either $e=1,5$ or $e=3$ with residue $2/\pi^3=1$. No other cases occur. The simultaneous-full condition on both labels is stronger than rationality of the two-torsion. Sections 7–9 give more detailed distance and pairing results under this condition, including the complete joint list at $r=e=3$. The cross pairing test in Section 1 works with arbitrary two-torsion.

The proof is written. The finite checks include singular fibers of 768 constructed models in three fields modulo $\pi^7$. No formal verification or independent human review is claimed.

## Full rational two-torsion over a prescribed quadratic extension

[Manuscript](labelled.pdf) · [TeX](labelled.tex) · [Finite checks](check_labelled.py) · [Expected output](checks_labelled.txt)

For a prescribed quadratic extension $W/k$, impose $E[2]$ rational over $k$, $E(W)=E[2]$ and finiteness of the two-primary Tate–Shafarevich group upstairs. Theorem 1 proposes the exact criterion for a finite symplectic two-group $X$ with involutive isometry $\sigma$ to occur with that action. Write $h=\dim X^\sigma/(1+\sigma)X$. Require the alternating condition $\langle x,\sigma x\rangle=0$ for every $x$ and $h\ge R-4$, where $R$ counts the places with unavoidable positive local Kummer distance. Over the rationals count distinct primes dividing the field discriminant and add one for an imaginary field. One family per extension suffices. For example, take twists of $y^2=x(x-1)(x-3)$ for $W=\mathbb Q(\sqrt{145})$.

Theorem 3 prescribes both labelled restriction kernels and every mixed relation, both ground groups, the pairing, both restrictions and transfers, and the action, with the exact order upstairs. When both kernels have every label there is one further first-pairing test. Theorem 4 treats an input twist family subject to the stated algebra hypothesis. Proposition 5 reconstructs and counts diagrams over a given upper group. Section 14 gives the possible values of $h$ in each family covered by the theorem. The estimates use a finite menu for the lower bound on twist counts. A single fixed auxiliary choice gives positive **upper** prime density per target.

This paper uses several earlier working drafts in this folder. The arithmetic proof is written, with finite computational checks and no end-to-end formal verification or claim of priority.

## Which paired groups with involution occur over a given quadratic extension?

[Manuscript](involutions.pdf) · [TeX](involutions.tex) · [Finite checks](check_involutions.py) · [Expected output](checks_involutions.txt)

Fix **any** quadratic extension $W/k$ of number fields. The proposed criterion for a finite symplectic abelian two-group $X$ with involutive isometry $\sigma$ to be the paired two-primary Tate–Shafarevich group over $W$ of a curve over $k$ is

$$
\langle x,\sigma x\rangle=0\qquad (x\in X).
$$

Theorem 1 proposes one quadratic twist family for all such actions over the specified extension. Theorem 2 prescribes both ground groups, the two injective restrictions, every relation between their images, the pairings, both corestrictions and the action, down to the sharp local distance. Theorem 3 gives an exact test within a prescribed family with full symmetric group on the three roots over $W$, for rank-zero twists over $W$. Corollary 15 works out the family $y^2+y=x^3-x^2$ over the rationals. For $W=\mathbb Q(\sqrt5)$ this family alone suffices for every admissible action. See the statement for the excluded discriminant field and the obstruction at other fields.

The test for the action itself imposes no torsion-image hypothesis. The construction uses irreducible two-torsion. The diagram theorem treats injective individual maps, which can still have large common images. Positive upper prime density is per assignment after preparation. These are written arguments with finite checks. The new proofs have not been formally certified or externally refereed.

## The three-prime input for moving the roots

[Three prime elements](ray.pdf) · [TeX](ray.tex) · [Checks](check_ray.py) · [Expected output](checks_ray.txt)

For a number field $k$ the equation $a+c=b$ can be solved with prescribed local conditions and one new prime in each variable in its own specified Frobenius conjugacy class, subject to abelian reciprocity. Theorem 1 retains elements in auxiliary fields witnessing the exact norm equations. This is the version for varying the three differences of the roots of an elliptic curve. The quantitative conclusion is a lower bound with all data fixed. The proof uses Kai's Theorem 13.1. The checks include all 27 triples of unoriented form classes of discriminant $-47$ in the rational example. They illustrate the prime conditions and the finite identities, leaving the asymptotic proof to the manuscript.

## A single preparation and arbitrary heights of the kernel

[One varying prime](uniform.pdf) · [TeX](uniform.tex) · [Checks](check_uniform.py) · [Expected output](checks_uniform.txt)

Fix $W/k$ multiquadratic, the number of pairs for each twist, and an exponent bound. One prepared curve and one varying prime now work for **all assignments** of the paired two-primary Tate–Shafarevich groups. For each assignment the prime count is bounded below by $cY/\log Y$ on a common unbounded sequence of intervals $[Y,2Y)$. This gives positive upper prime density. The argument does not give a lower density for the frozen curve.

For any specified quadratic extension $k(\sqrt d)/k$, require full rational two-torsion $M$ and $E(W)=M$. A subspace $C\le M$ can be the entire labelled kernel exactly when it fits into the ground two-torsion of the assigned group and, if $C=M$, $d$ is a sum of two squares. **Every injection** into that two-torsion is possible under a paired isomorphism. The opposite twist can have zero kernel. The last two sections give the rule for the factors upstairs and remove the extra trace-zero image hypothesis in the general path result. The ordinary algebra, parity and separation hypotheses still apply to that result for a prepared starting curve.

The proof builds on [higher.pdf](higher.pdf), [boundary.pdf](boundary.pdf) and [prescribed.pdf](prescribed.pdf). The checks cover finite cochain identities, the auxiliary arrays, mixed-exponent isometries and the quotient formula. The global arithmetic, prime choices and limiting argument are written proofs.

## Higher powers on all twists of a fixed multiquadratic field

[Higher pairings and prescribed groups](higher.pdf) · [TeX](higher.tex) · [Checks](check_higher.py) · [Expected output](checks_higher.txt)

Fix any multiquadratic extension $W/k$ of number fields, including the trivial one. Assign to **each** character any finite two-primary abelian group admitting a perfect alternating pairing. Theorem 1 constructs one elliptic curve over $k$ with those entire two-primary Tate–Shafarevich groups on the corresponding twists. It has only the four rational two-torsion points over $W$, all restriction maps in the tower are injective, and the theorem also determines every cyclic factor of order greater than the degree over every intermediate field. For a fixed starting curve Theorem 2 requires full rational two-torsion, the stated algebra condition on four-torsion and even Selmer parities. Theorem 9 gives a finite list of auxiliary twists and a set of primes working for all the allowed paths. For one assignment a single frozen list entry works on a set of positive upper prime density.

Theorem 3 gives a different prescription. For any fixed quadratic extension the whole kernel may be a line at **any height allowed by the ground group**. For example, the disappearing class can be four times a class of order eight, even if the group on the opposite twist vanishes. Proposition 11 computes the group of degree multiples with its normalized pairing. Theorem 12 controls simultaneous orders. The proof uses the first-descent construction in [the simultaneous paper](boundary.pdf) and the local preparation in [the fixed-field paper](prescribed.pdf). These are written research proofs. The tests cover the finite identities, including the filtered order and one-line formulas.

## A finite classification when both fields are fixed

[Prescribed multiquadratic fields](prescribed.pdf) · [TeX](prescribed.tex) · [Local checks](check_prescribed.py) · [Expected output](checks_prescribed.txt) · [Class group checks](prescribed.gp) · [Expected output](prescribed_gp.txt)

Fix both fields in a multiquadratic extension $W/k$ and vary the elliptic curve. Assume full rational two-torsion, rank zero over $W$, no point of order four over $W$, and finite two-primary Tate–Shafarevich group there. Theorem 1 gives a finite necessary and sufficient test for the **whole labelled restriction kernels** between every pair of intermediate fields. Realizing curves can have exactly four points upstairs. Over the rationals the subgroups of rank at most three determine all the others. The construction uses [the simultaneous twisting paper](boundary.pdf), Theorem 9.

For a prescribed quadratic field $k(\sqrt d)$ the entire two-dimensional kernel is possible precisely when $d$ is a sum of two squares in $k$. Either way a line is possible. Corollary 4 also prescribes the pairing and elementary sizes. Theorem 5 forces a graph Laplacian for composita of prime quadratic fields with full cyclic kernels. Corollary 6 identifies which narrow class group characters lift modulo four through the image of restriction. Theorem 7 gives the single-direction criterion over the rationals, using a finite dyadic table. The programs include the local table, a degree-eight obstruction and a four-rank comparison for 255 quadratic fields. These are research drafts. The global results depend on written proofs.

## Prescribed groups on every twist in a fixed multiquadratic field

[Simultaneous quadratic twists](boundary.pdf) · [TeX](boundary.tex) · [Finite checks](check_boundary.py) · [Expected output](checks_boundary.txt)

Fix any multiquadratic extension $W/k$ of number fields, including its bottom and top fields. Choose any nonnegative even dimension for each quadratic character, including the trivial character. Theorem 1 constructs a single elliptic curve such that on each twist the **entire** two-primary Tate–Shafarevich group over $k$ is elementary of the prescribed dimension. The only points over $W$ are the four rational two-torsion points. Every restriction between intermediate fields is injective, including after quotient by the maximal divisible subgroup. Theorem 2 gives the construction within a fixed twist family under a four-torsion hypothesis and the necessary parity conditions.

Over a field of degree $N$ inside $W$ the largest possible order of a cyclic factor is bounded by $2N$. Proposition 10 realizes the maximum multiplicity given by the sum of the corresponding ground dimensions. Theorem 12 determines all simultaneous orders in terms of prime counts and gives a converse when those counts are sufficiently large. It gives the full isomorphism type at quadratic level for these examples. Proposition 13 computes the minimum number of Galois module generators upstairs. The final formula reduces the remaining cyclic multiplicities in a quadratic step to filtered intersections and pairings downstairs. Theorem 4 on prescribing localization images and Theorem 9 on keeping systematic classes also apply to nonzero restriction kernels. The checks test finite equations, pairings, orthogonal spaces and the order parameters. The arithmetic results are proposed written proofs.

## The characters of a prescribed extension

[Quadratic characters](characters.pdf) · [TeX](characters.tex) · [Finite checks](check_characters.py) · [Expected output](checks_characters.txt)

Fix the entire Galois extension $W/k$ and vary the elliptic curve. For almost every positive integer in the Kramer–Rohrlich family over the rationals, every locally soluble quadratic character of every subgroup of the Galois group, multiplied by one marked point of order two, is detected modulo twice the Tate–Shafarevich group. A progression makes all the characters locally soluble. Restriction, transfer and conjugation agree on these marked classes with the usual maps on characters. This controls the marked part of the restriction kernel. Additional classes could disappear.

Theorems 2 and 7 give a rule for the possible simultaneous Cassels–Tate pairings in the broader family with a specified cyclic four-isogeny. With no finite ramification it uses just the involutions of the group and the ground diagonal. In general there is a finite test at each ramified finite place. For example, with group $C_4\times C_2$ and no finite ramification, full marking forces even the ground form to vanish. Marking only the restrictions of ground characters allows every alternating ground form. The tests cover the orbit rule on eight groups, local identities and the family equations. These are written proofs.

## A single field for all torsion maps

[Fields of definition](descent.pdf) · [TeX](descent.tex) · [Finite checks](check_descent.py) · [Expected output](checks_descent.txt)

A technical question in the proof for several curves leads to an independent result. Fix two elliptic curves with no rational two-torsion over a number field, at least one without complex multiplication. Across **all** towers of quadratic extensions and **all** powers of two, every equivariant map on the torsion is defined over a single finite extension depending on the pair. Over the rationals its degree is at most 64. One isomorphism at a prescribed level, if available anywhere in the tower, needs degree at most 32. The precise general bounds and every permitted subgroup over the sign field occur with the same two curves over varying ground fields. The rational bounds are upper bounds.

Theorem 11 computes the gain in congruence depth over ground-field quadratic twists. Theorem 12 treats extension and Brauer groups. Theorem 2 gives the exceptions to uniform lifting to actual morphisms. In one exception, the pair with equations $y^2=x^3+2$ and $y^2=x^3+4$, the least Galois degree in the tower for an isomorphism on $2^n$-torsion is exactly $2^{n-1}$ for $n\ge4$. This concerns the uniformity of a proof step. It leaves intact the construction for each fixed number field in [the joint paper](joint.pdf).

## Several elliptic curves and their quadratic twists

[Joint kernels](joint.pdf) · [TeX](joint.tex) · [Finite checks](check_joint.py) · [Expected output](checks_joint.txt)

For a finite family of quadratic twists of a single curve, one Galois two-extension can prescribe the whole kernel on every old Tate–Shafarevich group. Use finite two-primary subgroups compatible with all morphisms over the ground field. For distinct quadratic characters and a non-CM curve the choices are independent, even when the binary planes are identical. The fields can also be chosen for a chain of systems. The same statements hold with a prescribed normal two-extension as starting field and the additional Galois stability there.

The more general list theorem assumes that all members have a rational point of order two or that one Galois element acts as a three-cycle on every binary plane. The second alternative includes any three curves without rational two-torsion. Theorem 3 covers all intermediate fields of a prescribed two-extension in the second case, and of a prescribed multiquadratic extension in the first. Theorem 4 treats prescribed two-group profiles from the one ground field after a change of bottom in either case. For non-CM twists over the rationals with no rational two-torsion the torsion-map criterion works at level 64 over the entire old tower, and level 32 does not always suffice (Corollary 11). The finite computations test the use of distinct planes, prime markings and higher torsion. These are proposed written proofs using the earlier drafts.

## Every old field of a given multiquadratic extension

[Prescribed Tate–Shafarevich kernels over multiquadratic fields](inflation.pdf) · [TeX](inflation.tex) · [checks](check_inflation.py)

Fix a multiquadratic extension \(W/k\) in advance and any elliptic curve. Every closed system of finite two-primary losses on **all** its intermediate fields occurs after a common change \(D/k\), disjoint from \(W\). The compositum \(WD/k\) is Galois of two-power degree and \(WD/D\) can be everywhere unramified. The result also controls the quotients by divisible classes. Theorem 1 combines [the case without rational two-torsion](sections.pdf) with the case proved here, which also handles finite lists of curves each having rational two-torsion.

For more general two-groups Theorem 2 confines any excess to a specified subgroup of the old binary classes. It gives exact results under a good-prime inertia test and for additional groups with compatible complex multiplication, including a dihedral group of order eight. A single Weil restriction realizes the exact visible subgroups over the old fields. This is a result after changing the bottom field. The [fixed-bottom obstruction](biquadratic.pdf) still applies.

## Exact kernels at degree two and independent fields

[Many quadratic fields with a prescribed Tate–Shafarevich restriction kernel](quadratics.pdf) · [TeX](quadratics.tex) · [checks](check_quadratics.py)

For full symmetric action on the two-torsion, Theorem 1 isolates a chosen order-two class in the smallest possible degree. For each fixed relative window \( (1-\eta)X < N\mathfrak d\le X\) the proof gives \(\gg\sqrt X\log\log X\) jointly independent quadratic fields with that exact kernel, and the projected kernel modulo divisible classes. The same holds for the endomorphism span with cyclic cubic action when all residual endomorphisms are geometric. The proof permits finite splitting conditions, avoidance and simultaneous tests over finitely many old fields.

The counting argument gives sharp orders by parameter height for double covers with four branch points. A separate construction controls kernels, global norms and local norms throughout a multiquadratic field. The higher-order corollary improves the normal degree bound in [the fixed-field paper](fixedtop.pdf) in these two cases. Only that corollary requires the longer construction. For arbitrary curves the quadratic statement gives explicit upper and lower bounds on the kernel. The unrestricted exact classification in varying Galois two-extensions remains a separate theorem. The computations are finite diagnostics.

## Prescribed old extensions and many diagrams at once

[Prescribing Tate–Shafarevich kernels in a given two-extension](sections.pdf) · [TeX](sections.tex) · [checks](check_sections.py)

Theorem 1 starts with a given Galois two-extension. For an elliptic curve with **no rational point of order two**, the proposed theorem specifies exactly which classes over each old intermediate field disappear after one disjoint change of base. The compositum is Galois of two-power degree over the original field. The marked extension becomes unramified. The proof uses the [dihedral](dihedral.pdf), [cyclic cubic](cubic.pdf) and [lifting](lift.pdf) arguments.

With the initial extension free to be chosen, Theorems 6 and 8 work for **every** elliptic curve. They realize any compatible prescription on the original group inside a Galois two-extension, and all diagrams with a common top kernel in one unramified extension. Proposition 7 tests partial data by an explicit least family. Corollary 9 instead fixes a common enlarged bottom and allows the tops to differ. For a fixed original bottom and freely chosen Galois group, see [the classification](fixedtop.pdf). For the obstruction when both are fixed, see [the biquadratic example](biquadratic.pdf).

## A classification with the ground field fixed

[Which locally soluble genus-one curves split in a Galois two-extension?](fixedtop.pdf) · [TeX](fixedtop.tex) · [checks](check_fixedtop.py)

**Start here for the fixed-field result.** For every elliptic curve over a number field, the proposed classification in Theorem 1 says that precisely the finite two-primary subgroups stable under ground-field endomorphisms occur as the full restriction kernel in a Galois two-extension. Over the rationals the endomorphism condition is automatic. No assumption on rank, torsion image or finiteness of the Tate–Shafarevich group is used. The upper Galois group may vary. [Fixing that group as well](biquadratic.pdf) can obstruct a prescribed diagram.

Theorem 2 allows a given initial Galois two-extension and a whole chain of kernels upstairs. The updated Theorem 5 improves the upper bound for a single generator of order four from 32,768 to 128 in the full symmetric and geometric cyclic cubic cases over the initial field, using [the independent quadratic step](quadratics.pdf). Theorem 6 tests simultaneous prescriptions over several old fields by taking one stable span and pulling it back. Theorem 9 gives infinite towers with finite local degrees and the Northcott property. Old classes outside the chosen subgroup survive, even though the entire two-primary group in the limit is divisible. The last statement distinguishes two ways of taking quotients by divisible elements.

This is a research draft, with proof dependencies. For the quadratic detection and its extension see [ramified](ramified.pdf) and Sections 2–4 of the present draft. The other cases use [dihedral](dihedral.pdf), [cyclic cubic](cubic.pdf) and the [quartic incidence estimates](incidence.pdf). The infinite construction additionally uses [the lifting draft](lift.pdf). The accompanying program checks stabilizer conditions, simultaneous prescriptions and degree recurrences. The proofs have not been independently refereed or formally verified.

## Cyclic cubic action on two-torsion

[Tate–Shafarevich restriction kernels with cyclic cubic action on two-torsion](cubic.pdf) · [TeX](cubic.tex) · [checks](check_cubic.py)

Over a given Galois two-extension where the two-torsion field has relative degree three, one can prescribe any finite chain of two-primary kernels stable under the field symmetries and the endomorphisms there. Each new top is Galois over the original ground field. This includes the case where the original action is symmetric and becomes cyclic over the given field. The conclusions apply both to actual classes and to their images modulo divisible elements.

In general some symmetries of the two-torsion do not come from endomorphisms of the curve. The draft uses higher divisions of point labels to eliminate these extra symmetries. When all the residual maps do come from endomorphisms, Section 10 gives a shorter construction. For one order-two generator over the ground field in that case, degree eight suffices for its endomorphism span. The finite checks include examples with relations over the field of four elements that are invisible over the binary field.

## Full symmetric action on two-torsion

[Dihedral splitting fields for Tate–Shafarevich classes with full residual image](dihedral.pdf) · [TeX](dihedral.tex) · [checks](check_dihedral.py)

For full S₃ action on the points killed by two, every finite two-primary subgroup can be the exact loss in a Galois two-extension of the original field. There are relative and chain versions and simultaneous results on the quotient by divisible elements. Theorem 2 gives one top field for all compatible subgroup diagrams of a fixed two-group with the same final kernel. The unramified marked extensions in that theorem may have different bottom fields.

The proof uses the [two-prime incidence estimate](incidence.pdf). It handles relations among the conjugate classes. For intermediate-field transfers it uses a second pair of fibres, with local readings separating the labels. The finite checks exercise the signed groups, cochain cancellation and small profiles.

## Two prescribed prime factors and simultaneous character tests

[Two prime factors of a quartic norm and simultaneous quadratic character tests](incidence.pdf) · [TeX](incidence.tex) · [checks](check_incidence.py)

The arithmetic input for constructing splitting fields with irreducible two-torsion is a statement about quartic fields with normal closure of group S₄ or A₄. We can arrange two new prime factors of three-cycle Frobenius in a norm of a quadratic polynomial evaluated at a quartic generator. At the same time every eligible nonempty selection from the new prime support of its discriminant passes simultaneous residue tests, including tests at different conjugate fields in a fixed normal two-extension. Section 1 specifies the local assumptions and the permitted tests. The estimates use an unbounded sequence of scales.

This is a research proof. The program checks finite ingredients such as the branch masks and conditional signs. It does not verify the prime distribution or the second moment estimates.

## Every subfield of a Galois two-extension

[Tate–Shafarevich kernels at every subfield of a Galois two-extension](trees.pdf) · [TeX](trees.tex) · [checks](check_trees.py)

For an elliptic curve over a number field with a rational point of order two, Theorem 1 constructs a Galois tower in which every intermediate field loses exactly the old classes forced by the marked splitting fields, transfer and ground endomorphisms. No normality of that intermediate field is needed. The weight of a mark is the **smallest orbit size** on its embeddings. Section 5 explains with a class of order four why merely checking which marks are contained would fail. The theorem also gives the entire relative kernel between the intersections of any one subfield with two stages of the tower. It works simultaneously modulo the divisible subgroup.

Theorem 5 fixes a finite two-group and a top kernel. A single ambient Galois two-extension of the original field realizes every compatible diagram with this top via different everywhere unramified subextensions. Corollary 6 instead uses one enlarged bottom for all diagrams, allowing different tops. For elementary groups and binary classes that bottom can be Galois. These diagrams concern classes from the original field. Arbitrary prescriptions for a prescribed group directly over the original field can fail.

The central arithmetic input is [simultaneous detection](ramified.pdf), Proposition 6 and Corollary 7. The unramified application also uses [the lifting theorem](lift.pdf). The computations check finite actions and transfers, including the counterexample. They do not prove the number-field arguments.

## Which classes split and which points are norms?

[Splitting fields and point norms for elliptic curves in multiquadratic extensions](wide.pdf) · [TeX](wide.tex) · [checks](check_wide.py)

For every elliptic curve over the rationals, a nonzero locally trivial class killed by two can first disappear at the top of a multiquadratic extension of **any prescribed rank at least two**. This minimum is internal to the extension. There are simultaneous versions for lists, with exact kernels at every subfield. Theorem 4 also specifies the entire point norm group and the labels represented by points of norm zero, including the torsion term.

Theorems 2 and 5 give a different conclusion. Two disjoint multiquadratic fields can each preserve the entire old group on their own. Together they realize any decreasing prescription of binary kernels with zero at the bottom, in an everywhere unramified extension of one of those fields. Independently one can prescribe the old free point directions which are norms at half the relative degree. One enlarged bottom can serve all such prescriptions of a given rank. It cannot generally be replaced by the rationals themselves.

The binary restriction matters. This does not classify higher-order losses for a specified elementary group. The arbitrary-rank route through [the eight-torsion criterion](eight.pdf) uses widths at least three. In particular the unramified and point-norm results over the rationals do not need the prime-values preprint used for certain lists of smaller widths. The scripts check finite models only.

## An eight-torsion test for multiquadratic splitting

[An eight-torsion criterion for prescribing Tate–Shafarevich kernels in elementary abelian two-extensions](eight.pdf) · [TeX](eight.tex) · [checks](check_eight.py)

Suppose every endomorphism of the eight-torsion commuting with Galois acts on two-torsion as a ground-field endomorphism of the curve. For a list of r locally trivial classes killed by two, a multiquadratic extension of degree 2·4^r realizes the prescribed spans at all marked sublists, both on the entire original group and modulo its divisible subgroup. The sublist formula concerns the specified intermediate fields. Theorem 2 gives a relative version, and Corollary 11 permits arbitrary local open conditions in the moving point construction.

The proof tests a possible lift to the four-Selmer group by reciprocity and an estimate for values of a binary cubic. It covers some cyclic cubic torsion actions where the earlier four-torsion test was inconclusive. The finite computations do not prove the sieve or the arithmetic conclusion.

## Galois towers with the original field fixed

[Tate–Shafarevich restriction kernels in Galois two-extensions over a fixed field](ramified.pdf) · [TeX](ramified.tex) · [checks](check_ramified.py)

For an elliptic curve over any number field with a rational point of order two, the possible kernels over Galois two-extensions are exactly the finite two-primary subgroups stable under the endomorphisms defined over that field. The same extension has precisely the projected kernel after passage modulo divisible elements. No higher torsion, rank or finiteness hypothesis is made. The extensions can be chosen disjoint from a given finite field extension and completely split at any prescribed finite list of places.

Theorem 2 refines any increasing prescription into single-generator steps. At **every intermediate field Galois over the ground field**, the kernel is exactly the one at the last marked field contained in it. Section 6 also proves this for old classes from each earlier mark. The construction chooses the group and uses ramification. It does not prescribe arbitrary diagrams for a given group, and a smaller nonnormal field can split the class. The proof uses a simultaneous descent and a sieve for quartic values over number fields. The finite checks test only selected ingredients.

## Which quadratic fields can be combined?

[Odd products of quadratic splitting fields and a Cassels–Tate obstruction](fibres.pdf) · [TeX](fibres.tex) · [checks](check_fibres.py)

Fix a two-Selmer label. Among locally admissible quadratic twists with given exceptional local data, the odd products of twists realizing that label by points are exactly an affine subspace. Its codimension is the dimension of the inflated Selmer space modulo the label, at most three. All three conditions can occur even without local restrictions. For full symmetric action on two-torsion there is no obstruction and each factor can have the exact prescribed old kernel. A curve over the Eisenstein field gives a genuine obstruction even when one may vary the label and the local pattern.

Each factor may give a point of infinite order. In particular every square class is an odd product of positive-rank twists whose individual fields preserve every old class. A compositum can lose more. Theorem 8 refines the [period-four argument](squareclasses.pdf) by controlling a generating list. The positive assertions use the companion quartic linear generation theorem.

## Actual multiquadratic splitting for period four

[Multiquadratic points on locally soluble genus-one curves of period four](squareclasses.pdf) · [TeX](squareclasses.tex) · [checks](check_squareclasses.py)

Every locally soluble genus-one curve of period dividing four over any number field acquires a point in a multiquadratic extension. There are no assumptions on ranks or torsion images. A single such field works for any finite list, with local splitting and disjointness. Iterating gives at most $\lceil e/2\rceil$ elementary abelian layers for period $2^e$, with every layer field Galois over the original field. This proves actual splitting. The field may also split other classes. The rank of the elementary abelian group is unbounded by this argument.

The local-to-global lemma on linear factors in a quartic algebra requires a common length parity when open sets are prescribed. The paper includes a counterexample without it. Both applications have the required parity.

## Combining independent splitting fields over the original ground field

[Independent splitting fields and the kernels at every subfield of their compositum](products.pdf) · [TeX](products.tex) · [checks](check_products.py)

For arbitrary elliptic curves, build one tower per prescribed primary class. The normal closures are independent. Inside the compositum of the chosen towers, the kernel at any field is already explained by its intersections with the individual towers. This works for repeated classes, for sums of images on other curves, and after quotienting by divisible classes. The shorter binary towers include a Galois result for independent classes of order two and curves with full residual image. Independent towers of greater height are generally nonnormal. There is no assertion here about additional subfields of their normal closures.

## Several elliptic curves and a finite splitting test

[Finite splitting fields of genus-one curves and simultaneous Tate–Shafarevich kernels](families.pdf) · [TeX](families.tex) · [checks](check_families.py)

Fix any number field. On a finite list of elliptic curves, a tuple of finite subgroups occurs as the simultaneous restriction kernels precisely when all homomorphisms over the ground field carry each subgroup into the corresponding one. One field works across the list. The projected statement holds as well.

Suppose the source curves have genus one and points everywhere locally. Every finite extension giving points to all of them gives a point to another genus-one curve exactly when there is a morphism to it from their product. Testing one specified degree suffices. The last theorem gives closed points with prescribed local approximation, control of the kernels and connected fibres on any finite list of finite étale covers of a dense open. The field need not be Galois.

## What individual twist ranks decide

[Maximal restriction kernels and the integral lattice of the compact Selmer group](lattices.pdf) · [TeX](lattices.tex) · [checks](check_lattices.py)

For the multiquadratic construction using one-dimensional two-Selmer groups, this gives the full integral compact Selmer lattice with its marked classes. It computes the actual kernel and point norms in every subfield from the ranks of the individual quadratic twists. The formulas allow relations between the classes and loss of order upon projection to the reduced group. No assumption of finiteness of the Tate–Shafarevich group is used. The required twist ranks themselves are inputs, and the construction assumes full two-torsion image and odd two-Selmer dimension. The initial result on a saturated lattice under maximal-order loss applies much more widely.

## A fixed ground field with arbitrary torsion image

[Prescribing Tate–Shafarevich restriction kernels over a fixed number field](leaves.pdf) · [TeX](leaves.tex) · [checks](check_leaves.py)

Keep **any** number field $k$ and **any** elliptic curve over it. A subgroup occurs as the exact kernel over some finite extension if and only if it is finite and stable under endomorphisms defined over $k$. Over a field with a real place, finiteness alone suffices. The construction also gives exactly the projected kernel modulo divisible classes. A prescribed increasing chain can be marked in a tower of prime-degree steps accounting for every intermediate field. One can impose finite local splitting and disjointness. Under absolute irreducibility at the relevant primes the total degree can be the order of the subgroup. There are explicit bounds over the rationals without any such hypothesis.

The top field here need **not** be Galois. For a two-primary subgroup its normal closure is a two-extension, and its group is determined, but the normal closure may split additional classes. For an arbitrary preassigned group over the original field there are obstructions even at order four. See the separate Galois and biquadratic results below.

## A sharp rank constraint over the original field

[Lattice points and the rank required by a restriction kernel](orbit_rank.pdf) · [TeX](orbit_rank.tex) · [checks](check_orbit_rank.py)

For a finite group and a lattice, independent first cohomology classes of orders $n_i$ that are powers of the same prime require at least $\sum_i(n_i-1)$ moving dimensions. For a solvable group acting on an integral lattice the costs add across primes as well. A lattice-point proof gives the bound, the Sylow module at equality, a sharp convolution-rank inequality and applications to the toric parts of Néron component groups.

For a finite Galois splitting field the same lower bound applies to the increase in point rank after quotienting out the image of torsion cocycles. For losses modulo divisible classes there is a compact Selmer version. In the absence of rational $p$-torsion upstairs, minimum rank forces the kernels at **every intermediate field** via the orbit sizes in finitely many transitive Sylow sets. These are necessary conditions. The paper does not assume the field was built by a particular construction.

## Galois two-extensions over the original number field

[Prescribing restriction kernels of arbitrary two-power exponent over a fixed number field](normal.pdf) · [TeX](normal.tex) · [finite checks](check_normal.py)

For full Galois image on the two-torsion and a real place, every finite two-primary subgroup of the reduced Tate–Shafarevich group is the exact restriction kernel of a Galois two-extension. For an order $2^r$ subgroup, degree $2^r$ suffices in odd two-Selmer dimension. The second construction uses degree $2^{2r+1}$ and a local parity condition, available at a real place. Theorem 11 gives the complete reduced two-primary groups of the auxiliary twists at every intermediate level.

[All intermediate kernels in a product of multiquadratic splitting fields](mixed.pdf) · [TeX](mixed.tex) · [finite checks](check_mixed.py)

In the odd case a choice of cyclic summands gives one field per summand. In any subfield, the loss from that summand has order exactly the degree of the intersection with its own field. Mixed steps give no additional losses. Section 6 gives the corresponding prescription through any marked elementary quotient of a finite two-group, also for supersolvable groups.

Both papers distinguish the actual group from its quotient by divisible elements. The exact reduced statements and actual upper bounds use no finiteness hypothesis. An explicit finite list of rank-one inputs suffices for equality on the actual groups. First quadratic steps supplied by a pencil in the second paper give actual loss without that assumption. Ramification is allowed. These statements do not imply that every transfer-compatible diagram can occur over a fixed field. See [the obstruction](obstruction.pdf) and [the biquadratic example](biquadratic.pdf) below. All papers in this folder are working drafts.

## Biquadratic fields over the rationals for every elliptic curve

[Prescribing losses in biquadratic fields with the ground field fixed](blocks.pdf) ([source](blocks.tex), [checks](check_blocks.py), [output](checks_blocks.txt)). Given any elliptic curve over the rationals and one locally trivial class killed by two, a biquadratic field loses exactly its span. Each of the three quadratic fields loses nothing. This holds for the actual group and its quotient by divisible elements. There is no assumption on the torsion action, rank or finiteness. Ramification is allowed.

For lists, one marked biquadratic block per entry gives an exact formula at **every** subfield, including mixed subfields. An entry contributes when its entire block is present. This now works for **every** elliptic curve over the rationals. A binary subgroup of dimension r can therefore be realized exactly in degree 4^r. Theorem 3 gives sufficient conditions over other number fields.

Sections 2–8 prove the single-class result for all curves and the list result outside a subfamily of twists of y² = x³ + 16x. Section 9 completes the list argument using [Achenjang and Woo, Theorem A](https://arxiv.org/pdf/2611.16062v1#page=3). Section 10 gives a twist consequence and an explicit calculation over Q(√6) independent of that prime-values input. This is a fixed-ground-field result for this family of prescribed kernels. Other patterns can be impossible even on the three quadratic subfields of one biquadratic field.

## Sharp growth over a fixed field and compatible decompositions

[Direct summands and bounded ranks in cyclic extensions](summands.pdf) · [TeX](summands.tex) · [finite checks](check_summands.py) · [expected output](checks_summands.txt)

For a fixed abelian variety of dimension g, a cyclic extension of prescribed degree n can gain 2gt + O(1) copies of an explicit module of order n², where t is the number of ramified finite primes. The leading coefficient is best possible. In degree two these are cyclic groups of order four. The quadratic twist gains 2gt + O(1) elementary factors of order two. For prime-power degrees the remaining primary ranks and the Mordell–Weil ranks are bounded. The proof does not bound the order of the remainder.

Theorem 8 increases the Selmer group of the difference isogeny by any prescribed positive number of free blocks, retaining every original label, at every divisor of the degree. Theorem 9 adds a fixed Galois extension of arbitrary group and gives compatible direct summands at every intermediate field, including the mixed fields. Corollary 12 preserves the original restriction kernels as well. If preservation is imposed first, the exact increment is measured from that modified starting character.

These are proposed written proofs. The finite computations cover module identities, the local equations and the maps on examples. They do not prove the number-field arguments.

## Preserving a diagram over the original number field

[Preserving restriction kernels and minimizing point norms in finite embedding problems](lift.pdf) · [TeX](lift.tex) · [finite checks](check_lift.py)

Start with a marked extension already realizing a pattern of losses of locally soluble classes. If the marking lifts to the larger group at all, even nonsurjectively, one can make that lift surjective and keep the original pattern at **every subgroup**. This works for any kernel with a series of cyclic factors normal in the larger group, including every epimorphism of finite two-groups. The base field is unchanged. The proof treats finite lists of abelian varieties with arbitrary torsion actions.

Theorem 1 also controls point norms along the specified chains. With a split cyclic construction, including all finite abelian groups, all old points can be local norms and only degree multiples global norms. Further results give division of old classes, independent new direct summands, and a single tame abelian extension of finite local degrees with a countably infinite direct sum of copies of Q/Z as the locally trivial group of every positive-dimensional abelian variety over it.

These are proposed written proofs. Preserving an existing pattern does not imply that every pattern can start over a prescribed field. See the 571a1 calculation below. The degree-488 example concerns point norms only. The [standard-library calculation](check_norm_488.py) and [PARI calculation](norm_488.gp) independently test the 487 nontrivial character values exactly.

## A complete classification over the rationals for 571a1

[Restriction kernels for 571a1 over the rationals](biquadratic.pdf) · [source](biquadratic.tex) · [40 biquadratic examples](plane-check.gp) · [output](plane-check.txt) · [degree-eight comparison](rank-three.gp) · [output](rank-three.txt) · [independent rational checks](verify_571.py) · [output](checks_571.txt)

**No change of ground field.** For this curve, a list of three quadratic kernels in a biquadratic extension occurs precisely when at least one is zero or two are equal lines. Every subspace containing their sum can occur at the top. That leaves 116 of the 150 ordered diagrams allowed by inclusion and transfer. The classification holds separately for actual kernels and kernels modulo divisible elements. Each positive example realizes both at once. Ramification is allowed.

In degree eight we give two extensions with matching kernels on all 14 nontrivial proper subfields. Their corresponding twists agree on local two-Kummer images at every place, global two-Selmer spaces and rational point labels. The top kernels nevertheless differ. Two calculations explain the difference, one with an explicit half-sum of four points and one with Cassels–Tate pairings. Section 6 gives successive tests for a given multiquadratic extension, for any elliptic curve over a number field and with the permitted bottom-field labels supplied.

The two PARI/GP scripts are parts of the proposed proof. The Python script checks the square classes, points and finite tables independently of the PARI algorithms. It does not recompute the descent bounds or modular symbols. These are research drafts. The inverse classification over an arbitrary fixed field remains open.

## What fails over a fixed bottom field

[A Cassels–Tate obstruction to prescribing restriction kernels over a fixed number field](obstruction.pdf) · [source](obstruction.tex) · [PARI/GP checks](obstruction.gp) · [expected output](checks_obstruction.txt) · [finite checks](check_obstruction.py) · [expected output](checks_obstruction_linear.txt)

For the curve 571a1 over the rationals, suppose two quadratic fields each kill every class of order two. The third quadratic field in their biquadratic compositum must preserve every original class. This obstruction applies even with arbitrary ramification and full image on the two-torsion. More generally, at most half the quadratic characters can give full loss, with a bound on the sum of all the kernel dimensions. An explicit degree-eight field attains both bounds. Section 4 excludes eight of the 48 possible biquadratic lists up to relabelling the subfields, keeping the three original lines distinct.

For an everywhere unramified example, take the cyclic cubic field of conductor 7687. Each of its fifteen everywhere unramified quadratic extensions preserves the two-dimensional subgroup coming from the rationals. The paper also treats the quotients by divisible elements. These are working proofs. The computations check examples and finite steps. They do not prove the pairing formula or the general results.

## Every intermediate field in a given tower

[Restriction kernels at every level of a given Galois extension](allfields.pdf) · [source](allfields.tex) · [group calculations](check_allfields.py) · [expected output](checks_allfields.txt)

Start with **any given finite Galois extension** and mark classes separately over each intermediate field, including the top. One common disjoint extension of the bottom is allowed. The proposed classification uses restriction, transfer, conjugation and stability under the endomorphisms available at the respective fields. There is no condition on the torsion action, even when the given extension contains the division fields. The theorem includes the quotients by divisible elements. Several curves can be treated together if they are pairwise nonisogenous over the top.

The key new step is Proposition 4. It makes the prescribed groups come from transfers of classes at the top after a preliminary extension which preserves all old groups. The proof uses a ramification calculation from [the cyclic growth paper](growth.pdf), [the integral source](regular.pdf) and [geometric specialization](finite-groups/exact.pdf). The split-place hypothesis in the simpler degree estimate matters. A separate local correction applies when those places need not split in the generator fields. The accompanying checks exercise transfer in nonabelian groups and integral endomorphism coefficients. They do not prove the number-field statements. This is a working paper.

## One enlarged bottom, chosen before the pattern

[Prescribing restriction kernels for elliptic curves without hypotheses on the torsion action](regular.pdf) · [source](regular.tex) · [finite checks](check_regular.py) · [expected output](checks_regular.txt)

This draft proposes a classification for **every elliptic curve over every number field and every finite group**. For the classes over the original number field, the index inclusions, conjugacy and stability under actual endomorphisms are necessary and sufficient, with zero kernel at the bottom. The last stability rule is automatic over fields with a real place. Corollary 7 constructs one enlarged bottom field that works for every compatible prescription for a given group, even for any finite list of groups. It does not assert that a preassigned ground field works. New classes over the enlarged bottom are outside the assertion.

The proof uses an auxiliary abelian variety of dimension at most two and the integral Galois algebra. It relies on [the local argument](conditions.pdf) and [geometric specialization](finite-groups/exact.pdf). The [transfer argument](finite-groups/transfer.pdf) is needed for mixed group orders. The optional degree saving without rational torsion uses [the levels draft](finite-groups/levels.pdf). These are working proofs, independently checked in parts with AI assistance, without external peer review or a full formalization. The script exhausts ten finite module examples through four powers of the prime and 750 pairs of subgroup prescriptions. It does not test the arithmetic existence proof.

## Which patterns of disappearing classes are possible?

[Local Kummer conditions and prescribed restriction kernels for elliptic curves](conditions.pdf) · [source](conditions.tex) · [finite tests](check_conditions.py) · [curve calculations](conditions.gp)

Start with an elliptic curve over a number field and mark which of its old locally soluble torsors should acquire a point at each intermediate field. The proposed classification allows an everywhere unramified extension with any finite Galois group after changing its bottom field. It treats the old groups and their quotients by divisible elements. [The earlier geometric proof](finite-groups/exact.pdf) is a dependency, and [the transfer proof](finite-groups/transfer.pdf) is also used for mixed group orders.

For a finite two-group and a number field with a real place, the original compatibility rules suffice whenever the curve has no rational point of order two. The test also covers examples with one or three such points. It uses local Kummer subspaces to distinguish endomorphisms of the curve from extra symmetries of its torsion. For a curve with complex multiplication a line can pass the index rules but fail endomorphism stability. No assumption on torsion is needed to preserve all old classes. This gives no general prescription over a preassigned ground field.

## Higher powers of two in quadratic families

[Higher Selmer groups and the orders of Tate–Shafarevich factors in quadratic families](profiles.pdf) · [source](profiles.tex) · [finite checks](check_profiles.py) · [integral and prime calculations](profiles.gp)

The draft proposes a rule for every abelian variety over a number field. For an isogeny of 2-power degree, add the local counts for each intermediate quotient and then maximize. In discriminant order the logarithmic error has bounded exponential moments of every fixed order. The proof uses [Koymans and Smith, Theorem 2.7](https://arxiv.org/abs/2606.31649v1) for constant modules. See the [literature record](LITERATURE.md) for what is imported and what is proposed here.

For example, take the curve y² = x³ − x over the fifth cyclotomic field. Among twists from the rationals, almost every twist has about log log X cyclic factors each of orders two and four. On the original curve over the compositum with the varying quadratic field these orders become four and eight. The paper proposes arbitrarily many simultaneous heights by changing the fixed cyclic field. It also gives an example where maximizing separately at each prime predicts the wrong growth rate.

Section 6 is independent of the moment estimate. For every quadratic extension it compares the full list of orders over the extension with those over the base and on the twist. The error in the reduced partitions is bounded solely by the sizes of two base Selmer groups. The proof uses a comparison for norm kernels in arbitrary cyclic degree. No finiteness assumption on the actual Tate–Shafarevich groups is made. The checks cover finite steps only. These are proposed written proofs pending review.

## Typical fields and the effect of ordering

**[Direct factors of Tate–Shafarevich groups in almost all cyclic extensions](density.pdf)** · [TeX](density.tex) · [Python](check_density.py) · [PARI/GP](density.gp). This draft concerns any fixed positive-dimensional abelian variety A over a number field and any fixed degree n ≥ 2. In conductor order we obtain, outside an exceptional proportion bounded by a negative power of log X, Galois-fixed direct factors of every prime-power order dividing n, each with multiplicity at least a constant times log log X. They split in the actual and reduced groups, pair with factors for the dual and can be chosen compatibly in all layers. No bound on the growth of the Mordell–Weil rank is assumed.

In discriminant order, for the smallest prime p dividing n and H of order p, the analogous factors are copies of the regular module over the field of p elements for the quotient G/H. The entire p-rank has order log log X. In composite degree, the number of independent fixed copies of the cyclic group of order n now has an exponentially decaying upper tail. The two orderings are genuinely different.

The [finite checks](checks_density.txt) include an independent enumeration of points and 8-torsion over four finite fields, the two-height and regular-module calculations, and every binary symmetric matrix of size at most five grouped by its off-diagonal entries. The [GP calculation](density_gp.txt) gives the same two matrix ranks. On y² = x³ − x the proposal gives a fixed elementary subgroup of dimension at least eight splitting off over the quadratic field with radicand 10364239203. The scripts verify the local inputs and linear algebra. The Cassels–Tate and density arguments are written proofs awaiting review.

## Counting by field discriminant

**[Counting cyclic fields by discriminant with a prescribed primary group](bydiscriminant.pdf)** · [TeX](bydiscriminant.tex) · [Python](check_bydiscriminant.py) · [PARI/GP](bydiscriminant.gp). For the fixed curve of conductor 611, this draft counts cyclic fields of degree pᵃ, a ≥ 2, with no new points and a prescribed group B ⊕ B killed by pᵃ, subject to the stated splitting conditions. We obtain a proposed asymptotic for trivial action in all cases. With unrestricted action a bound on the number of cyclic factors of order greater than p suffices. It allows arbitrarily many order-p factors and covers every fixed B for all sufficiently large a. Only the number of pairs of order p contributes to the exponent of the iterated logarithm. At odd p, each additional such pair reduces the limiting trivial-action fraction by a factor p² in the proved range.

The [operator tests](checks_bydiscriminant.txt) check the truncated Frobenius ranks and the last norm on classes killed by p², including failures beyond the stated local bounds. The [nine character tests](bydiscriminant_gp.txt) include two degree-25 fields with the same degree-five subfield. The proposed full five-primary groups agree, while their fixed parts have orders five and 25. A third example shows why inertness matters. The field checks verify local inputs. The global group assertions depend on the written proofs.

## The remaining constant at two

**[The binary constant for prescribed groups in cyclic towers](binary.pdf)** · [TeX](binary.tex) · [Python](check_binary.py) · [PARI/GP](binary.gp). This follow-up proposes the missing leading constant for cyclic degree 2ᵃ. In degree four, among the indicated fields whose whole two-primary group is a pair of order four, the predicted proportion with trivial action is 1/3. The criterion requires two correlated binary matrix tests in degree four and an additional test in higher degrees. The lifting argument in Section 3, needed for degree eight and higher, deserves separate adversarial review.

The [finite checks](checks_binary.txt) verify the low-dimensional group-ring maps, probabilities, local lifts, and three explicit quartic examples. The [GP transcript](binary_gp.txt) checks those fields and the bottom quadratic twists independently. At conductors 156,017 and 47,009 the proposed top groups agree, with different fixed subgroups. The field of conductor 67,889 passes the first test and fails the second. Its bottom group alone does not determine the answer.

## Dropping the condition on field symmetries

**[Counting prescribed primary groups without prescribing the Galois action](actions.pdf)** · [TeX](actions.tex) · [Python](check_actions.py) · [results](checks_actions.txt). This uses the conductor paper below. With zero points and the abstract primary group prescribed, it gives the same order of growth even when field symmetries may permute the classes. At odd primes it gives a proposed exact limiting law for the fixed subgroup, including the proportion of fields in which every class is fixed. For example, in cyclic degree nine the latter proportion is 1/9 for a pair of order three and also 1/9 for a pair of order nine. The proof bounds losses through a tower by disjoint intervals of Jordan blocks, then evaluates the remaining classes over the first degree-p layer. The argument in this paper gives bounds up to constants at two in degree four and above. The separate binary draft addresses the constant.

## A proposed asymptotic by conductor

**[Counting cyclic fields with a prescribed Tate–Shafarevich group at one prime](counting.pdf)** · [TeX](counting.tex) · [Python](check_counting.py) · [PARI/GP](counting.gp). For the same fixed curve, this draft counts fields of degree pᵃ, split at a prescribed set including 2, 13, 47, p and infinity, with no new points and an entire prescribed finite primary group B ⊕ B fixed pointwise. It gives a proposed leading constant. If B has t cyclic factors and f of them have order pᵃ, the power of log log X is t + f. The shorter factors are forced to enter in pairs at one prime. The paper proves a matrix test for the profiles that contribute the leading term.

The 1 January correction changes the sign of the cohomology class in Theorem 4 of [the conductor paper](counting.pdf). The nonzero class gives the same contradiction with either sign, so no count changes. The revised Lemma 6 uses a single radical for each Fourier coefficient and now allows a small multiple of log log X many moving residue readings without exceptional lists. The count of groups still assumes a fixed target.

The [quadratic computations](counting_gp.txt) compare the alternating matrix with a separate twist two-descent on 492 conductors. All nullities agreed. The [other checks](checks_counting.txt) cover matrix probabilities, prime weights, residue constraints and the local dimension bound. No numerical inference about the asymptotic is made. Read [the existence theorem](whole.pdf) first for the shorter argument. The new analytic and arithmetic proofs remain under review.

## Prescribing the whole primary group

**[Prescribing the whole primary Tate–Shafarevich group of one elliptic curve](whole.pdf)** · [TeX](whole.tex) · [Python](check_whole.py) · [PARI/GP](whole.gp). Start here for the proposed answer about **all** the classes at a chosen prime. Keep the curve y² + y = x³ − x + 1 fixed. Choose any prime p and any finite abelian p-group B killed by pᵃ. The draft constructs cyclic fields of degree pᵃ with the whole p-primary group equal to B ⊕ B and all its elements Galois-fixed. Every finite primary group allowed for an elliptic curve by the alternating pairing occurs in this description. The proof treats each prime separately. It says nothing about the other primary parts in the chosen field.

The construction keeps a prime inert in the lower layers until its prescribed ramification starts. The key test asks whether a class can be divided by p while remaining locally trivial. Section 8 gives a small quartic example with no auxiliary prime. The polynomial x⁴ − 12970x² + 32425 gives a field of conductor 6,485 with proposed full two-primary group C₄² ⊕ C₂². The quadratic layer has C₂². The [finite checks](checks_whole.txt) cover the direct two-descent, local slopes and a norm identity. [PARI/GP](whole_gp.txt) separately checks the fields and twist. This is a written research draft under review.

## The minimum cyclic degree

**[The minimum cyclic degree for a prescribed fixed Tate–Shafarevich group](degree.pdf)** · [TeX](degree.tex) · [Python](check_degree.py) · [PARI/GP](degree.gp). Start here for the proposed answer when **only the top fixed group is prescribed**. Let n be the exponent of the desired finite abelian group B. On the curve y² + y = x³ − x + 1 the proposed minimum cyclic degree is n except when the two-primary part consists of an odd number of cyclic groups of the same nontrivial order. Then it is 2n. Every multiple of the minimum is allowed.

| Fixed group | Minimum cyclic degree |
| --- | --- |
| C₂ | 4 |
| C₄ | 8 |
| C₄ ⊕ C₄ | 4 |
| C₂ ⊕ C₄ ⊕ C₄ | 4 |
| C₄ ⊕ C₄ ⊕ C₄ | 8 |
| C₆ | 12 |

These minima concern the fixed group after quotienting by divisible classes. The constructed fields give the same answer for the ordinary fixed group with projection an isomorphism. The exceptional lower bound for the ordinary fixed group alone applies if the two-primary group upstairs is finite. We make no general finiteness assumption. Over an explicit cyclic quartic field of conductor 86,609 the proposed fixed group is C₂ inside a plane of order four. The proof uses an index-two norm pairing and lets some primes stay inert before they start ramifying. It uses [the odd-prime paper](odd.pdf) for odd primary parts and [the curve calculation](universal.pdf) for the arithmetic of the example curve.

## A classification for cyclic towers

**[Fixed Tate–Shafarevich groups at odd primes in cyclic extensions of minimal degree](odd.pdf)** · [TeX](odd.tex) · [checks](check_odd.py). Theorem 1 works over any number field with vanishing p-Selmer and sufficiently large image on the indicated torsion, for each odd p including 3. Every finite abelian p-group B killed by pᵃ occurs as the full fixed p-primary group in cyclic degree pᵃ. In every degree pʲ layer the whole primary group is free over ℤ/pʲ, with rank the smallest even integer at least the generator rank of B. The point group stays unchanged.

Theorem 2 combines this with [the earlier construction at two](universal.pdf) and [the joint image calculation](support.pdf). On the single curve y² + y = x³ − x + 1 and in degree n equal to the exponent of B, the whole fixed groups can be B[d] at **every divisor d of n** exactly when the two-primary generator rank is even. This includes every odd-order group. The necessary parity is a condition for the tower, and need not be a condition on an isolated top layer.

A single unpaired generator defeats the old test. Proposition 6 uses a second local reading controlled by a central coordinate in a Heisenberg group. Lemma 7 derives an additional restriction at three by lifting to level nine. These two steps and the character choices in Lemma 4 are the first places to try to break the proof. [Graham](https://hexagonmath.org/pdf/2612.00109v2) already realizes arbitrary fixed p-groups in a different degree range. The arithmetic existence claims are written proofs under review.

## The exact number of ramified primes

**[How many primes must ramify?](support.pdf)** · [TeX](support.tex) · [checks](check_support.py). Keep the group, curve, minimal degree and full tower conditions of [the fixed-group paper](universal.pdf). Let 2r be the largest primary generator rank. For r ≥ 2 the proposed minimum is r even when many different primes divide the degree. There is one correction if both bad primes must split, under the stated local conditions. When the two-primary part has rank 2r and exactly one factor of order two, the minimum rises to r + 1. The proof uses a fourth-power obstruction and simultaneous choice of residue and Selmer data. The general r = 1 case without that correction is open here.

## Prescribing a whole fixed group

**[Prescribing the fixed Tate–Shafarevich group of one elliptic curve](universal.pdf)** · [TeX](universal.tex) · [Python](check_universal.py) · [PARI/GP](universal.gp). For the single curve y² + y = x³ − x + 1, the proposed construction realizes a finite abelian group B as the full fixed group in cyclic degree equal to its exponent n. This degree is minimal. The hypothesis is an even number of generators for each primary part. Their orders can be unequal. The fixed groups at every intermediate degree d are B[d]. In the pure prime-power towers the proof also determines all rational points and the entire corresponding primary group.

At conductor 10,816,537 two explicit quartic fields give a fixed group C₂ ⊕ C₄ inside C₄ ⊕ C₄. A rational point on a different quadratic twist determines the required local choice. The last section combines the construction with the [finite group papers](finite-groups/) to prescribe how the fixed classes disappear in unramified extensions after one common base change. Only this application uses those two papers. [Graham](https://hexagonmath.org/pdf/2612.00109v2) gives an earlier realization theorem for arbitrary generator ranks in sufficiently high prime-power degree for eligible primes. See [the comparison](LITERATURE.md).

## Least discriminants

**[Least discriminants and counts for large Tate–Shafarevich groups](discriminants.pdf)** · [TeX](discriminants.tex) · [finite checks](check_discriminants.py). How small can the discriminant of a field be if we want many independent failures? For a fixed elliptic curve over a number field the draft gives the following proposed leading coefficients of the logarithm of the least relative discriminant norm, expressed in units of r log r.

| Family | What must have rank at least r | Coefficient |
| --- | --- | --- |
| Any fixed nontrivial Galois 2-group | Full order-two subgroup upstairs | 1/2 |
| Cyclic of degree N | Fixed classes of order d, a divisor of N greater than one | N(1−1/d)/2 |
| Cyclic of degree N | Fixed classes of order N with nondegenerate pairing | (N−1)/2 |

For example, in cyclic quartic extensions the three tests of full two-rank, fixed two-rank and fixed four-rank cost 1/2, 1 and 3/2 respectively. The known quadratic result over the rationals is due to [Graham](https://hexagonmath.org/pdf/2612.00035v1). The sharp estimates use a bounded number of extra primes, a short character sum and a central twist. The draft includes higher-dimensional results with a restriction at small primes.

**Mixed groups and field counts.** Theorem 6 treats a list of invariant factors d₁, …, dᵣ dividing N. Each contributes N(1−1/dⱼ)/2 to the coefficient of log r for an elliptic curve. Proposition 7 uses Poitou–Tate duality to avoid a splitting condition in a growing intermediate field. Theorem 8 asks how often the extremes occur. Among quadratic extensions of discriminant norm at most X, imposing two-rank at least c log X / log log X leaves X^(1−c/2+o(1)) fields for 0 < c < 2. At the endpoint the exponent alone gives no existence guarantee.

## Cyclic growth

**[Direct summands of Tate–Shafarevich groups in cyclic extensions](growth.pdf)** · [TeX](growth.tex) · [finite checks](check_growth.py). Theorem 8 proposes that for any fixed positive-dimensional abelian variety over any number field, every nonzero finite abelian group of exponent n occurs as a direct summand after a cyclic extension of degree n. This includes mixed orders. It makes no claim that n is minimal without the specified construction. A triangular part of the Cassels–Tate pairing then gives direct factors of prescribed order. The proof follows the classes through every layer, even in a compositum with a fixed Galois extension. For elliptic curves with trivial initial p-Selmer group and the specified residual condition, Theorems 2 and 9 give exact formulas for the whole p-primary part, including a family of actions with mixed exponents. Theorem 10 rules out new rational points and attains a sharp ramification count in the single-order case with at least two ramified primes. A version works in all dimensions once there are sufficiently many primes. The field varies, the abelian variety stays fixed. The proposed advance is the splitting and simultaneous control. Growth in cyclic extensions was already known.

## Restriction kernels

1. **[Prescribing restriction kernels over a fixed number field](fixed.pdf)** · [TeX](fixed.tex). For a prime p and an elliptic curve with the specified residual image, prescribe which original classes disappear over fields and their composita. With independent Selmer lifts the formula covers every intermediate field of a product of symmetric extensions. A variant concentrates a prescribed elementary subgroup in one unramified prime-degree step over a varying field. A separate theorem gives a sharp dimension bound for realizing all increasing solubility rules on one collection of fields.
2. **[Four quadratic twists and one unramified step](example.pdf)** · [TeX](example.tex) · [PARI/GP](example.gp). A concrete real biquadratic example with radicands 21 and 53. The diagonal quadratic subfield preserves both original directions and has two cyclic factors of order four. A final unramified quadratic step kills their doubles. This computation uses exact rational descents.
3. **[Prescribing restriction kernels throughout a two-group extension](towers.pdf)** · [TeX](towers.tex). In a fixed two-group tower, impose compatible subgroups defined separately over every intermediate field after disjoint base change. The second theorem starts with a single original group and allows an everywhere unramified extension with a varying bottom field. The geometric argument in Section 7 merits particular scrutiny.
4. **[Exact restriction kernels for finite groups](finite-groups/)** · [given Galois diagram](finite-groups/exact.pdf) · [unramified realization](finite-groups/unramified.pdf). The first draft treats all intermediate fields of a finite Galois extension, with simultaneous degree valuations and control of the full old groups. The second gives a varying-base theorem for p-solvable groups and a reduced version for arbitrary finite groups. Both state the required residual hypotheses.

Read the [literature and scope note](LITERATURE.md) before citing these drafts. No general finiteness conjecture on Tate–Shafarevich groups is assumed. The proofs are written arguments under review. These are not peer-reviewed papers, priority determinations or complete formal proofs.

## Reproduction

On a trusted checkout, `python3 -I replay.py` runs the listed Python and PARI/GP calculations sequentially and compares the output with the recorded files. Use `python3 -I replay.py --only check_fixedtop.py` for one program. The optional command `python3 -I replay.py --build` also rebuilds the listed manuscripts in temporary directories, using Tectonic's local cache, and compares their extracted layout text with the supplied PDFs. Populate that cache first if needed. The text comparison can depend on the font bundle and tool versions. The January 2 replay used Python 3.13.5, PARI/GP 2.19.1, Tectonic 0.17.0 and Poppler pdftotext 25.07.0. These tests cover finite calculations and typesetting. They do not verify the written proofs.

From this directory, with Python 3.10 or later, PARI/GP 2.19.1, and Tectonic with the necessary fonts and packages available, run

```sh
python3 -I check_cross.py > actual_cross.txt && diff -u checks_cross.txt actual_cross.txt
python3 -I check_dyadic.py > actual_dyadic.txt && diff -u checks_dyadic.txt actual_dyadic.txt
python3 -I check_labelled.py > actual_labelled.txt && diff -u checks_labelled.txt actual_labelled.txt
python3 -I check_involutions.py > actual_involutions.txt && diff -u checks_involutions.txt actual_involutions.txt
python3 -I check_ray.py > actual_ray.txt && diff -u checks_ray.txt actual_ray.txt
python3 -I check_uniform.py > actual_uniform.txt && diff -u checks_uniform.txt actual_uniform.txt
python3 -I check_higher.py > actual_higher.txt && diff -u checks_higher.txt actual_higher.txt
python3 -I check_prescribed.py > actual_prescribed.txt && diff -u checks_prescribed.txt actual_prescribed.txt
gp -fq prescribed.gp > actual_prescribed_gp.txt && diff -u prescribed_gp.txt actual_prescribed_gp.txt
python3 -I check_boundary.py > actual_boundary.txt && diff -u checks_boundary.txt actual_boundary.txt
python3 -I check_characters.py > actual_characters.txt && diff -u checks_characters.txt actual_characters.txt
python3 -I check_descent.py > actual_descent.txt && diff -u checks_descent.txt actual_descent.txt
python3 -I check_joint.py > actual_joint.txt && diff -u checks_joint.txt actual_joint.txt
python3 -I check_inflation.py > actual_inflation.txt && diff -u checks_inflation.txt actual_inflation.txt
python3 -I check_quadratics.py > actual_quadratics.txt && diff -u checks_quadratics.txt actual_quadratics.txt
python3 -I check_sections.py > actual_sections.txt && diff -u checks_sections.txt actual_sections.txt
python3 -I check_fixedtop.py > actual_fixedtop.txt && diff -u checks_fixedtop.txt actual_fixedtop.txt
python3 -I check_cubic.py > actual_cubic.txt && diff -u checks_cubic.txt actual_cubic.txt
python3 -I check_dihedral.py > actual_dihedral.txt && diff -u checks_dihedral.txt actual_dihedral.txt
python3 -I check_incidence.py > actual_incidence.txt && diff -u checks_incidence.txt actual_incidence.txt
python3 -I check_trees.py > actual_trees.txt && diff -u checks_trees.txt actual_trees.txt
python3 -I check_wide.py > actual_wide.txt && diff -u checks_wide.txt actual_wide.txt
python3 -I check_eight.py > actual_eight.txt && diff -u checks_eight.txt actual_eight.txt
python3 -I check_ramified.py > actual_ramified.txt && diff -u checks_ramified.txt actual_ramified.txt
python3 -I check_fibres.py > actual_fibres.txt && diff -u checks_fibres.txt actual_fibres.txt
python3 -I check_squareclasses.py > actual_squareclasses.txt && diff -u checks_squareclasses.txt actual_squareclasses.txt
python3 -I check_products.py > actual_products.txt && diff -u checks_products.txt actual_products.txt
python3 -I check_families.py > actual_families.txt && diff -u checks_families.txt actual_families.txt
python3 -I check_lattices.py > actual_lattices.txt && diff -u checks_lattices.txt actual_lattices.txt
python3 -I check_leaves.py > actual_leaves.txt && diff -u checks_leaves.txt actual_leaves.txt
python3 -I check_orbit_rank.py > actual_orbit_rank.txt && diff -u checks_orbit_rank.txt actual_orbit_rank.txt
python3 -I check_normal.py > actual_normal.txt && diff -u checks_normal.txt actual_normal.txt
python3 -I check_mixed.py > actual_mixed.txt && diff -u checks_mixed.txt actual_mixed.txt
python3 -I check_blocks.py > actual_blocks.txt && diff -u checks_blocks.txt actual_blocks.txt
python3 -I check_summands.py > actual_summands.txt && diff -u checks_summands.txt actual_summands.txt
python3 -I check_lift.py > actual_lift.txt && diff -u checks_lift.txt actual_lift.txt
python3 -I check_norm_488.py > actual_norm_488.txt && diff -u checks_norm_488.txt actual_norm_488.txt
gp -fq norm_488.gp > actual_gp_norm_488.txt && diff -u norm_488.txt actual_gp_norm_488.txt
gp -fq plane-check.gp > actual_plane.txt 2>&1 && diff -u plane-check.txt actual_plane.txt
gp -fq rank-three.gp > actual_rank_three.txt 2>&1 && diff -u rank-three.txt actual_rank_three.txt
python3 -I verify_571.py > actual_571.txt && diff -u checks_571.txt actual_571.txt
python3 -I check_obstruction.py > actual_obstruction_linear.txt && diff -u checks_obstruction_linear.txt actual_obstruction_linear.txt
gp -fq obstruction.gp > actual_obstruction.txt && diff -u checks_obstruction.txt actual_obstruction.txt
python3 -I check_allfields.py > actual_allfields.txt && diff -u checks_allfields.txt actual_allfields.txt
python3 -I check_regular.py > actual_regular.txt && diff -u checks_regular.txt actual_regular.txt
python3 -I check_conditions.py > actual_conditions.txt && diff -u checks_conditions.txt actual_conditions.txt
gp -q -f conditions.gp > actual_conditions_gp.txt 2>&1 && diff -u conditions_gp.txt actual_conditions_gp.txt
python3 -I check_profiles.py > actual_profiles.txt && diff -u checks_profiles.txt actual_profiles.txt
gp -q -f profiles.gp > actual_profiles_gp.txt 2>&1 && diff -u profiles_gp.txt actual_profiles_gp.txt
python3 -I check_density.py > actual_density.txt && diff -u checks_density.txt actual_density.txt
gp -q -f density.gp > actual_density_gp.txt 2>&1 && diff -u density_gp.txt actual_density_gp.txt
python3 -I check_bydiscriminant.py > actual_bydiscriminant.txt && diff -u checks_bydiscriminant.txt actual_bydiscriminant.txt
gp -q -f bydiscriminant.gp > actual_bydiscriminant_gp.txt 2>&1 && diff -u bydiscriminant_gp.txt actual_bydiscriminant_gp.txt
python3 -I check_binary.py > actual_binary.txt && diff -u checks_binary.txt actual_binary.txt
gp -q -f binary.gp > actual_binary_gp.txt 2>&1 && diff -u binary_gp.txt actual_binary_gp.txt
python3 -I check_actions.py > actual_actions.txt && diff -u checks_actions.txt actual_actions.txt
python3 -I check_counting.py > actual_counting.txt && diff -u checks_counting.txt actual_counting.txt
gp -q -f counting.gp > actual_counting_gp.txt 2>&1 && diff -u counting_gp.txt actual_counting_gp.txt
python3 -I check_whole.py > actual_whole.txt && diff -u checks_whole.txt actual_whole.txt
gp -q -f whole.gp > actual_whole_gp.txt 2>&1 && diff -u whole_gp.txt actual_whole_gp.txt
python3 -I check_degree.py > actual_degree.txt && diff -u checks_degree.txt actual_degree.txt
gp -q -f degree.gp > actual_degree_gp.txt 2>&1 && diff -u degree_gp.txt actual_degree_gp.txt
python3 -I check_odd.py > actual_odd.txt && diff -u checks_odd.txt actual_odd.txt
python3 -I check_support.py > actual_support.txt && diff -u checks_support.txt actual_support.txt
python3 -I check_universal.py > actual_universal.txt && diff -u checks_universal.txt actual_universal.txt
gp -q -f universal.gp > actual_universal_gp.txt 2>&1 && diff -u universal_gp.txt actual_universal_gp.txt
python3 -I check_discriminants.py > actual_discriminants.txt && diff -u checks_discriminants.txt actual_discriminants.txt
python3 -I check_growth.py > actual_growth.txt && diff -u checks_growth.txt actual_growth.txt
python3 -I check.py > actual.txt && diff -u checks.txt actual.txt
python3 -I check_c8.py > actual_c8.txt && diff -u checks_c8.txt actual_c8.txt
gp -q -f example.gp > actual_gp.txt 2>&1 && diff -u example.txt actual_gp.txt
tectonic conditions.tex
tectonic regular.tex
tectonic allfields.tex
tectonic obstruction.tex
tectonic biquadratic.tex
tectonic lift.tex
tectonic summands.tex
tectonic blocks.tex
tectonic normal.tex
tectonic mixed.tex
tectonic orbit_rank.tex
tectonic leaves.tex
tectonic lattices.tex
tectonic families.tex
tectonic products.tex
tectonic squareclasses.tex
tectonic fibres.tex
tectonic ramified.tex
tectonic eight.tex
tectonic wide.tex
tectonic trees.tex
tectonic incidence.tex
tectonic dihedral.tex
tectonic cubic.tex
tectonic fixedtop.tex
tectonic sections.tex
tectonic quadratics.tex
tectonic inflation.tex
tectonic joint.tex
tectonic descent.tex
tectonic characters.tex
tectonic boundary.tex
tectonic prescribed.tex
tectonic higher.tex
tectonic uniform.tex
tectonic ray.tex
tectonic involutions.tex
tectonic labelled.tex
tectonic dyadic.tex
tectonic cross.tex
tectonic profiles.tex
tectonic density.tex
tectonic bydiscriminant.tex
tectonic binary.tex
tectonic actions.tex
tectonic counting.tex
tectonic whole.tex
tectonic degree.tex
tectonic odd.tex
tectonic support.tex
tectonic universal.tex
tectonic discriminants.tex
tectonic growth.tex
tectonic fixed.tex
tectonic example.tex
tectonic towers.tex
```

The discriminant checks cover the local costs, alternating shifts, orbit sums, finite Fourier identities, a lower sieve inequality, mixed weights, nested pivots and relaxed local coordinates. They include failures for a four-dimensional block and for a group of the wrong characteristic. The growth checks test the triangular minor, local alternating blocks, mixed fields in four direct products, cyclic orbit matrices and layer multiplicities. They include a negative test for the order of multiplication in a coset sum. The other Python checks enumerate small subgroup configurations and increasing functions. The GP calculation supplies the numerical inputs to the example, including the two-descent and pairing ranks. Compare its entire transcript and reject any error. The mathematical deductions are in the papers. Finite tests cannot establish the existence theorems. A different GP version may return equivalent quartics with other equations.
