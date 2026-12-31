# Selmer lifting and the entire group

Source at the pinned commit is `research-notes/historical-problems/selmer-patterns/selmer.tex`, §8.2, lines 3052–3190. The unnamed column test and the radical assertion lead into the sufficiency argument for Theorem 14, `thm:allsha`. All declaration names below are in `Nilsson.Selmer` in `Nilsson/Selmer.lean`.

## Model and hypotheses

Lean's index `j` is one less than the paper's level number. Thus `j = 0` means 2-Selmer and `j = q` means the last test at exponent 2^(q+1). The group `G` in this file models the **total two-primary Selmer group**. In the application, the absence of rational 2-torsion identifies finite-level groups with its corresponding torsion subgroups. The paper also uses the letter G for other groups. Here `H` denotes the two-primary Tate–Shafarevich quotient, and `Q` denotes a quotient carrying a perfect pairing.

`Data I G R C q` takes an ordered coordinate set I, additive commutative groups G, R, C, and a testing depth q. Main theorems use finite I. R models the residual target, C the values of the pairing. The hypotheses are as follows.

* `base` identifies the vector group I → ℤ/2 with G[2]. `pair` is biadditive and alternating. `orthogonal` requires that annihilating G[2] implies admitting a half in G. The module proves this implication separately from perfect duality modulo a 2-divisible kernel.
* The additive residual operator A is even. `Level A j x` means A(x) belongs to 2^(j+1)R. The eliminated coordinates x are represented by integer vectors. `cls` associates group elements to them. At level zero the class is reduction modulo two followed by `base`. At each tested level j every element killed by 2^(j+1) has a representative in the kernel. Equal classes there have congruent coordinates modulo 2^(j+1). Reducing one level corresponds to doubling. No implication from a zero column to a lift is an input.
* A fixed additive functional Φ on R takes values in vectors modulo 2^(q+1), with Φ(A(eᵢ))ₖ = 2Mₖᵢ in that ring. M uses natural representatives. `bit` embeds ℤ/2 additively in C. For j < q, if A(x) = 2^(j+1)r, the pairing of the corresponding class with the kth basis vector is the bit of Φ(r)ₖ. This is the cochain evaluation input on actual residual obstructions. It is required only after divisibility of A(x) has been established.
* `Pattern M q` prescribes cyclic orders 2^(dᵢ+1), dᵢ < q, in nondecreasing order with a fixed-point-free involution pairing equal depths. For k < i only, Mₖᵢ is 2^dᵢ when k is the mate of i and zero otherwise, modulo 2^(dᵢ+1). Thus only the low bits used in the proof are required. The initial elementary block is written in a symplectic basis. Its existence and the choice of the ordered generators are external.
* The whole-group conclusion assumes only pointwise two-primary torsion in G beyond the preceding data. The quotient conclusion also assumes a surjection G → H with 2-divisible kernel.

## Verified implications

| Declaration | Result |
| --- | --- |
| `PerfectMod.annihilator`, `PerfectMod.orthogonal` | If the pairing descends along a surjection with 2-divisible kernel to a perfect pairing Q → Hom(Q,C), with C divisible over the integers, annihilating G[2^j] is equivalent to being in 2^jG. The proof descends a character to 2^jQ and extends via Mathlib's Baer criterion. |
| `PerfectMod.radical_iff` | Pairing a lift x trivially with every 2^j y for y killed by 2^(j+1) is equivalent to 2^j x admitting a 2^(j+1)-division. For x killed by 2^(j+1) this is precisely the radical criterion for the next image. |
| `Data.lift_fixed`, `Data.column_test`, `Data.read_column` | Fixed kernel coordinates eᵢ lift through level j iff the full column is divisible by 2^j. For j < q the bit after that division reads the pairing against every basis vector. The proof uses evenness to absorb a change of representatives and establishes both directions of the test. |
| `Data.on_survivors`, `Data.triangular_lift`, `Data.detects` | The upper-triangle pattern suffices. Induction uses earlier rows explicitly and alternation on survivors. At a disappearing depth a paired test isolates the partner's coordinate. |
| `Data.image_iff` | A base vector w is in 2^jG iff its coordinates of depth below j all vanish, for arbitrary j including levels above q. |
| `Data.generate`, `Data.independent_generators`, `Data.entire_group` | Descending on the order of an element gives generation. The kernel is tested on two-torsion. The resulting additive equivalence identifies G with the product of the prescribed cyclic groups. |
| `Data.bounded`, `Data.divisible_zero`, `Data.sha_double` | G is killed by 2^q and has no nonzero subgroup admitting internal halves. The quotient H is additively equivalent to `P.Target × P.Target`, with one cyclic factor in each copy for every paired orbit. |

## Remaining handwritten steps

The formal result starts with abstract groups and the supplied arithmetic identifications. It does not construct an elliptic curve, prove Kummer exactness, construct the normalized cochain complex and its elimination, or prove that its fixed functional evaluates Cassels–Tate. The number-theoretic duality theorem and divisibility of the kernel of the actual Kummer quotient remain external. Converting the triviality of that kernel into Mordell–Weil rank zero uses arithmetic input. Realizing the upper triangle simultaneously by twisting, establishing the local compatibility and counting positive proportions are separate steps. These declarations prove the conditional group deduction inside Theorem 14.

## Which rows the cochain input uses

`Data.obstruction` must hold for every divisible residual across the tested levels with one fixed functional and **all original test rows**, including earlier nonsurvivors. Changing a lift can change those earlier entries. Alternation on surviving vectors alone does not justify this arithmetic input. Only tests against G[2] are bit-valued. The ambient pairing group must accommodate higher torsion, for example ℚ/ℤ in the intended application.

[Links.md](Links.md) and [Weighted.md](Weighted.md) continue this argument through the conditional simultaneous prescription. [Ramsey.md](Ramsey.md) gives the finite uniform rank lemma. Identifying its output with the cochain tests for the half-entries, including the earlier rows, remains an arithmetic step.
