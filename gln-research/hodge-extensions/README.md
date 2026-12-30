# Hodge signs and split hypersurfaces

**Willy Nilsson · Research drafts with substantial AI assistance · 30 December 2026**

These arguments are open for review. No manuscript here claims a resolution of the full Hodge standard conjecture or the Millennium Prize Hodge conjecture. The computational checks test finite steps. The drafts have had targeted AI review. They have no independent human certification. A few finite lemmas have passed local Lean kernel replay. The full geometric arguments remain written proofs.

## [The interior rank profile of Lefschetz inverses on powers](exterior.pdf)

For fixed interior slopes the proposed limiting rank fraction in Betti cohomology has three cases. The new argument gives an explicit exterior algebra formula when adjoining parity formally suffices but the actual conjecture fails. It also distinguishes exponential and polynomial losses for homological and numerical classes without assuming projectors. These are criteria, and proving the required geometric lower bound is open. [Source](exterior.tex) · [Earlier invariant argument](super.pdf).

## [Testing odd differentials with rational permutation idempotents](hook.pdf)

A hypothetical nonzero odd tensor differential forces a specific rectangular Young projector on a power to be nonzero in cohomology and numerically zero. The rectangle is minimal for detecting the difference between cohomology and the homology of this differential. No actual example of this failure for all algebraic cycles is known here. [Source](hook.tex).

## [Odd operations on sections and products](sections.pdf)

If an odd operator annihilates all genuine algebraic tensors on powers, it extends uniquely across smooth ample sections. Pairing two copies isolates each primitive part without assuming its projector is algebraic. The same argument explains why adjoining varieties already satisfying the Lefschetz conjecture does not alone rule out such an operator. [Source](sections.tex).

## [Mixed products of K3 and Mumford families over five fields](forest.pdf)

An exact minimization over a finite forest combines the three quartic constructions and the two cubic-base Mumford constructions. The conclusion depends on the specified geometric inputs and the lists of admissible periods. Sharing two elliptic characters between the same two sources can defeat the shift argument. This is a limitation of the proof method. [Source](forest.tex) · [Finite tests](forest_check.py) · [Output](forest_checks.txt).

## [Mumford tensor sources for two sextic K3 loci](sextic.pdf)

Given the two independent-period constructions, the proposed result algebraizes the specified Clifford map and gives ordinary and generalized rational Hodge on the mixed powers of a K3 surface with its Kuga–Satake variety. The field on transcendental cohomology is cyclotomic of conductor 7 or 9. Rank one and all CM periods in rank two are allowed. Non-CM binary planes in the main theorem must be isotropic at finite places. Section 11 exhibits why that hypothesis does real work. Section 12 gives a separate, conditional implication from an external Eisenstein construction at conductor 9.

The reference surfaces and the ordinary Hodge result for powers of one surface have predecessors, credited in Section 10. [Source](sextic.tex) · [Monomial and character checks](sextic_check.py) · [Independent arithmetic and examples](sextic_review.py) · [Output](sextic_review.txt).

## [Mixed products over all three quartic fields](acrossquartic.pdf)

Conditional on the [quartic constructions](quartic.pdf), an integer shift by a shared elliptic character achieves the exact joint level even when the naive sum of separate levels is too large. This extends the mixed statement to products over all three fields, with the independence condition of Section 1. In particular it permits arbitrary mixtures of the non-CM cases specified there. [Source](acrossquartic.tex) · [Exact tests](acrossquartic_check.py) · [Output](acrossquartic_checks.txt).

## [Quartic fields and the specified Kuga–Satake tensor](quartic.pdf)

For a projective complex K3 surface suppose its transcendental part has rank at most three over one of the cyclotomic fields of conductors 5, 8 and 12, by Hodge endomorphisms with conjugation adjoint. This draft proposes algebraicity of the actual Clifford correspondence and ordinary and generalized rational Hodge on the mixed powers with its Kuga–Satake varieties. It uses two orientations of a product pencil, then a larger reference surface and a rational Hodge isometry. The auxiliary abelian assertion treats one indefinite place. See Section 8 for the precise joint restriction at CM periods and Section 24 for prior results. Ordinary Hodge on powers of a single such surface was known.

[Source](quartic.tex) · [Pencil tests](quartic_check.py) · [Marking tests](quartic_markings.py) · [Independent arithmetic](quartic_independent.py) · [Further independent checks](quartic_review.py). The tests cover finite calculations. Support, the Hodge group, descent and period arguments are written proofs for review.

## [Counting top forms on product pencils](intervals.pdf)

[Source](intervals.tex) · [Two independent counts](intervals_check.py) · [Output](intervals_checks.txt)

A one-variable test replaces the chains of jet inequalities. The exact dimension formula includes isolated contributions at coincident jumps. Omitting one would give three instead of four in the example of Section 5. The same test applies to repeated rows and yields a proposed exterior-square correspondence in a three-dimensional family at conductor twelve.

The [second-moment obstruction](variance.pdf) proves a limit on this method when two of the three ranks are at least three. It includes a degree-fourteen case with no restriction that the third row be mixed. It does not exclude other correspondences. [Source](variance.tex) · [Arithmetic checks](variance_check.py) · [Output](variance_checks.txt)

## [Cyclic pencils for ranks three, two and one](rank321.pdf)

[Source](rank321.tex) · [Certificate search](rank321_check.py) · [Output](rank321_checks.txt) · [Independent test of the printed chains](rank321_independent.py) · [Output](rank321_independent.txt)

The proposed argument realizes a weight-one tensor over either cyclotomic field of conductor 7 or 9. It includes a new example with one ramified input. All 24 chains exclude all 1,301 possible coefficient positions, with an independent full-rank jet calculation at one configuration. The geometry is a written proof. Under the independence hypotheses in Section 12, the exact excess of degree-four Hodge classes over products of divisors on the nth power is **3n²(n²+1)/2**. The unrestricted mixed assertion uses the [OpenAI CM preprint](https://github.com/openai/math/tree/main/preprints/The-rational-Hodge-conjecture-for-CM-abelian-varieties-October-6-2026). The ramified Mumford fourfold problem in Section 13 is open here.

The [special-period supplement](marked.pdf) gives a direct argument without the general CM theorem for each individual all-power assertion and certain mixtures. It uses both independent-parameter pencil inputs. A third distinct marking of a non-Galois cubic introduces a column relation outside the row argument. [Source](marked.tex) · [Rank and matching checks](marked_check.py) · [Output](marked_checks.txt)

## [Three equally spaced characters on cubic covers](spaced.pdf)

[Source](spaced.tex) · [Exact arithmetic](spaced_check.py) · [Output](spaced_checks.txt)

For the curves yᵐ = x(x−1)(x−t), a surface pencil gives a proposed geometric reduction at **arbitrary periods**. It replaces paired two-dimensional factors with lines on yᵐ = x³−1. The proof includes a common orientation calculation that works even for incompatible compact signatures at degrees 7 and 14. Theorem A requires the stated CM input. Theorem B has a direct proof in the three-power tower when each maximal CM factor is just the order-three part. Earlier determinant and Fermat results also cover this application. Theorem C uses a smaller Fermat input for orders 7 and 14.

The [elementary classification](splitset.pdf) identifies all pairs of distinct denominators with the same nonempty split support. Between orders 9 and 18 the scalar signs can be aligned. Between 7 and 14 they cannot. The [source](splitset.tex), [test](splitset_check.py) and [run through 4,096](splitset_checks.txt) accompany the proof.

## [The conductor-seven pencil](seven.pdf)

[Source](seven.tex) · [Flag tables](seven_check.py) · [Output](seven_checks.txt) · [Independent jet calculation](seven_independent.py) · [Output](seven_independent.txt)

The proposed support theorem uses three different cyclic covers of degree fourteen at independently chosen parameters. All 720 possible positions fail the strict inequalities. An independent calculation on the raw jets gives rank 120 of 120 in all six sectors in two test configurations. Omitting the final minus one in the valuation calculation gives ranks 68 or 69 there. These checks do not establish the geometry.

## [Mixed products at independent Mumford periods](mixed.pdf)

[Source](mixed.tex)

Given the two pencil inputs, this draft deduces ordinary rational Hodge on arbitrary mixed products from the two unramified families, including CM members. The generalized assertion on mixed products has additional independence hypotheses. Section 11 gives a consequence for arbitrary products of the cubic-cover Jacobians of orders dividing 14 or 18, with elliptic factors allowed. This route uses neither a general CM theorem nor the degree-42 Fermat result.

**Prior work.** [Santini](https://hexagonmath.org/pdf/2612.11244v1) reports Zheng's earlier self-power result. [The December 21 discussion](https://rstation.ai/r/hodge_conjecture/posts/193) records overlapping claims, also for mixed non-CM products under the stated conditions. The questions for review here are the geometric constructions, their independent-period scope and which additional consequences survive comparison. No priority claim.

## [Six switches in a ramified deformation](cube.pdf)

[Source](cube.tex) · [Signed matrix check](cube_check.py) · [Output](cube_checks.txt)

A different object gives a proposed finite lift in **every one of the sixteen directions** of the split Weil chart through order three, with the ambient motion starting at order two. A scalar assignment cannot meet the specified pairwise signs. The signed matrices meet all of them. The program checks 768 reversal comparisons and classifies 13,824 ordered triples. The geometric triple-product identities are written arguments. A lift to every order, which would be needed for the proposed geometric application, is still missing.

## [An equivariant deformation for split Weil eightfolds](cycle.pdf)

[Source](cycle.tex) · [Character, matrix and Lie bracket checks](cycle_check.py) · [Output](cycle_checks.txt)

For the Gaussian field, this draft proposes a family of dimension at least eight in a sixteen-dimensional moduli space. It constructs cycles by deforming a complex of eight summands, using two symmetries to eliminate a remaining obstruction of dimension two. The argument includes the proposed formal Fourier transform and algebraization. The claim for all powers concerns the very general member of this family. Other families with full Hodge group are known. Whether this construction gives new members is unsettled.

The verification script checks the finite representation data. The analytic and deformation arguments in Sections 6–13 especially need independent scrutiny.

## [A surface pencil for the Mumford fourfolds of conductor nine](mumford.pdf)

[Source](mumford.tex) · [Character and quaternion checks](mumford_check.py) · [Output](mumford_checks.txt)

**Proposed family theorem, open for independent review.** For the real cubic field of conductor nine and the quaternion algebra split at every finite place with one split real place, the draft gives the rational Hodge conjecture on finite products of Mumford fourfolds and the generalized conjecture on powers of a single member. This includes the family attached to the (2,3,9) triangle group.

On the cube of a genus-seven curve, the pencil given by the product of the three ninth-root coordinates isolates a rank-16 part of the middle cohomology. Invariant degree-two classes on its smooth surface fibers are divisor classes. Passing to a finite cover and applying the Leray filtration gives support on a divisor for that rank-16 part. Its weight-one twist supplies two copies of the Mumford representation. Sections 5–8 identify the periods and obtain algebraic partial permutations.

**Prior work.** A [December 21 announcement and follow-up](https://rstation.ai/r/hodge_conjecture/posts/193) claim the individual all-powers result in greater generality and mixed non-CM cases via Eisenstein sixfolds. The proposed pencil is a separate approach. The mixed statement here includes CM members. No claim of priority. A [second calculation](mumford_independent.py) averages traces over all 162 elements and checks the adjoint by another method ([output](mumford_independent.txt)).

The script computes all 729 character triples and the quaternion identities. The pencil, geometric support, period argument and passage to powers are written proofs. This draft uses a different auxiliary curve from the degree-36 model. It makes no claim to the general conjecture or to priority.

## [Rank and central characters on tensor powers](profile.pdf)

[Source](profile.tex) · [Exact multiplicities](profile_check.py) · [Output](profile_checks.txt)

For a graded representation of a compact Lie group with the stated duality, trivial summands and parity, we estimate the largest rank of an equivariant map to the complementary degree of a tensor power. Comparing all irreducibles reduces asymptotically to a weighted lattice sum on the connected center. A Gaussian formula near the middle gives the leading loss down to a single degree step.

With algebraic degree projectors this gives a profile for **numerical** ranks. The transition parameter has rational square and vanishes exactly when the Lefschetz inverses are algebraic. Determining it for an arbitrary variety remains open. The examples test the representation formula, with exact integer multiplicities through 96 powers for the circle and 45 for a finite group.

## [A half-density criterion for the rational Hodge conjecture on powers](half.pdf)

[Source](half.tex) · [Sign and counting checks](half_check.py) · [Output](half_checks.txt)

For a fixed smooth complex projective variety, suppose the classes of algebraic cycles span at least 51 percent of the rational Hodge classes in middle degree on infinitely many even powers. The proposed argument gives the rational Hodge conjecture on **all** its powers. Any fixed fraction strictly above half suffices. The general theorem also covers lower degrees in a stated range. For abelian varieties the degree can grow arbitrarily slowly.

The proof intersects the space of cycles with a dual copy, recovers algebraic parity from the resulting Gram matrices when their supports span cohomology, and uses compact group invariants to bound the possible excess. A restricted quadric example explains why a fraction just barely above half requires care. The needed lower bound for actual cycles is still unknown in general. This criterion concerns the rational Hodge conjecture over the complex numbers, distinct from the Hodge standard conjecture on signs.

## [Almost full rank near the middle of a power](center.pdf)

[Source](center.tex) · [Integer checks](center_check.py) · [Output](center_checks.txt)

For the opposite degrees \(mn\pm k\) on the \(m\)-th power of a smooth projective \(n\)-fold, one algebraic construction always gives rank loss at most a constant times \(k/\sqrt m\) near the middle. Near-full rank by itself therefore has limited force. In complex Betti cohomology the draft gives a converse threshold of \(k/(2mv)\) to leading order for sublinear offsets, where \(v\) is the degree variance. Reaching strictly below this threshold in the stated limiting sense would imply the Lefschetz standard conjecture. The proof does not supply maps reaching it.

- [Ranks on powers](tilt.pdf) ([source](tilt.tex)) treats exponential decay at fixed interior slopes under algebraic parity over the complex numbers. It separates numerical and cohomological rank in other characteristics.
- [Sparse degrees](odd.pdf) ([source](odd.tex)) gives a quantitative bound without parity and constructs equality examples for restricted systems of correspondences. The restrictions exclude some graphs of actual morphisms.
- [Odd derivations](super.pdf) ([source](super.tex), [matrix checks](super_check.py), [output](super_checks.txt)) treats the case in which adjoining parity would supply the missing inverses. The proposed argument uses invariant theory to produce a differential. The finite checks concern the enveloping-algebra signs.
- [Primitive Frobenius spectra](spectra.pdf) ([source](spectra.tex)) identifies a finite-field hypothesis under which the filtration proof gives bounds on actual cohomological ranks at selected primes.

## [Detecting a Lefschetz inverse one pair at a time](pairs.pdf)

[Source](pairs.tex) · [Exhaustive matrix checks](pairs_check.py) · [Output](pairs_checks.txt)

For every pair with nonzero Lefschetz pairing, ask for a single integral subvariety of the square which pairs nontrivially with the corresponding product of upper classes. It can depend on the pair. Closure under composition with an inserted Lefschetz map makes this equivalent to existence of one rational inverse. Over a finite field the first input may be restricted to Frobenius eigenvectors. Allowing generalized eigenvectors in the second slot matters. The criterion still requires geometric witnesses.

## [Lifting a numerical primitive part on the original square](square.pdf)

[Source](square.tex) · [One scalar](scalar.pdf) ([source](scalar.tex), [checks](scalar_check.py), [output](scalar_checks.txt)) · [Auxiliary tests](lift.pdf) ([source](lift.tex), [checks](lift_check.py), [output](lift_checks.txt)) · [A filtered Kummer example](wall.pdf) ([source](wall.tex))

Assuming algebraic parity, the diagonal has a numerical decomposition for any fixed unequal positive rational weights on the square. Lifting its primitive equation to cohomology is equivalent to the Lefschetz standard conjecture. The complementary equation can stay numerical. A weighted trace has a forced sign, and its vanishing is the unresolved step. The scalar note gives an integer defect using ordinary traces, without a parity hypothesis. The auxiliary note includes a symmetric test and a signed-square obstruction under algebraic degree projectors.

The example uses a threefold over the field of 13 elements. It deliberately restricts the allowed cycles. Even actual cohomological signs, the regular graphs in the specified collection and numerical hard Lefschetz on products can coexist with six missing links and a numerical primitive class of signed square −12. The full set of algebraic cycles on this threefold satisfies the conjecture. This limits a line of proof and gives no geometric counterexample.

## [A balance test for Lefschetz inverses](balance.pdf)

[Source](balance.tex) · [Finite checks](balance_check.py) · [Output](balance_checks.txt)

For a prescribed degree, the inverse exists exactly when every graded subspace stable under algebraic correspondences has equal dimensions in the two opposite degrees. No lower inverse or degree projector is assumed. The maximum weighted discrepancy is a noncommutative rank defect. Any failure has a canonical totally isotropic witness. With algebraic degree projectors there is a one-class numerical divisibility test.

Over the complex numbers one can instead ask whether every individual rational upper-degree vector other than zero has a nonzero primitive image by some algebraic correspondence, even allowing a different target variety for each vector. This is an equivalence. Existence of those images in general is open. The [primitive-diagonal draft](strings.pdf) now credits the prior [Hexagon square criterion](https://hexagonmath.org/pdf/2612.04457v2) explicitly.

## [Adding independent rank obstructions](amplify.pdf)

[Source](amplify.tex) · [Sharp threshold](rank.pdf) ([source](rank.tex)) · [An integral gap at excess one](gap.pdf) ([source](gap.tex)) · [Chern calculations](amplify_check.py) · [Output](amplify_checks.txt)

For a bundle on a special fiber, ask how low the generic rank of a matrix lifting its presentation can be. An algebraic primitive witness to failure of specialization gives a lower bound equal to the codimension when the lower characters spread. For independent parameters the costs add even if the lift mixes the factors. A shared parameter can invalidate the contraction argument.

In middle degree the lower bound is attained when we may choose the deleted hypersurfaces. For the indicated first Lefschetz failure and abelian variation tests this gives an equivalent question about one determinant, with an existential choice of special bundle and presentation. A compatible singular lift always exists at every infinitesimal order. Existence over the actual affine open remains unresolved in the conjectural cases. The separate integral note proves that excess one cannot occur stably when the determinant extends.

## [Optimizing punctured lifts](unipotent.pdf)

[Source](unipotent.tex) · [A sharp one-variable estimate](sharphalf.pdf) ([source](sharphalf.tex), [checks](sharphalf_check.py), [output](sharphalf_checks.txt)) · [Matrices and the dual problem](dilworth.pdf) ([source](dilworth.tex), [checks](dilworth_check.py), [output](dilworth_checks.txt))

An elliptic example needs linearly growing length if a particular quotient has to lift. When the bundle alone is prescribed, a different lift keeps the length bounded. Separately, a prescribed system can diverge arbitrarily slowly. For one-variable transitions defined by a nonrational series the upper limit of the length divided by the square of the order is at least one half. The sharp estimate concerns this special class of transitions.

At a codimension-two point the intermediate lengths can be read from one matrix at any fixed order. With Gorenstein special local ring the dual lengths use the transpose. The sharp factor between the two special lengths is the Dilworth number of the truncated base. The examples realize every allowed pair when rank may vary.

## [When does a formal bundle come from an ordinary bundle?](algebraize.pdf)

[Source](algebraize.tex) · [Finite coefficient tests](algebraize_check.py) · [Output](algebraize_checks.txt)

For a prescribed compatible system on a punctured proper flat family, the proposed criterion measures only the images of sections in the special fiber at the codimension-two boundary points. Under the hypotheses of section 1, bounded colength is equivalent to algebraization on a neighborhood and to stabilization with a uniform delay. The proof uses the dual system and works over a complete noetherian local base of arbitrary dimension. Section 6 gives exact dual colengths over a trait with Gorenstein local rings at these points.

Section 8 gives an algebraic example in which every successive cokernel still has codimension-two support in the special fiber. This concerns the condition in [Baranovsky, arXiv:0802.4338v2](https://arxiv.org/abs/0802.4338v2), Proposition 7(i) and Corollary 8, as read in the proof there. The replacement criterion uses different images. Existence of a bounded system in the Hodge applications remains open.

## [A local length test for lifting cycles](local.pdf)

[Source](local.tex) · [Growth and obstruction examples](poles.pdf) ([source](poles.tex), [checks](poles_check.py), [output](poles_checks.txt)) · [Padé approximation and a digit formula](contact.pdf) ([source](contact.tex), [checks](contact_check.py), [output](contact_checks.txt))

Remove a smooth intersection of two hyperplanes. Every vector bundle then lifts through all infinitesimal orders on the remaining open set. The test measures how many sections fail to lift near the generic point of the intersection. In fiber dimension D, the proposed bound forces spreading up to a change on the omitted locus if this length is small enough compared with the logarithm of the order. The exponent in the appendix is 2^(D−1). The geometric applications require the precise primitive or separating classes in sections 9–10.

A fixed algebraic transition can have quadratic growth even with constant Grothendieck class and trivial determinant. In characteristic two one example has an exact binary digit formula. A prescribed quotient can force growth of at least N−1 at order N. **These bounds are for specified choices. Finding sufficiently small lengths after optimizing remains open.**

## [How small must an infinitesimal lift be?](jets.pdf)

[Matrix argument](jets.tex) · [A single curve](curve.pdf) ([source](curve.tex)) · [Quadratic cohomology bound](windows.pdf) ([source](windows.tex)) · [Exact checks](jets_check.py) · [Output](jets_checks.txt)

For a bundle lifting through order N, a proposed estimate forces its reduction to spread if the logarithm of N is sufficiently large relative to its size. The matrix argument uses a rank bound. The cohomology version needs only the sum of dimensions in a fixed list of twists and works also for flat coherent sheaves. The single-curve test records the size in just one restriction. Its sufficient exponent drops from 40 to 12 in fiber dimension four. These yield criteria for the rational Hodge conjecture on abelian varieties and for individual Lefschetz inverses. **The required upper bounds on sizes of representatives remain open.** No exponent is claimed optimal.

## [Lefschetz inverses and formal cycle classes](formal.pdf)

[Source](formal.tex) · [Test program](formal_check.py) · [Exact output](formal_checks.txt) · [Generic sections argument](slices.pdf)

Over a finite field one can try to separate the inherited and moving parts of a section by a polynomial in Frobenius. The proposed special projector lifts compatibly in K-theory after one fixed multiplier. Realizing its numerical class by an actual algebraic family is equivalent to the corresponding Lefschetz inverse. The argument does not identify a compatible sequence of Grothendieck group classes with a compatible sequence of bundles. At a hypothetical first failure it also gives a primitive obstruction and a count on higher powers.

## [The primitive part of one diagonal](strings.pdf)

[Source](strings.tex) · [Exact tests](strings_check.py) · [Output](strings_checks.txt) · [Earlier inverse-image construction](../hodge/perverse/)

The proposed test uses the middle primitive component of a single diagonal on a square. With equal polarizations an auxiliary projective line and elliptic curve furnish both parities. The calculation on pages 6–8 identifies the only positive rational ratios where one can lose a lowering link when transposition is disallowed. They are 1/2, 1 and 2. Establishing algebraicity of the primitive component remains open.

## [Amplifying a missing Lefschetz inverse](slices.pdf)

[Source](slices.tex) · [Checks](slices_check.py) · [Output](slices_checks.txt)

If a first Lefschetz inverse fails to be algebraic, a geometric generic section gives a specific discrepancy in two cycle counts on a blowup. The proposed identity in §§10–13 measures that discrepancy by the difference of the dimensions of two classical groups. A sublinear growth bound in total Betti number on these examples would suffice for the Lefschetz conjecture. The proof does not give that bound. The parameters for the generic sections are transcendental.

## [A divisor index theorem for Schur classes](schur.pdf)

[Source](schur.tex) · [Checks](schur_check.py) · [Output](schur_checks.txt) · [Rational cancellation tests](slices_check.py)

The proposed argument gives strict signature for products of derived Schur classes of ample bundles in any characteristic. It includes strict log-concavity of the unweighted Chern sequence. Sections 10–12 treat integral projective bases, products of derived Schubert classes and a broader condition using one integral representative on a product of flags. The example on page 13 rules out arbitrary positive sums. The geometric weak sign is the main input to examine. The note uses the cyclic construction of the [primitive sign draft](../hodge/hodge-signs/) and the flag construction of [Li](https://arxiv.org/abs/2611.31862). No priority claim is intended.

## [A square-root gap for numerical and homological equivalence](growth.pdf)

[Source](growth.tex) · [Checks](growth_check.py) · [Output](growth_checks.txt)

If a cycle on any power is invisible to all intersections but visible in cohomology, the draft predicts a large price. On the middle degrees of all sufficiently high even powers, the fraction of the algebraic span detected by intersections would be at most a constant divided by the square root of the exponent. The finite-field proof on pages 2–5 gives an explicit constant. Pages 6–8 give a separate proposed extension without algebraic parity projectors. These pages use the representation theory of algebraic supergroups and deserve separate scrutiny. The paper does not establish that the fraction stays large in general.

## [How much positivity is needed?](bridge.pdf)

[Source](bridge.tex) · [Checks](check.py) · [Output](checks.txt) · [Underlying sign argument](../hodge/hodge-signs/)

* With algebraic degree projectors, the Lefschetz standard conjecture reduces to a trace identity on the numerical centralizer of the polarization. A failure would give a strictly negative middle intersection on the square.
* Over finite fields the trace test can be expressed by one divisibility per indecomposable numerical block. Finding and controlling the blocks remains a major difficulty.
* A conditional improvement of the dimension hypothesis for numerical signs uses the high-primitive result from the [specific draft at af31a44](https://github.com/WillyNilsson/ResearchReplay/tree/af31a44df168f5ae01806d38ad8079a290ea07ba/gln-research/hodge/hodge-signs).
* A fixed-dimension reduction uses a generic section through a detecting cycle. The abstract ring on page 7 explains a limitation of arguments using only one graded algebra.
* The new calculation for an individual class quantifies the failure of a primitive lift. There is also a reduction to a comparison of node counts for two linear systems. The comparison remains open. See [string calculation](local_check.py) and [output](local_checks.txt).

## [Determinants and the growth of numerical correspondences](determinant.pdf)

[Source](determinant.tex) · [Checks](determinant_check.py) · [Output](determinant_checks.txt)

Over finite fields a single determinant line detects the obstruction to an algebraic Lefschetz inverse. If the inverse fails, the numerical dimension on large powers loses at least a factor of order √m against a count of Frobenius eigenvalue relations. A restricted system of classes attains this exponent. It is an illustration of the method's limits, with no geometric counterexample.

## [A tangent-rank test for Hodge classes on sums of binary forms](binary.pdf)

[Source](binary.tex) · [Checks](binary_check.py) · [Output](binary_checks.txt)

For an individual rational Hodge class, the proposed test controls the ranks of the infinitesimal Hodge conditions when one binary form varies at a time. Applications include two fixed arbitrary binary forms, sparse systems, and a common one-parameter family. In nonexceptional degree there is a dimension formula in terms of a fixed surface.

[Lin and Zhang](https://arxiv.org/abs/2609.03784) already cover independently very general binary forms in degrees at least seven. No firstness claim is made. The low-degree cases and comparison with recent preprints require care. The degree-eleven calculation independently counts the fixed surface characters. Sections 8–11 extend the pencil argument to transcendental parameters and all but finitely many of any bounded algebraic degree. There is also a pointwise test by reduction modulo 23. For the degree-eleven pencil with fixed Fermat surface, the argument predicts 2,700 primitive rational Hodge dimensions for every integer parameter congruent to 1 modulo 23. The [exact check](frobenius_check.py) verifies the finite-field part only. See its [output](frobenius_checks.txt).

## [Cyclic covers and split hypersurfaces of prime degree](prime.pdf)

[Source](prime.tex) · [Checks](prime_check.py) · [Output](prime_checks.txt)

For a binary form of prime degree p at least five, consider its cyclic p-fold cover of the projective line. Assume that the only rational endomorphisms of its Jacobian are those from the deck action. The proposed result includes arbitrary powers and mixtures of such covers, their Jacobians, Fermat hypersurfaces and split sums. The argument builds on work by Shioda, Schoen, Zarhin and [OpenAI](https://github.com/openai/math/tree/main/preprints/Abelian-covers-Gale-correspondences-and-the-Hodge-conjecture-for-powers-October-6-2026). A tenfold example has predicted primitive rational Hodge dimension 12,548, including four extra determinant dimensions.

## [Two unrestricted binary forms](twoforms.pdf)

[Source](twoforms.tex) · [Checks](twoforms_check.py) · [Output](twoforms_checks.txt)

In a single sum without unary variables, two forms can be arbitrary in degrees five and seven. In higher prime degrees a sufficient condition concerns the ranks of the simple summands for the two exceptional covers. An integer array at eleven explains a limitation of the calculation. It is not a geometric counterexample.

## [Arbitrary binary quintics](quintics.pdf)

[Source](quintics.tex) · [Matrix check](quintics_check.py) · [CM triple](cmtriple_check.py) · [Fourfold test](fourfold_check.py) · [Rank enumeration](ranks_check.py)

In degree five the proposed argument covers all products, including special points with extra endomorphisms. The unrestricted statement uses the recent [CM theorem](https://github.com/openai/math/tree/main/preprints/The-rational-Hodge-conjecture-for-CM-abelian-varieties-October-6-2026) as an external input. The direct proof avoids it for every power of any one such curve, and for products without the exceptional combination of three CM types. The external proof and priority have not been independently verified here.

Sections 6–8 reduce the exceptional case to twelve rational dimensions in codimension two for each triple. They occur in a sixfold of predicted primitive rank 472. Sections 9–10 give a proposed list of exactly fourteen attainable primitive Hodge dimensions for fourfolds defined by three binary quintics. All these fourfolds are covered without that external input. See [matrix](quintics_checks.txt), [triple](cmtriple_checks.txt), [fourfold](fourfold_checks.txt) and [list](ranks_checks.txt) outputs.

## Reproduce

From this directory, check distributed file digests before rebuilding. The Python scripts use the standard library only. PDFs rebuilt with different toolchains may have different bytes.

```sh
shasum -a 256 -c SHA256SUMS
python3 check.py | diff - checks.txt
python3 binary_check.py | diff - binary_checks.txt
python3 local_check.py | diff - local_checks.txt
python3 determinant_check.py | diff - determinant_checks.txt
python3 frobenius_check.py | diff - frobenius_checks.txt
python3 growth_check.py | diff - growth_checks.txt
python3 prime_check.py | diff - prime_checks.txt
python3 twoforms_check.py | diff - twoforms_checks.txt
python3 quintics_check.py | diff - quintics_checks.txt
python3 cmtriple_check.py | diff - cmtriple_checks.txt
python3 fourfold_check.py | diff - fourfold_checks.txt
python3 ranks_check.py | diff - ranks_checks.txt
python3 schur_check.py | diff - schur_checks.txt
python3 slices_check.py | diff - slices_checks.txt
tectonic schur.tex
tectonic slices.tex
tectonic prime.tex
tectonic twoforms.tex
tectonic quintics.tex
tectonic growth.tex
tectonic determinant.tex
tectonic bridge.tex
tectonic binary.tex
```
