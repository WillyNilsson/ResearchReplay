# Realization and rigidity

**Willy Nilsson** · Research drafts with substantial AI assistance from ChatGPT and Codex · January 2027

These are separate investigations. Each draft states its hypotheses and identifies the earlier results it uses. Finite tests cover specific algebraic steps. The arguments remain open to independent review. There is no claim of priority or formal verification.

### [Hankel determinants and finite monodromy for four elliptic weights](hankel/)

A determinant of local derivatives yields a proposed exact count for every finite period order on tori with labelled half-periods. The projective count depends only on the total triangular weight and the spectral genus. The paper also treats moving elliptic KdV poles and a subtle complex specialization in the monodromy test.

[PDF](hankel/FourWeights.pdf) · [Theorem guide and exact checks](hankel/README.md)

### [Counting ordinary multiple values of the elliptic Wronskian](multiples/)

The proposed generic count of configurations with exactly $m$ transverse equations approaches $2^{m(m-1)}/m!$ with exponentially small relative error. A third-order calculation distinguishes extra branches sharing the same limiting value. The proof uses the inverse problem below.

[PDF](multiples/Ordinary.pdf) · [Derivation and numerical test](multiples/README.md)

### [The inverse problem for apparent pairs](apparent/)

A quadratic Wronskian gives a geometric proof of Chen–Kuo–Lin uniqueness for a single apparent pair. With two pairs the draft identifies a sharp cutoff for finite period orders. With $m\ge3$ pairs it constructs $m$ different equations with the same positions and period data, on every torus.

[PDF](apparent/InverseData.pdf) · [Proof and checks](apparent/README.md)

### [Many unitary Lamé equations on one explicit torus](lame/)

For every integer $n\ge2$, take the nome $163i/(200n(n+1))$. A proposed proof gives at least $1+\lceil n/2\rceil$ distinct unitary accessory parameters there, the lower inequality in Chou, Wang and Wu's Conjecture 1.4. The proof combines a degree argument, horizontal trace estimates and rational interval computations. The general upper bound remains open.

[PDF](lame/Unitary.pdf) · [Proof and certificates](lame/README.md)

### [How many spectral points does a network cost?](diamonds/)

The depth $k$ diamond has optimum $\sqrt{k+1}$ with a single point and $k+1$ with $2^k$ points. An exact finite game gives sharp support scales for fixed fractions and a repeated transition profile near full value. General recursive cycles give rate-distortion laws on weighted paths.

[PDF](diamonds/Diamonds.pdf) · [Source and checks](diamonds/README.md)

### [Elliptic periods and inverse Heun branches](branches/)

One divergent high-energy period determines the full period map up to rescaling and translation of energy. A second paper gives joint differential independence of distinct inverse branches over gamma functions of algebraic arguments, including different sheets over the same multiplier. It treats mixed derivatives under explicit rank conditions.

[One-period rigidity](branches/jumps.pdf) · [Branch independence](branches/branches.pdf) · [Sources and checks](branches/README.md)

### [Cyclic interpolation and local cobordism coefficients](interpolation/)

An integral approach to Annala's Conjecture 1.1 for all Noetherian local rings, including mixed characteristic. Cyclically permuted tuples specialize to jets. The resulting quotient gives divisibility at every prime for smooth classes in the additive theory. Combined with [smooth generation](derived/), this is a proposed proof for both universal precobordism and cobordism.

[PDF](interpolation/Interpolation.pdf) · [Proof guide, source and checks](interpolation/README.md)

### [Smooth generation by derived blow-ups](derived/)

General cuts on a derived blow-up reduce the nonsmooth locus on closed fibers. An exceptional self-intersection recovers the original class integrally. This gives smooth generators over Noetherian semilocal bases with smooth projective target, and over fields for smooth quasiprojective targets. Together with the jet calculation it gives the coefficient comparison over every field in both derived theories.

[PDF](derived/derived.pdf) · [Sources and checks](derived/README.md)

### [Jet spaces and integral coefficients of smooth cobordism](jets/)

The characteristic-prime calculation uses an action on jets of length $p$, its degeneration to additive translation and an intersection supported on the zero section. It yields an integral comparison for the smooth cycle presentation over fields. The passage to derived generators requires a separate argument.

[PDF](jets/jets.pdf) · [Sources and checks](jets/README.md)

### [Local coefficients of derived algebraic cobordism](local/)

A degree-by-degree reduction from equicharacteristic regular local rings to finitely generated fields after inverting the characteristic exponent. The cyclic-cover draft supplies the field calculation. A separate integral argument assumes three explicit forms of projective resolution and factorization over the prime field.

[PDF](local/Local.pdf) · [Source and dependencies](local/README.md)

### [Cyclic covers, cobordism coefficients and middle pairings](cyclic/)

A tame cyclic argument gives a comparison with the Lazard ring in every degree over fields after inverting the characteristic exponent. An independent double-point argument works at two in all characteristics. Combined with specialization, it gives Witt classes away from the characteristic and fixed determinant formulas for middle cohomology in every even dimension.

[PDF](cyclic/cyclic.pdf) · [Sources and checks](cyclic/README.md)

### [Corank-two fibers of generic projections](corank/)

The singularity after a length-three modification is transversely the cone over the Grassmannian of two-planes in five-space. Two explicit sequences of smooth blow-ups give a common model, extending the integral marked cycle range through dimension nine.

[PDF](corank/corank.pdf) · [Sources and checks](corank/README.md)

### [Curvilinear projections and coefficients of algebraic cobordism](cobordism/)

A presentation by smooth marked cycles gives integral Chern evaluations. Simultaneous smooth blow-ups of a projection and its target yield factorial bounds, Lazard coefficient comparisons through degree seven and prime-local improvements. The preceding middle pairing argument then extends to sixfolds.

[PDF](cobordism/cobordism.pdf) · [Sources and checks](cobordism/README.md)

### [Middle pairings in positive characteristic](discriminants/)

Two isotropic reductions across a double crossing give additivity of a Witt and determinant defect. Projecting into codimension one yields the formulas for surfaces and fourfolds and a common marked rational algebra on the generalized Tate part of a surface. This verifies the cubic comparison for surface centers.

[PDF](discriminants/discriminants.pdf) · [Sources and checks](discriminants/README.md)

### [Degree, Galois groups and feasibility of cubical geodesics](geodesics/)

The proposed sharp breakpoint degree at $m$ transitions is $2^m m!$, attained in examples with full symmetric group. A four-cycle shows how interior unit lengths can lower the degree. A second paper gives a criterion for Ardila–Owen–Sullivant Problem 8.2 and a characterization by balanced words in width two without cuts.

[Degree PDF](geodesics/GeodesicDegree.pdf) · [Feasibility PDF](geodesics/Feasibility.pdf) · [Sources and root certificates](geodesics/README.md)

### [Hadamard limits of CAT(0) cube complexes](cubes/)

An explicit analytic metric realizes a finite cubing in an asymptotic cone with uniform error control. The argument gives a convex program for distances, vanishing of the Izeki–Nayatani invariant and equality of Wang and scalar spectral gaps. A separate application gives tensor prices using the hyperbolic paper.

[PDF](cubes/Cubical.pdf) · [Source and checks](cubes/README.md)

### [A cubic intersection criterion for Kottwitz cohomology](cubic/)

A proposed equivalence between a normalized Kottwitz comparison and simultaneous rationality of individual cubic forms, up to similarity, on the generalized Tate part of selected rational varieties of Picard number two. The arithmetic comparison and the rationality of these forms remain conjectural.

[PDF](cubic/cubic.pdf) · [LaTeX](cubic/cubic.tex) · [Sources and checks](cubic/README.md)

### [Tensor spectral prices in all real hyperbolic dimensions](hyperbolic/)

A simultaneous permutation argument for several gluing sets gives prices over every field on real hyperbolic spaces and their finite Euclidean products. A second draft shows why approximation by products of trees of Euclidean pieces cannot give this result, even in a small ball of hyperbolic three-space.

[Hyperbolic PDF](hyperbolic/Hyperbolic.pdf) · [Obstruction PDF](hyperbolic/Hypersurfaces.pdf) · [Sources and checks](hyperbolic/README.md)

### [Monodromy and lines on self-associated intersections of diagonal quadrics](gale/)

The Gale involution splits the full sign character into two pieces whose ranks differ by $2^g$. A family of lines realizes the smaller piece in dimension $g-2$. The simultaneous monodromy calculation gives a proposed proof of the generalized Hodge conjecture for a very general member and of the rational Hodge conjecture for all its powers in odd dimension. The even-dimensional power question reduces to determinant classes.

[PDF](gale/Gale.pdf) · [LaTeX](gale/Gale.tex) · [Sources and checks](gale/README.md)

### [Differential independence of gamma functions](gamma/)

A rank formula over the full field of one-periodic meromorphic functions with the argument variable adjoined. This addresses the algebraic case of Di Vizio and Pellarin’s Question D and extends to arguments from first-order differential equations under a joint transcendence-degree hypothesis. The proof uses finite Laplace integrals and specialization on a compact curve.

[PDF](gamma/gamma.pdf) · [LaTeX](gamma/gamma.tex) · [Sources and checks](gamma/README.md)

### [Confluent Heun equations and two-harmonic Hill operators](hill/)

The second exponential scale of critical trace values determines what happens when the usual leading term vanishes. The two applications concern continuation of confluent accessory parameters and growth of individual spectral projections, including a sharp threshold for their angle averages.

[Confluent PDF](hill/confluent.pdf) · [Hill PDF](hill/hill.pdf) · [Sources and checks](hill/README.md)

### [Which permutation groups occur in the inverse Floquet problem?](signs/)

A classification for complex and real periodic Schrödinger potentials. In the complex case any joint sign rule invariant under cyclic shifts and reversal occurs. In the real case just three types remain. The paper also gives the least spectral genus needed to realize each group and the extremizers for a fixed number of orbits.

[PDF](signs/Signs.pdf) · [LaTeX](signs/Signs.tex) · [Sources and checks](signs/README.md)

### [Tensor spectral prices on every CAT(0) plane](planes/)

Every finite subset of a complete CAT(0) space homeomorphic to the plane can be approximated arbitrarily closely by a chain of Euclidean planes glued along convex sets. The companion gluing theorem then gives compatible tensor prices on the whole space, including the full hyperbolic plane at all scales.

[PDF](planes/Planes.pdf) · [LaTeX](planes/Planes.tex) · [Sources and checks](planes/README.md)

### [Heun accessory parameters and inverse Floquet groups](continuation/)

Two approaches to following the energies over closed loops of the Floquet exponent. The first uses high-energy transpositions and a square obstruction for Heun’s equation. The second computes all permutation constraints from a differential on a curve when the odd branch data are finite. Examples include an alternating group and a constraint linking the signs on two different orbits.

[Heun PDF](continuation/sheets.pdf) · [Inverse Floquet PDF](continuation/Inverse.pdf) · [Sources and checks](continuation/README.md)

### [A walk sum and an antiperiodic Hill gap](walks/)

A proposed exact answer to Djakov and Mityagin’s Question 6. The walk sum is too small for the suggested lower bound. A change of variables in the differential equation nevertheless gives the spectral conclusion, along with the size of the gap and the two projection norms.

[PDF](walks/walks.pdf) · [LaTeX](walks/walks.tex) · [Sources and checks](walks/README.md)

### [Kottwitz realizations and the finite objects in numerical motives](realizations/)

A conditional approach to Scholze’s Conjecture 9.5 separates the standard conjectures from the obstruction on finite tensor subcategories. A weaker version uses a tensor section and need not preserve all actual cycle classes. Separate results concern simultaneous descent and the role of the real places.

[PDF](realizations/kottwitz.pdf) · [LaTeX](realizations/kottwitz.tex) · [Hypotheses and checks](realizations/README.md)

### [Finite spines, treewidth two and a six-site separation](gluing/)

The gluing draft gives a spectral test on every supply graph of treewidth at most two. The companion construction shows why testing products of trees can miss an obstruction on just six sites. The latter geometric separation is elementary.

[Gluing PDF](gluing/Gluing.pdf) · [Six-site PDF](gluing/Trees.pdf) · [Sources and checks](gluing/README.md)

### [Four sheets and a sharp dimension bound for Hodge realizations](dimensions/)

In every dimension at least two, a dominant rational map from a product to the proposed variety must factor through one projection. The construction also has covering gonality four. An exact degree formula measures how many factors of the critical dimension are needed to realize a specified Hodge structure.

[PDF](dimensions/Dimensions.pdf) · [LaTeX](dimensions/Dimensions.tex) · [Sources and checks](dimensions/README.md)

### [Energy rigidity for two elliptic periods](periods/)

A formal change of variable matching two independent Riccati periods on commensurable tori is a translation in squared energy, subject to the residue hypothesis. A separate analytic theorem recovers the marked period ratio from a germ of the ordered trace curve. This leaves the classification of isospectral potentials open.

[PDF](periods/rigidity.pdf) · [Proof in Markdown](periods/rigidity.md) · [Scope and checks](periods/README.md)
