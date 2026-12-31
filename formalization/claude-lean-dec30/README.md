# Lean formalization batch

2026-12-31 12:42 UTC. Public manuscript snapshot [ResearchReplay](https://github.com/WillyNilsson/ResearchReplay/tree/d7c22445d57db57fa58c499195f844ad582f4f39), supplemented by local research drafts and the previous proof queue.

This is a local working record. Willy Nilsson’s research with substantial AI assistance from OpenAI Codex and Claude Opus 5.5.

**340 of 408 tasks have passed kernel replay.** 199 statements have also been compared with the relevant manuscript excerpts. A task may cover only one lemma. A replay does not settle geometric, probabilistic or analytic hypotheses left in the statement.

## Replayed modules

| Module | Manuscript excerpt | Scope of check |
|---|---|---|
| AdicBlocks | algebraize.tex L191–229 | Computes the image of truncation in the coefficient model, proves the stabilization threshold, failure of surjectivity and the exact binomial monomial count. The sheaf identification is a written argument. |
| AdicDelay | algebraize.tex L46–70, algebraize.tex L119–135 | For a tower of additive groups with the stated obstruction and generating-set conditions proves a uniform delay and surjectivity on stable images. Geometric realization and finiteness of the generating data remain external. |
| AdicDuality | algebraize.tex L167–210 | Finite vector-space duality for obstruction subspaces with the displayed dimension and annihilation hypotheses. The geometric local duality identification is an input. Fixed locally after repeated compiler diagnostics. |
| AdicFiltration | algebraize.tex L137–166 | Proves adic control and a quotient isomorphism for the abstract finite module filtration with the stated step, containment and surjection assumptions. Construction of the geometric filtration remains separate. |
| ArtinSchreierPole | defect.tex L613–623 | Proves a degree obstruction over every field to a rational mode g²+g=P of odd positive polynomial degree, including the displayed characteristic-two specialization. No geometric ramification calculation. |
| BalanceAdjoint | balance.tex L171–200 | Awaiting comparison with the manuscript. See the Lean statement. |
| BalanceComplement | balance.tex L34–55, balance.tex L101–114 | Graded submodule stability under sums and intersections, modularity, nonnegativity under the stated rank conditions and closure of maximizers. Realizing the allowed linear maps geometrically is additional. |
| BalanceDual | balance.tex L101–121 | Awaiting comparison with the manuscript. See the Lean statement. |
| BalanceInvariant | pairs.tex L94–123, balance.tex L57–74 | A stable-pair deficit criterion and membership of the identity for an ideal in a multiplicatively closed space of endomorphisms, with both ideal containments explicit. Translating algebraic correspondences to this linear model is separate. |
| BalanceLattice | balance.tex L101–121 | Unique least and greatest maximizer related by the order-reversing involution, plus invariance under stable order automorphisms. Uses the stated lattice, modularity and attainment assumptions. |
| BalanceSpectral | balance.tex L122–145 | Awaiting comparison with the manuscript. See the Lean statement. |
| BalanceTelescoping | balance.tex L146–170 | Awaiting comparison with the manuscript. See the Lean statement. |
| BeauvillePositive | beauville.tex L493–507 | Verifies the positive ray criterion for the four-variable system, existence, monotonicity and the exact first difference in s. The spectral limit is external. |
| BeauvilleSimple | beauville.tex L507–517 | Characterizes nonzero fixed vectors for a square-zero endomorphism with a rank-one perturbation. Proves proportionality and the scalar crossing criterion used for the entropy calculation. The description of the category and its series is separate. |
| BeauvilleWeights | beauville.tex L446–468 | Combinatorial weight monotonicity for block refinement and downward closure under the no-consecutive-zero and retained-single-edge hypotheses. The geometric path restrictions and filtration maps are not encoded. |
| BookSecondVariation | gln-research/applications/book-cone/BookCone.tex L127–158 | Kernel of a nonpositive symmetric bilinear form at two equality directions, followed by the strict signed contraction obstruction. The geometric identity expressing the Hessian pairing as that sum, and existence of a differentiable maximizer, are hypotheses. |
| BookShortening | gln-research/applications/single/Single.tex L64–81 | Expands a bilinear form at a contact point and proves a uniform quadratic lower bound from directional inequalities. Separately proves a compactness argument for choosing a uniform positive parameter. The geometric inputs for shortening are hypotheses. |
| BookTranslation | gln-research/applications/single/Single.tex L104–124 | Existence and uniqueness of the equal-distance translated spine point in real coordinates, with the old marks preserved. Relating the input inequalities to distances in a given book still uses the geometric argument. |
| BrauerOneRelation | defect.tex L609–636 | Proves a single mod-two relation and constructs coordinates for the image using the residue maps and kernel supplied by the conic argument. The geometric residue sequence and purity are inputs. |
| CartierIndependence | defect.tex L388–405 | Linear independence from the absence of fixed-coefficient relations, via a shortest relation for a semilinear operator. Identifying the fixed field in the geometric setting remains separate. |
| CentreConvolution | centre.tex L119–126, centre.tex L445–457, centre.tex L491–496 | Awaiting comparison with the manuscript. See the Lean statement. |
| CentreHalfTurn | centre.tex L478–495 | Awaiting comparison with the manuscript. See the Lean statement. |
| CentreLabels | centre.tex L386–399, centre.tex L418–421, centre.tex L491–496 | Awaiting comparison with the manuscript. See the Lean statement. |
| ChowFiltration | functor.tex L378–389 | Derives multiplicativity and independence of leading products from filtered moving and finite vanishing assumptions. Geometric moving is an input. |
| ConicCrossings | defect.tex L560–587 | Affine parametrization, two-branch intersection equation and exclusion of triple intersections in characteristic two given cube injectivity on differences. Odd-degree Frobenius fixed points give the injectivity. This leaves the global conic bundle and cycle argument to the text. |
| ConicDiscriminant | defect.tex L562–594 | Characteristic-two product expansion, affine chart and boundary equation with the nonzero product at a given label. The full geometric smoothness and cycle arguments remain in the paper. |
| ConicEuler | conics.tex L374–392 | Awaiting comparison with the manuscript. See the Lean statement. |
| ConicLattice | conics.tex L147–166, conics.tex L281–302 | Awaiting comparison with the manuscript. See the Lean statement. |
| ConicParity | conics.tex L126–164 | Awaiting comparison with the manuscript. See the Lean statement. |
| ConicPencil | conics.tex L366–378 | Awaiting comparison with the manuscript. See the Lean statement. |
| ContactDigit | contact.tex L90–145 | Awaiting comparison with the manuscript. See the Lean statement. |
| ContactJump | contact.tex L55–104 | Awaiting comparison with the manuscript. See the Lean statement. |
| ContactReduction | contact.tex L95–127 | Awaiting comparison with the manuscript. See the Lean statement. |
| CouplingCopy | banach-geometry/embeddings/source/graphgap.tex L112–148 | Proves uniform row and column sums and equivalence of the centered mixing inequality under rational duplication, with positive integer multiplicities. Approximating general couplings or constructing regular graphs is separate. |
| CrossBarycenter | gln-research/crossing/SharpCrossing.tex L142–165 | Derives the variance inequality and two-minimizer estimate for finite normalized weights under the comparison interpolation axiom. Existence of barycenters and application to spectral geometry are not asserted. |
| CrossDirectional | gln-research/crossing/SharpCrossing.tex L198–216 | Derives the directional square-root and side estimates in a real inner product space, then combines them using the stated symmetries and evaluation of the width. The geometric differential and width inputs are assumed. |
| CrossLayers | gln-research/crossing/Precision.tex L193–212 | Double finite telescoping and sparse-grid errors under entrywise geometric decay. Does not construct the approximants. |
| CurvedAlignment | banach-geometry/embeddings/source/curved.tex L74–114 | Finite return estimate bounding both the coefficient discrepancy and the squared displacement error from the scalar loss assumptions. Does not construct a uniformly convex norm. |
| CurvedModulus | banach-geometry/embeddings/source/curved.tex L581–613 | Derives the explicit power improvement with positive constant for real exponents by a weighted power mean. The finite alignment and test inequalities are assumed. No renorming construction is included. |
| CurvedPower | banach-geometry/embeddings/source/curved.tex L115–157 | Abstract telescope for a contractive endomorphism, a choice of iterate and an explicit uniform lower bound for displacement under contraction in an equivalent seminorm. The Banach-space renorming construction and its contractivity estimates are inputs. |
| CutDecomposition | gln-research/applications/cut-threshold/CutThreshold.tex L76–109 | All ten entries in a five-point distance table admit the stated linear decomposition. The dual cut/slack implications follow from the explicit hypotheses. This part does not identify which metric condition implies every slack or optimize a global threshold. |
| CycleChern | cycle.tex L340–365 | Awaiting comparison with the manuscript. See the Lean statement. |
| CycleCorrections | cycle.tex L158–187 | Awaiting comparison with the manuscript. See the Lean statement. |
| CycleCurvature | cycle.tex L268–282, cycle.tex L317–340 | Awaiting comparison with the manuscript. See the Lean statement. |
| CycleEdges | cycle.tex L57–74, cycle.tex L95–123 | Awaiting comparison with the manuscript. See the Lean statement. |
| CycleIsotropic | cycle.tex L142–159 | Awaiting comparison with the manuscript. See the Lean statement. |
| CycleParameters | cycle.tex L147–174 | Awaiting comparison with the manuscript. See the Lean statement. |
| CyclePlane | cycle.tex L125–135, cycle.tex L163–187 | Awaiting comparison with the manuscript. See the Lean statement. |
| CycleSupertrace | cycle.tex L230–245, cycle.tex L253–256 | Awaiting comparison with the manuscript. See the Lean statement. |
| DefectRanks | scalar.tex L86–107 | Weighted truncated rank identity and exact recovery of positive Jordan-string multiplicities from the full rank profile under the stated dimension and domination constraints. |
| DefectTrace | scalar.tex L42–99 | Proves cyclic trace, commutator and independence identities for solutions of the defect equations in a rational algebra. Existence of a geometric solution is separate. |
| DescentDimension | gln-research/hodge/descent/descent.tex L507–534 | Bounds the dimension left outside a pullback subspace by a codimension, assuming injectivity on the specified intersection, image containment and the dimension comparison. The monodromy and specialization inputs are external. |
| DualArtinRees | dilworth.tex L186–215 | Awaiting comparison with the manuscript. See the Lean statement. |
| DualGenericBound | dilworth.tex L212–240 | Awaiting comparison with the manuscript. See the Lean statement. |
| DualPartitions | dilworth.tex L215–280 | Awaiting comparison with the manuscript. See the Lean statement. |
| FiveBoundary | gln-research/applications/five-point/FivePoint.tex L83–129 | Exact real feasibility equivalence for crossing an edge, including endpoints, and the resulting one-edge distance estimate from the assumed squared distance comparisons. Remaining steps realizing a five-point configuration are separate. |
| FiveConcavity | gln-research/applications/odd-cycles/OddCycles.tex L147–170, gln-research/applications/five-point/FivePoint.tex L161–180 | Geometric mean concavity, concavity of the squared quantity and its square root, then the comparison along a common interval summed over finitely many pairs. Does not select the first boundary point. |
| FivePairStrict | gln-research/applications/five-point/FivePoint.tex L131–162, gln-research/applications/odd-cycles/OddCycles.tex L146–159 | Endpoint pair bounds for both signs under the ordered interior and cross-multiplied boundary constraint. Includes the square identity and boundary equality. No geometric realization. |
| FivefoldDyadic | exceptional_lines.tex L96–133, exceptional_lines.tex L368–394 | Awaiting comparison with the manuscript. See the Lean statement. |
| FivefoldInertia | exceptional_lines.tex L96–124, exceptional_lines.tex L307–326 | Awaiting comparison with the manuscript. See the Lean statement. |
| FivefoldJet | exceptional_lines.tex L437–461 | Awaiting comparison with the manuscript. See the Lean statement. |
| FivefoldPlanes | exceptional_lines.tex L96–142 | Awaiting comparison with the manuscript. See the Lean statement. |
| FivefoldWedge | exceptional_lines.tex L96–134, exceptional_lines.tex L290–305 | Awaiting comparison with the manuscript. See the Lean statement. |
| ForestHeavy | banach-geometry/embeddings/source/moduli.tex L133–185 | Bounds the two specified classes of heavy edges by three for an oriented finite bipartite forest. Accepts the parent orientation and maximizing neighbor selections. Does not construct the graphs or integrate in the threshold. |
| ForestMixed | banach-geometry/embeddings/source/moduli.tex L126–150, banach-geometry/embeddings/source/moduli.tex L176–198 | Mixed-edge sum bound from degree, square norm and logarithmic probability hypotheses. Assumes the probability estimate. |
| FreeIntegralPair | free.tex L441–446, free.tex L463–471 | Transfers the lattice membership criterion and equality of subgroups under a pairing-preserving isomorphism. The paired lattice descriptions and image factorizations are hypotheses. |
| FreeLatticeLift | free.tex L417–424, free.tex L463–471 | Proves iteration, reduction modulo p and additive-group surjectivity via either bounded cokernel exponent or an explicit Nakayama hypothesis. Translating the de Rham–Witt data to these assumptions remains external. |
| GowersDepth | banach-geometry/embeddings/source/gowers.tex L390–442 | Awaiting comparison with the manuscript. See the Lean statement. |
| GowersGap | banach-geometry/embeddings/source/gowers.tex L414–460 | Awaiting comparison with the manuscript. See the Lean statement. |
| GowersProfile | banach-geometry/embeddings/source/gowers.tex L239–276 | Awaiting comparison with the manuscript. See the Lean statement. |
| GraphFourthMoment | banach-geometry/embeddings/source/graphgap.tex L154–182 | Awaiting comparison with the manuscript. See the Lean statement. |
| GrowthRatios | growth.tex L126–162 | For every positive moment sequence with monotone successive ratios, the two stated volume bounds imply m(1−A(m+1)/A(m))≤14D. The geometry providing the volume bounds is a separate argument. |
| HalfDimension | half.tex L81–104, half.tex L297–302 | Linear and semilinear dimension comparison, nonzero intersection for a strict majority, and summing over complementary degrees. No algebraicity or analytic argument assumed proved. |
| HalfDimensionRatio | half.tex L249–282 | Awaiting comparison with the manuscript. See the Lean statement. |
| HalfGramSign | half.tex L85–127 | Graded sign cancellation, Gram positivity and kernel equivalence in orthonormal coordinates for arbitrary finite complex matrices. The Hodge group construction is external. |
| HalfInterpolation | half.tex L137–155 | Extracts one vector by finite separation of its coefficient from the others, with all power sums through degree size minus one in the given subspace. Includes a finite orbit. Existence of the separating functions in geometry is separate. |
| HalfMiddle | half.tex L313–332 | Awaiting comparison with the manuscript. See the Lean statement. |
| HalfQuadric | half.tex L334–350 | Awaiting comparison with the manuscript. See the Lean statement. |
| HalfSpan | half.tex L105–128 | Finite real adjoint Gram sum is positive on nonzero vectors and invertible under the span hypothesis. A commuting involution has the stated sign on nonzero eigenspaces of the twisted Gram sum. Algebraic realization of the span and adjoints is separate. |
| HalfTraceAtom | half.tex L186–204, half.tex L249–262 | Trace atom inequality for complex averages, lost mass and displacement after truncation, including the exponential estimates. Does not prove the Lie-group asymptotics. |
| HodgeCancellationStable | gln-research/hodge/hodge-signs/signs.tex L236–288 | Combines the positive rational pair construction, invertibility and continuity at zero. Produces exact positive cancellation at arbitrarily small permitted rational perturbations. Identifying the geometric columns still requires the written proof. |
| HodgeConeToEdges | gln-research/hodge/hodge-signs/signs.tex L224–261 | Constructs the positive rational coefficient pairs for exact cancellation with length at least three, a nonzero tail and a unit comparison. The cohomological realization remains external. |
| HodgeContraction | slices.tex L302–342 | These are characteristic-zero array identities for an involution, including the sign ambiguity and its removal for an action in which each element is a square. The geometric description of the group and its availability are separate. |
| HodgeCycleChoices | gln-research/hodge/hodge-signs/signs.tex L198–235 | A full proof of the two-assignment rule and the weighted sum over all injective choices for any single finite cycle without fixed points. It assumes the edge weights and the incidence pattern. The Chern expansion supplying them remains geometric. |
| HodgePositiveSolve | gln-research/hodge/hodge-signs/signs.tex L227–264 | Cramer's rule over the rationals preserves strict positivity for a perturbed two-variable linear system with nonzero determinant. The parameter can be chosen as 1/(pn+1) for any positive p. A second calculation verifies the determinant condition for the two correction columns. Identifying the geometric coefficients and obtaining the ample classes remain separate. |
| HodgeRationalTurn | gln-research/hodge/hodge-signs/signs.tex L227–264 | Exact cone cancellation for every positive rational c and h. A list of at least three rational pairs with a > 0 and \|b\| < h a multiplies to (−1, 0) under the quadratic multiplication law. The proof uses two sign crossings and an algebraic correction. The ample deformation and the geometric contradiction are separate. |
| HodgeStringSigns | bridge.tex L237–288 | Proves the finite convolution identity, the rational closed form, the value at zero and the strict corrected sign in every admissible positive position. The geometric decomposition is separate. |
| HodgeTraceCriterion | bridge.tex L46–74 | Full finite-dimensional annihilator equivalence under a nondegenerate pairing on degree zero, a perfect pairing across the two adjacent degrees and the signed adjoint identity. The trace calculation for commutators is separate. Realization, algebraic degree cuts and the passage to geometric correspondences still require the manuscript. |
| HodgeWedge | gln-research/hodge/hodge-signs/signs.tex L325–380 | The alternating tensor expansion and zero-pairing implication from a rational off-diagonal term and the scaled weak sign. The geometric high primitive sign is an input. |
| HyperellipticCut | threefolds.tex L170–197 | Awaiting comparison with the manuscript. See the Lean statement. |
| HyperellipticSections | threefolds.tex L240–275 | Awaiting comparison with the manuscript. See the Lean statement. |
| IncidenceExtreme | gln-research/hodge/higher-kernel/higher.tex L114–162, gln-research/hodge/higher-kernel/higher.tex L485–503 | Exact multiplicative orbit of 1 modulo pⁿ + 1 and both extremal walk values for every p ≥ 2 and n ≥ 1. Does not identify any group scheme or its pairing. |
| IncidenceGram | incidence.tex L413–452 | Gram radical, equality of rank and surjectivity, and the unique factorization through a common kernel. Construction of the geometric maps and verification of their hypotheses remain external. |
| IncidenceWalk | gln-research/hodge/higher-kernel/higher.tex L141–189 | For a permutation with a binary label complemented by the n-th iterate, the minimum and maximum of the n-window counts on each orbit add to n and differ by at least one. Uses no crystalline or geometric realization. |
| InfinitesimalTest | functor.tex L406–414, functor.tex L432–452 | Proves a uniform prime-power threshold from a finite nilradical generating family, then the torsion and high-power intersection test even for indexed families. The geometric reduction to this ring remains separate. |
| IsotropicReduction | free.tex L375–401 | Computes the reduction of a self-dual subspace by a coisotropic subspace, its annihilator and half-dimensional quotient. Assumes the pairing identities, the kernel of the quotient map and the geometric dimension data. |
| JLMixedCovariance | banach-geometry/embeddings/source/jl.tex L707–755 | Awaiting comparison with the manuscript. See the Lean statement. |
| JLProjection | banach-geometry/embeddings/source/jl.tex L757–783 | Awaiting comparison with the manuscript. See the Lean statement. |
| JetNilpotence | jets.tex L103–119 | Proves the iterated-squaring recurrence equivalence, sharp nilpotence threshold and ideal product step. Geometric realization or uniform effective bounds are separate. |
| LewisDissipation | banach-geometry/embeddings/source/lewis.tex L205–245 | Proves the sharp factor four inequality and entropy production identity for positive finite arrays satisfying symmetry and the differential equation. |
| LewisObstacle | banach-geometry/embeddings/source/lewis.tex L280–318 | Existence and uniqueness for the finite stochastic obstacle problem, bounds, complementarity and the stationary sum identity. The later weak-type estimate is separate. |
| LewisWeakBound | banach-geometry/embeddings/source/lewis.tex L266–319 | Sharp-in-the-stated-argument constant 9 from finite exceptional-edge mass bounds and the square estimate. Those input bounds and subsequent interpolation are separate. |
| LinkingFrobenius | defect.tex L316–328 | For a perfect additive pairing, derives the scaled contragredient formula before cancellation and its iterates. Does not construct a crystalline pairing or assume torsion-freeness. |
| MQAssembly | prior/distortion.tex L1476–1557 | Awaiting comparison with the manuscript. See the Lean statement. |
| MQBalance | prior/quantile.tex L156–205 | For finite chains the transformed masses and rates satisfy detailed balance and an exact list-weight identity, conditional on a positive solution of the resolvent and on positivity of the original rates. Does not construct that solution. |
| MQBudget | prior/distortion.tex L1476–1557 | Awaiting comparison with the manuscript. See the Lean statement. |
| MQChangeOfLaw | banach-geometry/embeddings/source/quantile.tex L155–204 | Combines the positive resolvent, detailed balance, exact finite jump-path change of law and energy bound. Assumes strictly positive endpoint weights. Taking limits and deriving the probabilistic penalty estimate are further steps. |
| MQComparisonInput | prior/distortion.tex L1483–1540 | Awaiting comparison with the manuscript. See the Lean statement. |
| MQConcat | prior/quantile.tex L156–168, prior/quantile.tex L204–238 | Exact mass of concatenated reversible lists with arbitrary middle list, including zero middle jumps and the exit-rate specialization. Does not prove the stopping-event partition. |
| MQCrossings | prior/distortion.tex L1692–1719, prior/distortion.tex L1767–1775 | Full crossing count for any ordered families of successive sets in a linear order, including the row counts and the resulting arity budget. The tree pruning and analytic estimates that use this count are separate. |
| MQCutWord | prior/profiles.tex L75–95, prior/slow.tex L133–154 | Cut lemma for any natural word with a termwise bound M, including the one-third estimate if 3M is below the total, and the sum identity after extracting a maximal letter. No analytic transfer estimates are assumed to follow automatically. |
| MQDeficitNorm | prior/curvature.tex L159–195 | Awaiting comparison with the manuscript. See the Lean statement. |
| MQDilation | prior/curvature.tex L114–143 | Awaiting comparison with the manuscript. See the Lean statement. |
| MQDisjointRates | prior/profiles.tex L114–131 | Awaiting comparison with the manuscript. See the Lean statement. |
| MQDyadicFar | prior/distortion.tex L1368–1476 | Awaiting comparison with the manuscript. See the Lean statement. |
| MQEnergy | prior/quantile.tex L174–205 | The unnormalized energy inequality for the exponential change of rates under detailed balance. It assumes the resolvent equation, with existence assigned separately. |
| MQEnergyBall | prior/ball.tex L92–147 | Awaiting comparison with the manuscript. See the Lean statement. |
| MQExpand | prior/threshold.tex L76–132 | Counts far pairs and derives a contradiction to a common threshold bound for families of unbounded radius. Assumes degree and ball control, a Poincaré inequality and the edge bound. |
| MQFeedback | prior/slow.tex L230–269 | Awaiting comparison with the manuscript. See the Lean statement. |
| MQFiniteTail | banach-geometry/embeddings/source/quantile.tex L236–262 | Layer-cake comparison for finite laws, absorption at the stated constants and clock survival. Requires the good-event tail inequality. Extension to countably many paths is separate. |
| MQHist | prior/distortion.tex L1439–1476 | Finite histogram grouping, the overlap estimate and a separating set. It uses the pointwise far-bin comparison and shifted overlap bounds as inputs. The analytic construction of the bins and translation-invariant families remains separate. |
| MQInduction | prior/sharp.tex L33–105 | Proves a uniform finite weighted two-cut bound, including the induction constant 3. Requires the splitting and retained-mass estimates for all endpoint weights and the path-diameter conditions. Deriving these estimates from the stopped process remains separate. |
| MQLift | prior/threshold.tex L186–265 | A finite sign averaging device, Bessel bound, tree lift and cotype pairing estimate. Final cotype bound takes a uniform family of lift estimates and the two norm bounds as hypotheses. |
| MQMask | prior/slow.tex L69–104 | Weighted incidence square bound for any finite bipartite mask with no repeated pair of columns in two rows. Operator consequences are separate. |
| MQMorTranscript | prior/distortion.tex L1494–1544 | Awaiting comparison with the manuscript. See the Lean statement. |
| MQNoSeparator | prior/ball.tex L59–86 | Awaiting comparison with the manuscript. See the Lean statement. |
| MQOccupation | prior/quantile.tex L106–154, prior/sharp.tex L41–57 | Occupation via detailed balance and excursion bound with the stated constants for finite expectations. The stochastic splitting, expected cost and leaf test are hypotheses. |
| MQPermutedHist | prior/distortion.tex L1401–1475, prior/distortion.tex L1510–1540 | Awaiting comparison with the manuscript. See the Lean statement. |
| MQProduct | prior/slow.tex L69–108 | Complete finite square bound by combining MQMask for every middle index, with nonnegative arrays and explicit square budgets. Application to actual operators is separate. |
| MQProfileNorm | prior/threshold.tex L132–205 | Distance profiles on separated finite metrics attain the pair norm and give the isometry formula. This covers the pair calculation only. |
| MQPrune | prior/distortion.tex L1666–1730 | Locally written after the model declined this task. Proves finite conditional Jensen and the explicit logarithmic loss on discarded paths, including zero mass, from the restricted moment inequality. Specific tree distributions, pruning probabilities and convex replacements remain separate. |
| MQReinsert | prior/profiles.tex L77–96 | Counts positive compositions and the lists produced by reinserting a specified maximum. Does not sum the resulting weighted series. |
| MQResolvent | banach-geometry/embeddings/source/quantile.tex L174–205 | Existence and uniqueness for every right-hand side on a nonempty finite state space, including nonsymmetric weights in [0,1], with nonnegative and strictly positive solutions for the corresponding data. This discharges the resolvent input to the unit-killing path argument. |
| MQSnowflake | prior/above-two.tex L92–113 | Awaiting comparison with the manuscript. See the Lean statement. |
| MQSpatialControl | prior/distortion.tex L1490–1523 | Awaiting comparison with the manuscript. See the Lean statement. |
| MQSphereBall | prior/ball.tex L161–180 | Awaiting comparison with the manuscript. See the Lean statement. |
| MQSupply | prior/slow.tex L198–228 | Explicit nonnegative finite matrix taking a to b with Euclidean norm at most one, including zero supply. This does not construct the ambient Banach-space test. |
| MQThresholdChoice | prior/distortion.tex L1408–1439, prior/distortion.tex L1483–1541 | Awaiting comparison with the manuscript. See the Lean statement. |
| MQTorus | prior/threshold.tex L44–77 | Establishes the translated finite-group cotype inequality via ternary offsets and subadditivity of squared distances. It does not construct the ambient Banach example or prove nonembeddability. |
| MQTree | prior/threshold.tex L133–225 | Sublevel mass, square-root estimates on the two branches and the final finite comparison with an error term. The construction of the tree and analytic errors are external. |
| MQWeights | prior/distortion.tex L1828–1884 | The finite normalized label-overlap estimate and the resulting L1 separation follow from the two lower bounds on normalizing masses and the two cross bounds. The choice of analytic labels giving these estimates remains a separate input. |
| MarkovClock | banach-geometry/embeddings/source/separation.tex L391–420 | Checks mass and energy normalization after the clock change, preservation of jump and killing weights and their conditional ratios, and the rate-cost bound. It does not construct the continuous-time process or justify stopping-time identities. |
| MarkovClockTail | banach-geometry/embeddings/source/separation.tex L413–428 | Ordered finite sum inequality for real exponents 1 < p ≤ 2 and nonnegative increments. Probabilistic tail estimates and the walk are separate. |
| MarkovCubic | banach-geometry/embeddings/source/separation.tex L1040–1078 | Quantitative cubic estimate with explicit factor 128/9 from the scale, error and positivity inequalities. Analytic inputs remain separate. |
| MarkovDyadic | banach-geometry/embeddings/source/separation.tex L982–1012 | Proves a deterministic adjacent-block inequality and the finite dyadic sum bound 30 from the displayed shift, replacement and monotonicity hypotheses. Establishing these hypotheses for the random order remains separate. |
| MarkovEnergy | banach-geometry/embeddings/source/separation.tex L232–250, banach-geometry/embeddings/source/separation.tex L303–313 | Finite summation-by-parts identity and exponential weighted cost inequality from the linear equations. The construction of the measure and integration over holding times remain outside. |
| MarkovLawComplete | banach-geometry/embeddings/source/separation.tex L232–250 | Combines the positive resolvent with the finite change of rates, balance, killing accessibility and the exact density identity for every finite list of states and holding times. Passing from those densities to a probability measure and the Banach-space conclusions remain external. |
| MarkovMiddle | banach-geometry/embeddings/source/separation.tex L283–318 | Existence and order of both first crossings in an arbitrary finite metric path, with middle diameter at least u/4 from diameter u and steps at most u/8. No probability assumptions. |
| MarkovPosterior | banach-geometry/embeddings/source/separation.tex L1020–1068 | Establishes the posterior Hellinger identity and inequality for finite refinements, weighted aggregation, the two-term scalar comparison and four-level dyadic telescope. It does not construct the filtered path law. |
| MarkovRankTests | banach-geometry/embeddings/source/separation.tex L1031–1062 | Proves monotonicity of the list rank, exclusion of two simultaneous nonexceptional witnesses and the product estimate for clipped tests. The probabilistic construction and bounds on exceptional mass are separate. |
| MarkovResolvent | banach-geometry/embeddings/source/separation.tex L232–250 | Establishes existence, uniqueness, positivity and a strict positivity criterion for the finite killed-walk linear system using accessibility on closed sets. The path expansion and change of probability law are further steps. |
| MarkovRetention | banach-geometry/embeddings/source/separation.tex L1002–1021 | Two deterministic inequalities from flags and witness fractions with explicit errors. The use of these inequalities on a random path remains external. |
| MarkovReversal | banach-geometry/embeddings/source/separation.tex L283–300 | Finite path reversal for normalized transition products and the corresponding killed paths under detailed balance and nonzero normalizers. This establishes the pathwise weight identity, without any stochastic existence assumptions. |
| MarkovSpectral | banach-geometry/embeddings/source/separation.tex L162–177 | Nonnegativity of the finite triangular polynomial on [−1,1] and the second moment bound from the stated spectral expansion. The expansion and the construction of the Banach space are separate. |
| MarkovTilt | banach-geometry/embeddings/source/separation.tex L232–251 | Exact transformed balance, exit rates and holding-time weights on all finite paths given a positive solution. Does not construct the solution or integrate the weights. |
| MassAcute | bound.tex L270–311 | Awaiting comparison with the manuscript. See the Lean statement. |
| MassBounded | bound.tex L205–224 | Awaiting comparison with the manuscript. See the Lean statement. |
| MassCone | mass.tex L315–321 | Awaiting comparison with the manuscript. See the Lean statement. |
| MassConeFactors | bound.tex L162–185 | Awaiting comparison with the manuscript. See the Lean statement. |
| MassNumerical | bound.tex L78–91, bound.tex L332–357 | Awaiting comparison with the manuscript. See the Lean statement. |
| MassPhaseReduction | bound.tex L242–269 | Awaiting comparison with the manuscript. See the Lean statement. |
| MassSchur | mass.tex L146–166, mass.tex L315–321 | Awaiting comparison with the manuscript. See the Lean statement. |
| MassSerre | bound.tex L129–160 | Awaiting comparison with the manuscript. See the Lean statement. |
| MassWeighted | bound.tex L78–104, bound.tex L313–336 | Awaiting comparison with the manuscript. See the Lean statement. |
| MixedTracePrefix | gln-research/hodge/mixed-traces/traces.tex L366–398 | Finds the exact minimum over all allowed ranks and prefix lengths for sorted integral arrays. The preceding determinant or trace estimates and realization of the minimizing array by geometric data are separate. |
| MumfordAveraging | mumford.tex L198–228, mumford.tex L277–326 | Awaiting comparison with the manuscript. See the Lean statement. |
| MumfordCharacterAxes | mumford.tex L742–777 | Awaiting comparison with the manuscript. See the Lean statement. |
| MumfordCubicNorm | mumford.tex L533–559 | Awaiting comparison with the manuscript. See the Lean statement. |
| MumfordExterior | mumford.tex L115–172, mumford.tex L229–273 | Exact admissible exterior-cube character selection and rank 16, plus exclusion using the meromorphic multiplicity table. The input curve and tables are supplied separately. |
| MumfordFixedSurface | mumford.tex L332–380 | Awaiting comparison with the manuscript. See the Lean statement. |
| MumfordMatching | mumford.tex L646–674, mumford.tex L695–724 | Awaiting comparison with the manuscript. See the Lean statement. |
| MumfordPeriodPair | mumford.tex L518–567 | Awaiting comparison with the manuscript. See the Lean statement. |
| MumfordPhase | mumford.tex L131–172 | Ninth-root phase translations are characterized by the two integer congruences, including permutation invariance and uniqueness and existence of a reduced normal form. Geometric realization on the cover is separate. |
| MumfordQuaternion | mumford.tex L527–559 | Derives the quaternion relations and proves independence of 1, i, k, ik in a nonzero algebra under the scalar and anticommutator hypotheses. Also isolates why a zero ring cannot work. Identifying the geometric algebra is a written step. |
| MumfordRankTransfer | mumford.tex L277–327, mumford.tex L383–426 | Awaiting comparison with the manuscript. See the Lean statement. |
| MumfordTwists | mumford.tex L493–554 | For the explicit two by two twists, proves all three traces and determinants, the cubic equation, and both nonzero discriminants in characteristic zero. The geometric monodromy interpretation remains separate. |
| MumfordWeightBox | mumford.tex L779–824 | Awaiting comparison with the manuscript. See the Lean statement. |
| NondualNorm | gln-research/hodge/nondual/nondual.tex L312–337 | Unit balancing, exclusion of a balanced solution of norm ±12, explicit norm identities and the divisibility test. Translating an isogeny to these data is geometric input. |
| NygaardKernel | free.tex L347–374 | Derives the kernel and quotient calculation from the Frobenius, Verschiebung, injectivity and saturation hypotheses on additive groups. It does not construct the de Rham–Witt complex or prove those geometric inputs. |
| OddCompression | odd.tex L142–181 | Awaiting comparison with the manuscript. See the Lean statement. |
| OddConjugation | odd.tex L224–242, odd.tex L271–290, super.tex L240–257 | Awaiting comparison with the manuscript. See the Lean statement. |
| OddCycleParity | gln-research/applications/odd-cycles/OddCycles.tex L74–104, gln-research/applications/odd-cycles/OddCycles.tex L128–147 | The weighted gain on an odd cycle of arbitrary size using the even-path alternating identity. The single-edge and touching bounds are explicit hypotheses. |
| OddDifferential | super.tex L216–241 | Awaiting comparison with the manuscript. See the Lean statement. |
| OddPowerSums | odd.tex L160–183 | Awaiting comparison with the manuscript. See the Lean statement. |
| OddStableImage | super.tex L239–265 | Awaiting comparison with the manuscript. See the Lean statement. |
| OrbitPrime | orbit.tex L409–417 | Awaiting comparison with the manuscript. See the Lean statement. |
| OrbitRay | orbit.tex L485–522 | Awaiting comparison with the manuscript. See the Lean statement. |
| OrbitStaircase | orbit.tex L453–472 | Awaiting comparison with the manuscript. See the Lean statement. |
| PairAveraging | pairs.tex L125–155 | Averages conjugates under a linear automorphism when the finite power commutes, keeping the fixed eigenvector and subspace membership. |
| PairBlock | pairs.tex L94–123 | Exact equivalence between a finite-dimensional dimension deficit of at least r and r dual vector pairs forming a missing identity block for a multiplication-closed linear space, using PairDefect. The realization by correspondences is separate. |
| PairDefect | pairs.tex L94–123 | Equivalence of a rank-deficit witness with a disjoint-subspace witness for every multiplicatively closed finite-dimensional matrix space. It does not construct geometric projectors. |
| PairDetection | pairs.tex L30–93 | Proves the full abstract criterion with a reverse family closed under insertion of the forward map. The witness may be taken from any spanning set. Geometry must supply the pairing and actual cycle witnesses. |
| PairEigen | pairs.tex L125–155 | Identity criterion tested on eigenvectors for a commuting operator under an eigenvector-existence hypothesis on invariant subspaces. No Frobenius geometry assumed proved. |
| PairLocal | pairs.tex L49–73 | Proves the full local-to-global identity lemma and its stronger image test in finite dimension over a field. Geometric realization as a correspondence space remains separate. |
| PairSeparation | pairs.tex L49–90 | Proves the pair test for identity in a finite-dimensional composition-closed operator subspace, including a normalized counter-witness in case of failure. No geometric witnesses constructed. |
| PerverseNormalize | gln-research/hodge/perverse/splitting.tex L224–252 | Proves a linear direct sum and uniqueness of the normalized correction and projector under invertibility of LE. The ring expansion and square-zero conjugation are exact. Existence of geometric splittings and the induction over perverse degrees still require separate arguments. |
| PoleIdempotent | poles.tex L62–83 | Verifies the formula with a commuting correction and explicit two-sided inverse in an arbitrary ring, plus commuting idempotent lifts by iteration when the defect is nilpotent. Formal series and algebraization are separate. |
| PrimaryInjective | defect.tex L307–323, defect.tex L371–383 | Derives injectivity on primary groups, surjectivity of one minus a locally nilpotent operator and fixed lifts from nilpotence on a kernel. The connection to crystalline cohomology is external. |
| PrimeRank | prime.tex L169–192 | Vanishing of opposite-free excess counts for odd p ≥ 5 under the divisibility, budget and weighted-residue conditions, and the balanced bound. No claim about deriving these conditions geometrically. |
| ProfileHadamard | banach-geometry/embeddings/source/profile.tex L188–224 | Awaiting comparison with the manuscript. See the Lean statement. |
| PunctureFlat | local.tex L136–157 | Kernel, image and reduction identities for a nilpotent operator in the specified truncated module model with the stated freeness and restriction data. Does not construct a geometric bundle. |
| PuncturePlateau | local.tex L131–151, poles.tex L150–165 | A run of length at least ceiling(N/(D+1)) exists when the sequence changes exactly D times. The geometric bound on D from lengths is a separate step. |
| PxRectangle | banach-geometry/embeddings/source/px.tex L173–237 | Awaiting comparison with the manuscript. See the Lean statement. |
| QBiasDecomposition | quantum-information/binary.tex L4442–4467 | Every finite unbiased distribution splits into a convex combination of unbiased laws on at most two labels. Includes reconstruction of expectations. Zero-weight components need no normalization. |
| QBinaryTV | quantum-information/binary.tex L566–624 | Single-crossing binomial likelihoods for every n and 0 < p < q < 1, an exact lower cumulative threshold attaining total variation, and its lower bound for any simulator satisfying the cumulative inequalities. The simulator-to-distribution reduction remains a separate proof. |
| QChannelTensorPower | quantum-information/channels.tex L249–296 | Removes a multiplicative constant by taking powers and approaching an endpoint. Also proves the decreasing-prefix estimates. The underlying channel inequalities supply the hypotheses. |
| QCompareMatching | quantum-information/comparison.tex L629–659, quantum-information/comparison.tex L722–765 | Constructs a feasible symmetric fractional packing with private weights, attaining the larger of maximum load and half total load. Also proves optimality. |
| QDecoderOpt | quantum-information/binary.tex L3977–4019, quantum-information/binary.tex L4510–4530 | The real two-variable decoder optimum, including both branches, ties and attainment for 0 ≤ c < 1 and 0 ≤ h ≤ 1. Symmetrizing the quantum measurement is a separate step. |
| QErasure | quantum-information/binary.tex L3186–3214, quantum-information/binary.tex L3244–3258, quantum-information/binary.tex L3294–3333 | The sharp scalar flag feasibility threshold for positive parameters, the midpoint converse and comparison with two other thresholds. Passing to the full operator-valued erasure channel still uses the compression argument. |
| QFourClassical | quantum-information/binary.tex L4817–4885 | All finite classical channels with three inputs. Monotonicity of the sum of column minima, attained optimal decoding probability (3−μ)/6, and the obstruction for a whole family with strictly decreasing μ. Existence of the proposed continuous path is separate. |
| QGameComponent | quantum-information/binary.tex L4477–4544 | For any finite pair of source distributions of total mass one, bounds the weighted two-label law by an actual legal source play at the specified overlap. It uses the two-label support, maximal prior and prescribed overlap relation. Full mixture and channel interpretation are separate. |
| QGameCore | quantum-information/binary.tex L4441–4489 | Proves monotonicity, constant strategies and convex mixing for real Gram tables. The correspondence with arbitrary quantum measurements and the optimal numerical value are separate steps. |
| QGameMix | quantum-information/binary.tex L4442–4496 | Proves convex mixing of finite Gram laws at adequate average overlap, the two-outcome formula, and single- and two-label support reductions. The full optimum requires subsequent steps. |
| QGamePairScore | quantum-information/binary.tex L4478–4520 | Binary Gram-law upper bound and attainable two-label score, plus elementary prior restrictions. Equality DD=p forces w=0 under the strict d<p and p>0 hypotheses. This does not yet optimize all multisymbol laws. |
| QGameSharp | quantum-information/binary.tex L4410–4478, quantum-information/binary.tex L4520–4553 | Awaiting comparison with the manuscript. See the Lean statement. |
| QGameSource | quantum-information/binary.tex L4482–4529 | A concrete Gram source law realizing at least the claimed third-message score at the specified interpolated overlap. Uses the finite mixture and pair-law lemmas. The global arbitrary-guess comparison is separate. |
| QGameSplit | quantum-information/binary.tex L4442–4475 | Exact decomposition of any finite pure-pair Gram law into at most two-label laws preserving all linear scores and bounding the mean overlap. |
| QGameThreeExact | quantum-information/binary.tex L4410–4439, quantum-information/binary.tex L4513–4558 | Exact attainment for the explicit three-message Gram data, the scalar-family optimizer and global optimum. The reduction of arbitrary games to the bound is a distinct step. |
| QGameTriplesLower | quantum-information/binary.tex L3977–4019, quantum-information/binary.tex L4513–4537 | Existence of a three-label Gram law attaining the exact decoder objective, including its zero-overlap specialization. Its realization as a physical measurement is external. |
| QGameTriplesUpper | quantum-information/binary.tex L3977–4019, quantum-information/binary.tex L4513–4537 | Sharp upper estimate for the explicit three-label decoder over all admissible real Gram laws in the manuscript range. Attainment and equivalence to measurements are separate. |
| QGridCovariance | quantum-information/cost.tex L612–662 | Proves opposite covariance, the weighted second-moment bound, its truncated quadratic specialization and the sign of paired integer-root products. Does not construct the polynomial or verify the continuum asymptotics. |
| QGuessComplete | quantum-information/binary.tex L4418–4435, quantum-information/binary.tex L4499–4554 | The full piecewise scalar function is maximized at the stated h for every 0<a<1. The global maximum is (33−7√21)/72, attained exactly at h=√21/7 and a=(3+√21)/12. The channel reduction and optimality of the physical decoder are separate. |
| QGuessFixed | quantum-information/binary.tex L4418–4441, quantum-information/binary.tex L4500–4558 | The two scalar branches of the guessing bound at fixed a, with the exact maximum and unique maximizer for the second branch. A square identity certifies the optimum. The reduction from quantum decoders to these formulas and the physical attainment construction are separate. |
| QGuessGlobal | quantum-information/binary.tex L4418–4436, quantum-information/binary.tex L4499–4561 | Second scalar branch globally optimized on 0 ≤ a ≤ 1 and 0 < h ≤ 1, with exact value (33−7√21)/72, uniqueness, positivity and branch feasibility. The first branch and the reduction from the quantum optimization are outside this module. |
| QHelstrom | quantum-information/binary.tex L4475–4501 | Establishes an attained exact maximum for all real payoff coefficients and every permitted overlap in the two-outcome Gram model. Conversion from general quantum measurements into this model and the larger decision game are separate. |
| QMeanOverlap | quantum-information/binary.tex L4459–4498 | Weighted mean overlap comparison with the strictness tests in the interior, plus the square-root payoff inequality and equality criteria. Does not supply a physical decoder. |
| QPriceComponents | quantum-information/binary.tex L4418–4433, quantum-information/binary.tex L4497–4545 | Combines the scalar optimum with a finite probability mixture. Equality forces all positive-weight components to be optimal with D = p, 2p + q = 1 and the unique optimal ratio. Obtaining the stipulated components from a decoder is separate. |
| QRankEntropy | quantum-information/order.tex L1962–1998 | Derives the logarithmic lower bound by a finite telescope assuming the rank-wise list inequality and posterior bound. It does not construct ranks or establish the list inequality for quantum measurements. |
| QRepeatedScore | quantum-information/repetition.tex L127–192 | Weighted Cauchy and the exponential total-variation bound for 0 < q < p < 1 and arbitrary finite distributions satisfying both score moments. Tensorization of those moments is separate. |
| QSourceSplit | quantum-information/binary.tex L4493–4530 | Constructs a mixture of two overlaps with the correct average and payoff lower bound, including the branch boundary, and the normalized single-component excess bound. Its realization as a source measurement is a separate step. |
| QTypeRounding | quantum-information/repetition.tex L391–451 | One row of conditional-type rounding, with support control, pivot estimates and entropy losses. Interpreting real logarithms as information costs at zeros requires support conditions. The measurement construction is separate. |
| QWeightedRoot | quantum-information/formation.tex L102–137 | Two scalar relative-entropy bounds including zero eigenvalues, then their finite weighted versions with explicit constant 4. Positive reference eigenvalues and nonnegative weights are assumed. The step from operators to spectral weights and the rest of the formation theorem remain separate. |
| QuarticCenter | quartic.tex L680–720 | Awaiting comparison with the manuscript. See the Lean statement. |
| QuarticDeck | quartic.tex L920–1015, quartic.tex L818–833 | Awaiting comparison with the manuscript. See the Lean statement. |
| QuarticDivision | quartic.tex L439–463 | Awaiting comparison with the manuscript. See the Lean statement. |
| QuarticExtrema | quartic.tex L652–702 | Awaiting comparison with the manuscript. See the Lean statement. |
| QuarticReference | quartic.tex L920–1010 | Awaiting comparison with the manuscript. See the Lean statement. |
| QuarticSwitch | quartic.tex L600–650 | Awaiting comparison with the manuscript. See the Lean statement. |
| QuinticColumns | quintics.tex L111–131 | For square integer arrays on finite nonempty index sets, constant permutation sum is equivalent to row plus column form. A zero row forces constant rows. The comparison with CM characters and generation of algebraic cycles remain separate. |
| RamseyBinaryGrid | banach-geometry/embeddings/source/ramsey.tex L267–300 | On the two stated parity grids, the vanishing second differences in direction (2,1) force both quadratic coefficients to vanish and give identical affine polynomials everywhere. The earlier reduction to these polynomial forms remains in the text. |
| RamseyIdeal | banach-geometry/embeddings/source/ramsey.tex L395–406 | Explicit paired-shift ideal witnesses, their cubed consequences and the 3(r+1)-power annihilators in a commutative module. Applicability to the grid operators remains a separate reduction. |
| RankBinomialFirst | rank.tex L210–245 | Exact first nonzero signed finite difference for two square-zero inputs over a commutative ring up to power q+1. Identifying Chern classes with these variables remains geometric. |
| RankContraction | amplify.tex L72–136 | Proves the finite mixed contraction identity and additive excess lower bound assuming linear annihilator data and vanishing of the tested coefficient below the claimed threshold. Specialization and the geometric vanishing argument remain outside. |
| RankDetGap | gap.tex L87–125 | The determinant criterion in the abstract abelian group model including the necessary shift and examples. Realizing the model in geometric K-theory is separate. |
| RankDetZero | amplify.tex L220–238 | Idempotent with zero determinant lifts along a surjective square-zero ring extension and along a countable tower, combining RankNilLift with the determinant argument. Affine matrix assertion only. It does not construct the required bundles globally. |
| RankDividedPower | rank.tex L221–249 | The finite-difference moments vanish below the order, equal its factorial at it, and are unchanged at the top by integral translation. No specialization theorem is assumed proved. |
| RankFirstFailure | rank.tex L126–169, amplify.tex L138–148 | Shows the first missing Chern coefficient must belong to the subring under the truncated convolution identities, with an all-degree extension by induction. Geometry producing the identities remains separate. |
| RankGamma | gap.tex L137–173 | Formal convolution inverse uniqueness forces the coefficient obstruction under bounded polynomial inverse. Includes nilpotent filtration identities. Chern classes and the geometric rank comparison are separate. |
| RankNilLift | amplify.tex L220–238 | Noncommutative cubic idempotent improvement, nilpotent lifting and compatible tower. Includes a square-zero entrywise matrix specialization. Existence of the geometric tower is external. |
| RankSplit | rank.tex L81–123, gap.tex L87–118 | Constructs a linear retraction from invertibility of a composite and proves the complementary kernel and rank formula. This is the fiberwise calculation. The passage to vector bundles on a proper graph remains external. |
| RanksAdjustment | rank321.tex L108–142, rank321.tex L428–476 | Awaiting comparison with the manuscript. See the Lean statement. |
| RanksCertificate | rank321.tex L249–303 | Awaiting comparison with the manuscript. See the Lean statement. |
| RanksDimension | rank321.tex L481–512 | Awaiting comparison with the manuscript. See the Lean statement. |
| RanksHolomorphic | rank321.tex L108–130, rank321.tex L153–192 | Checks all eight branch tuples, their primitive holomorphic dimension counts, the reduction from order fourteen and their common divisors. The curve calculation giving the formula is external. |
| RanksMatching | rank321.tex L630–689 | Awaiting comparison with the manuscript. See the Lean statement. |
| RanksTensor | rank321.tex L108–148 | Derives the trigrading dimensions, complementary symmetry and both rank-three signature tables from given factors of dimensions r, 2 and 1. Identification of the geometric factors remains separate. |
| RanksWeights | rank321.tex L515–531, rank321.tex L600–638 | Awaiting comparison with the manuscript. See the Lean statement. |
| RootAxisAvoidance | components.tex L418–456 | Awaiting comparison with the manuscript. See the Lean statement. |
| RootAxisExample | components.tex L448–469 | Awaiting comparison with the manuscript. See the Lean statement. |
| SchreierAffinity | banach-geometry/embeddings/source/schreier.tex L182–222 | Bounds the affinity of normalized products by the cross-pairings, and the overlap and restricted masses under L1 perturbation. Uses the finite nonnegativity and self-pairing data. |
| SchreierBands | banach-geometry/embeddings/source/schreier.tex L69–92, banach-geometry/embeddings/source/schreier.tex L148–181 | Disjointness of coefficient bands and summed square-root error under finite head and tail bounds. Existence of the cutoffs is external. |
| SchreierDistort | banach-geometry/embeddings/source/schreier.tex L206–256 | Awaiting comparison with the manuscript. See the Lean statement. |
| SchreierEntropy | banach-geometry/embeddings/source/schreier.tex L107–147 | Proves the Hellinger and L1 inequalities including normalization of a subprobability, under finite support and positivity hypotheses. No Banach space realization is assumed proved. |
| SchreierTelescope | banach-geometry/embeddings/source/schreier.tex L115–146 | Low mean increment in a finite balanced array and one common height under the stated uniformity hypothesis. The metric stabilization giving that hypothesis is separate. |
| SchurDerivative | schur.tex L62–104 | Two-sided weak inequalities and continuous divided differences force vanishing of the first derivative on the radical and, with the supplied null-vector criterion, triviality of the bottom radical. Positivity, the family identities, and nondegeneracy at the top remain inputs. |
| SchurNull | schur.tex L63–105 | Derives the null-perpendicular radical implication from the weak index inequality and completes the radical argument assuming derivative vanishing. Geometric positivity remains an input. |
| SchurStep | schur.tex L53–108 | Induction through the bilinear forms in the Schur argument, concluding trivial radical from top nondegeneracy and the stated positivity, derivative and null-vector properties. Geometric realization and weak sign are external inputs. |
| SchurStrict | schur.tex L42–106 | Derives the sharp bottom Hodge inequality and its complete equality condition from weak inequalities for the nearby forms, continuous divided differences with the given coefficients, positivity on H and nondegeneracy at the top. It includes the radical argument. The geometric construction and weak index inequalities remain written inputs. |
| SerreBalanced | serre.tex L407–418 | Awaiting comparison with the manuscript. See the Lean statement. |
| SerreColength | serre.tex L608–624 | Awaiting comparison with the manuscript. See the Lean statement. |
| SerreFiltration | serre.tex L271–286 | Awaiting comparison with the manuscript. See the Lean statement. |
| SerreNilpotent | serre.tex L313–322 | Awaiting comparison with the manuscript. See the Lean statement. |
| SevenCharacterMatch | seven.tex L624–659 | Awaiting comparison with the manuscript. See the Lean statement. |
| SevenClifford | seven.tex L510–553 | Awaiting comparison with the manuscript. See the Lean statement. |
| SevenCycle | seven.tex L249–260, seven.tex L323–350 | Awaiting comparison with the manuscript. See the Lean statement. |
| SevenFlags | seven.tex L271–305 | A common basis and the two exact flag spans over an arbitrary field, assuming the opposite-flag dimension formula. The geometric dimension formula itself uses the marked line. |
| SevenHilbert | seven.tex L511–556 | Awaiting comparison with the manuscript. See the Lean statement. |
| SevenMonodromy | seven.tex L477–512, seven.tex L525–539 | Awaiting comparison with the manuscript. See the Lean statement. |
| SevenResolving | seven.tex L163–199 | Proves strict decrease for every newly formed opposite pair under the maximality hypotheses, including the third-component interaction, and well-founded descent for the list replacement model. Identifying those lists with a resolution of the actual divisors is separate. |
| SevenRows | seven.tex L89–137, seven.tex L325–340 | Modular arithmetic from the three branch rows to all six dimensions, conjugate dimensions, positive residues and order-14 row sums. It does not derive holomorphic dimensions from curve theory. |
| SevenStrict | seven.tex L255–269, seven.tex L295–320 | Awaiting comparison with the manuscript. See the Lean statement. |
| SevenSupport | seven.tex L137–158, seven.tex L375–391 | Awaiting comparison with the manuscript. See the Lean statement. |
| SevenTable | seven.tex L253–261, seven.tex L305–366 | Awaiting comparison with the manuscript. See the Lean statement. |
| SevenValuation | seven.tex L183–218, seven.tex L232–247 | The strict arithmetic condition on Laurent orders and injectivity of pairs of transformed exponents, plus upper and lower threshold identities. Constructing the actual divisor is external. |
| SexticAverage | sextic.tex L428–456 | Awaiting comparison with the manuscript. See the Lean statement. |
| SexticCMLine | sextic.tex L329–368 | Awaiting comparison with the manuscript. See the Lean statement. |
| SexticDeck | sextic.tex L130–170, sextic.tex L284–307 | Awaiting comparison with the manuscript. See the Lean statement. |
| SexticGoodPrime | sextic.tex L412–454 | Awaiting comparison with the manuscript. See the Lean statement. |
| SexticMaps | sextic.tex L68–163 | Awaiting comparison with the manuscript. See the Lean statement. |
| SexticNormLift | sextic.tex L421–461 | Awaiting comparison with the manuscript. See the Lean statement. |
| SexticQuaternion | sextic.tex L284–310 | Awaiting comparison with the manuscript. See the Lean statement. |
| SexticResidue | sextic.tex L110–161 | Awaiting comparison with the manuscript. See the Lean statement. |
| SliceGram | slices.tex L125–139 | Linear independence for any finite family with a strictly diagonally dominant rational test matrix, specialized to the three pairing tensors with diagonal absolute value N² and off-diagonal N when N > 2. Establishing these geometric pairings and spanning are separate. |
| SliceIdempotent | slices.tex L54–71 | Constructive lifting by iterated cubic polynomials in a noncommutative ring when the initial idempotence error is nilpotent. Preserves its image in every indicated quotient, ideal membership and the given adjoint symmetry. Identifying the nilpotent radical in the correspondence algebra remains separate. |
| SpacedCounts | spaced.tex L503–537 | Awaiting comparison with the manuscript. See the Lean statement. |
| SpacedDeck | spaced.tex L151–204 | Establishes the congruence and unique sorted-representative characterization of equally spaced triples modulo 3n, including distinctness. It does not derive the geometric eigenspace or divisor-support claims. |
| SpacedDifferentials | spaced.tex L127–149 | Both integer counts for holomorphic and twisted differential monomials, including the exceptional labels and conjugate sums, hold for every n≥2. The differential description and adjunction are assumptions from the paper. |
| SpacedOrbit | spaced.tex L461–509 | Awaiting comparison with the manuscript. See the Lean statement. |
| SpacedOrientation | spaced.tex L127–149, spaced.tex L302–346 | Awaiting comparison with the manuscript. See the Lean statement. |
| SpacedPairing | spaced.tex L347–395 | Awaiting comparison with the manuscript. See the Lean statement. |
| SpacedResidue | spaced.tex L127–149, spaced.tex L166–208 | Awaiting comparison with the manuscript. See the Lean statement. |
| SpacedTransfer | spaced.tex L389–443 | Awaiting comparison with the manuscript. See the Lean statement. |
| SquareDigits | square.tex L159–191 | Zero extraction of signed digits in an integral base, summation of a weighted string identity and vanishing of the individual centers under the specified digit bounds. |
| SquareSign | strings.tex L56–64, square.tex L94–126 | Proves the nonnegative signed defect, strictness off zero and the simultaneous vanishing criterion with the actual geometric-sum factors for positive unequal rational weights. Uses the finite string expansion as input. |
| StringClassify | strings.tex L181–210 | Proves the full rational and cleared-denominator equivalences for the missing link equation, including the parity restriction at 1 and the two isolated solutions at 2 and 1/2. Connecting it to primitive projectors is a separate geometric step. |
| StringDenominators | gln-research/hodge/perverse/splitting.tex L307–330 | Integer string identity and symmetry after interchanging numerator and denominator. For reduced positive rationals it proves both divisibilities and forces numerator or denominator one. The exceptional classification requires the separate integer argument. |
| StringEvenBlock | strings.tex L56–64, strings.tex L78–100 | Proves the two-vector splitting and the precise rational nonvanishing criterion for the resulting coefficient, with all even and odd lengths and positive weights covered. |
| StringInteger | gln-research/hodge/perverse/splitting.tex L292–334 | Complete classification for integer slope a ≥ 2 and positive complementary lengths i,k. The only internal zero is a = 2, i = 1, k = 2. Passing from integer to reduced rational slopes and identifying the cohomological operator use other arguments. |
| StringOddBlock | strings.tex L101–132 | Proves the full three-coordinate change of basis and nonvanishing weighted coordinate for odd length at least three, with the boundary case included. Realization on Lefschetz strings is separate. |
| StringProjector | strings.tex L78–85 | On a specified family of strings the polynomial isolates the longest ones and gives their matrix units. Does not construct a geometric lowering operator. |
| StringRecurrence | gln-research/hodge/perverse/splitting.tex L292–345 | The full scalar recurrence over positive rationals, boundary values, uniqueness on the finite interval, zero criterion and impossibility of a reflected double zero off b=1. The geometric string and its lifting operator are separate. |
| SuccessiveHits | banach-geometry/embeddings/source/schreier.tex L52–76, banach-geometry/embeddings/source/gowers.tex L316–339 | Counts intersections of two ordered disjoint interval systems with the sharp upper bound m+n−1, then proves the weighted estimate for positive sizes. |
| SuffixCube | sharphalf.tex L111–137 | From the two unit-step paths and admissible jump rule, proves the full cubic inequality on jump heights, including attainment of all intermediate heights. |
| SuffixDrift | sharphalf.tex L245–277 | Awaiting comparison with the manuscript. See the Lean statement. |
| SuffixHeight | sharphalf.tex L185–211 | Awaiting comparison with the manuscript. See the Lean statement. |
| SuffixLengths | sharphalf.tex L58–110 | Derives both neighboring suffix inequalities, monotonicity and the jump lower bound over a field. The exact jump still assumes a bounded polynomial Bézout identity in hsurj. |
| SuffixMass | sharphalf.tex L246–274 | Awaiting comparison with the manuscript. See the Lean statement. |
| SuffixMoments | sharphalf.tex L111–184 | Awaiting comparison with the manuscript. See the Lean statement. |
| SuffixThird | sharphalf.tex L212–246 | Awaiting comparison with the manuscript. See the Lean statement. |
| TangentGluing | free.tex L252–268 | Reconstruction, uniqueness and auxiliary spanning tests for the first two tangent slots over any field. Trailing arguments are parameters. Supply of curves and geometric compatibility are outside. |
| TiltCovariance | center.tex L187–222, tilt.tex L261–282 | Awaiting comparison with the manuscript. See the Lean statement. |
| TiltFilteredKernel | tilt.tex L389–415 | Identifies the kernel of the induced map of filtered pieces, injects it into a quotient of the lower target piece, and gives the finite-dimensional loss bound. Injectivity of the ambient map is an input. |
| TiltIrrational | stability.tex L411–422 | Awaiting comparison with the manuscript. See the Lean statement. |
| TiltPolarizedKernel | tilt.tex L125–155 | Identifies the kernel of a sum of adjoint squares and derives rank and invertibility on real inner product spaces. The geometric adjoints are assumed to exist. |
| TiltSupport | tilt.tex L220–245 | A finite block adjugate identity and inner inverse under vanishing bordered determinants and a unit combination. Existence and algebraicity of the selecting maps are separate. |
| TiltTraceKill | tilt.tex L151–178 | In real coordinate arrays, vanishing on a vector of the partial Gram matrix is equivalent to killing its tensor with every second input. Identifying the Gram array and the radical geometrically remains a manuscript step. |
| TransvectionLift | unipotent.tex L73–104, unipotent.tex L176–194 | Constructs the two transvections aligning a pair of elements and proves exact reduction and congruence identities over a commutative ring. The geometric extension and localization inputs remain separate. |
| TreeTerminal | gln-research/applications/extreme/Extreme.tex L100–114 | Shows strict negativity of the averaged form perpendicular to u using the given sum-of-squares factorization and terminal coefficient bounds. The tree factorization and the geometric realization are external. |
| WallCrossings | intervals.tex L80–112, intervals.tex L166–185 | Derives the rational wall counts, including strict versus weak inequalities, from individual floor functions and sums them. Geometric realization of the moving divisor remains separate. |
| WallOpen | intervals.tex L155–192, intervals.tex L220–243 | Awaiting comparison with the manuscript. See the Lean statement. |
| WallQuartic | intervals.tex L316–365 | Awaiting comparison with the manuscript. See the Lean statement. |
| WallSorted | intervals.tex L155–195, intervals.tex L246–278 | Awaiting comparison with the manuscript. See the Lean statement. |
| WallSweep | intervals.tex L246–289 | Awaiting comparison with the manuscript. See the Lean statement. |
| WallTie | intervals.tex L215–244 | Awaiting comparison with the manuscript. See the Lean statement. |
| WallValuation | intervals.tex L185–219 | Awaiting comparison with the manuscript. See the Lean statement. |
| WildConicNorm | defect.tex L603–625 | Artin–Schreier norm identity, nilpotent truncated solution with explicit order and the residue identity in characteristic two. No identification of a full Brauer group. |
| WindowExponent | windows.tex L95–116, windows.tex L144–175 | Full parity-dependent arithmetic maximum for the curve exponent, the empty dimension-two edge case and comparison with the previous bound. The geometric projection is outside scope. |
| WittAngleGap | stability.tex L448–469, components.tex L299–309 | Awaiting comparison with the manuscript. See the Lean statement. |
| WittDiscrete | stability.tex L463–484, components.tex L303–316 | Awaiting comparison with the manuscript. See the Lean statement. |
| WittIntegralStep | stability.tex L449–466, components.tex L295–310 | Awaiting comparison with the manuscript. See the Lean statement. |

## Earlier supporting proofs

Replayed from earlier local sources in this run. Excluded from the new-proof totals. Their source and evidence are included in Lean-proofs.zip.

MQApprox, MQCancellation, MQFlat, MQNoise, MQPair, MQPath, MQReversal, MQSeries, MQSite, MQSpectrum, MQSquared, MaureyCovariance, MaureyDistortion, MaureyMoments, MaureyShifts, MaureySignTests, MaureySlotPairing, MaureyTrials, MaureyVariableSignSystem


## Repeating the checks

This bundle contains the replayed modules only. Each module has a statement and hypotheses that delimit its scope. The audit logs list all the theorem types. Compiler warnings, including style lint, are retained. The kernel checks were run using a prepared local cache with Lean 4.36.0. The dependency pin identifies the intended Mathlib release. No claim is made here of an independent clean network installation.

With Python 3, Elan and sufficient space for Mathlib available, extract the archive to a nonsynced directory, open that directory, then run

    shasum -a 256 -c SHA256SUMS
    lake update
    lake exe cache get
    lake env python3 replay.py

Pass module names after replay.py to check just those modules and their included dependencies. The Python script rechecks hashes, compiles into a fresh temporary directory, examines declarations through audit.template and runs leanchecker independently of the stored logs. It makes no AI calls. The first dependency fetch uses the internet.
