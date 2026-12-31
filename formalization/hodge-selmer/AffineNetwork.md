# Finite straight-edge networks on the affine tori

This extends `AffineClass.md` for `gln-research/hodge/affine-waves/curves.tex` at `957cca67fb07f643250f0ca341704e6d008496ef`, labels `th:arblate` and `th:latefull`. Build with `lake build Nilsson.AffinePositive`. The namespace is `Nilsson.Affine`.

## Signed curves and arbitrary offsets

Assume `LinearIndependent ℚ (parameters τ)` for the list of 1 and the m real translation parameters. This is the manuscript's hypothesis. Positions live in the full real developing space. Tangent coefficients live in the rational tangent space, and can absorb signed rational weights.

* `AffineGraphColumns` constructs rational coordinate retractions on all of ℝ in `retraction_exists`. The linear map `graphMap P x` wedges the affine graph columns based at x with a tangent coefficient. `graph_projection` proves that this recovers the prescribed tangent coefficient in the first quotient, by a determinant computation.
* `AffineMotion` proves that the graph wedge stays fixed under any real displacement parallel to the tangent coefficient (`graph_straight`), and transforms equivariantly under each deck generator (`graph_G`, `graph_K`).
* `AffineNetwork` defines `Route` using these straight motions, deck generators, reversals, and concatenation. Its tangent chain records a generator row at each chart change. `Route.lift` constructs an exterior chain projecting to exactly these rows, whose boundary is the difference of the endpoint graph wedges.
* A `Network` consists of finite vertex and edge data with routes between the chosen vertex lifts and tangent balancing at each vertex. `Network.closed_chain` constructs an exterior lift with zero boundary. `Network.cycle` and `Network.class_lift` give the corresponding tangent cycle and full class lift. `Network.no_horizontal` forces every entry of J to vanish. `Network.excludes_final` and `Network.excludes_rational` exclude every nonzero integral and rational multiple, respectively, of the indicated final diagonal in this model.

## Effective curves

`AffineSegment` describes a straight edge in one developing chart with changes of chart before and after it. The ratio of oriented displacement to weighted tangent is required to be positive. `Charts.period` and `Segment.energy` derive the horizontal period identity from the generator actions. `AffinePositive` uses vertex balancing and the vanishing already proved for the whole network. `Network.positive_slopes` forces every horizontal slope to be zero. `Network.component` and `Network.positive_fibers` prove agreement of horizontal coordinates modulo the integer lattice for all vertices of a connected component and all points on its straight edges. These results remove the separate period comparison hypothesis from the effective argument within this model.

The comparison between geometric curves on the manifold and these finite edge data, including the comparison of the route chain with the ordinary homology class, remains external. These declarations prove the necessary lifting direction for this family. The construction of signed integral geometric representatives from an arbitrary lift is a distinct step.

