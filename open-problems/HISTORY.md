# Version notes

Public changes are recorded in [the GitHub history of this directory](https://github.com/WillyNilsson/ResearchReplay/commits/main/open-problems/). Use the specific commit containing a result to identify the public version. A commit timestamp alone is not independent proof of when a discovery was made. **No priority is claimed.** We have not backdated commits to match private notes.

## Private working record

These dates refer to milestones recorded in private working notes. They are self-reported, do not establish priority, and apply only to the material named.

| Date in UTC | Stage recorded in private notes |
|---|---|
| 26 December 2026 | A separable stable-metric argument and an initial Lean proof. |
| 27 December 2026 | An all-density block construction, a later weak-compactness extension and the separable-bidual constructions. |

The public manuscripts contain later edits. In particular, the stable-metric draft credits [Wentao Li's independent preprint](https://hexagonmath.org/abs/2612.09246v1) for the overlapping separable results. The following SHA-256 digests identify two private snapshots if a copy is available. The digests say nothing about the time at which those files first existed.

| Private snapshot | SHA-256 |
|---|---|
| Early multi-paper working archive, including an earlier stable-metric proof | `30660ba927b38fa3243fdd720125cef9fdc521da51731f35d4eb5a9923379f16` |
| First Lean checkpoint for Baudier–Lancien Problem 27, before the final two-sided estimate | `62753fa8563ebfd8daff9b549301f56ce4266ed2a7c4a7d2d3c0951ea5fdddd7` |

## Public versions

These are UTC commit times from the history of this public repository. Following a link shows the files recorded in that commit. The dates describe versions only. Public availability may begin later than the commit time. No claim about first discovery or publication follows from these records.

| UTC date and time | Commit | Material added |
|---|---|---|
| 2026-12-26 16:40:25 | [aba370ba1](https://github.com/WillyNilsson/ResearchReplay/commit/aba370ba1731aadb14c20971cb79f58d0d2b1900) | Python checks for Pisot substitution windows and hierarchical causal models |
| 2026-12-26 18:32:29 | [997a142ce](https://github.com/WillyNilsson/ResearchReplay/commit/997a142ce4a43e7bdc0a253bea02cc6430ecd1c1) | Both Borel manuscripts and their shared Lean package |
| 2026-12-27 13:53:18 | [ee0be8654](https://github.com/WillyNilsson/ResearchReplay/commit/ee0be8654d259774e2127a3159d7f5a2b072d2b3) | Baudier–Lancien Problem 27 and stable metrics at arbitrary density |
| 2026-12-27 13:55:58 | [4a053829d](https://github.com/WillyNilsson/ResearchReplay/commit/4a053829d4e4ee7d310d7104171770fa7c074ecf) | Borel literature update on the overlap with Wentao Li |
| 2026-12-27 13:57:24 | [3b1e45103](https://github.com/WillyNilsson/ResearchReplay/commit/3b1e4510345b0593b6f4889d70f37a8421144334) | Coarse and uniform embeddings, controlled growth, lattice coloring, mixed percolation and the two boundary proofs |
| 2026-12-27 14:02:06 | [8cd12b235](https://github.com/WillyNilsson/ResearchReplay/commit/8cd12b23510e67052d527fd8ed7bdea5b5c042cb) | Three extensions on universal metrics, successive duals of c₀ targets and Lipschitz-free spaces |
| 2026-12-27 14:02:51 | [0a2eee167](https://github.com/WillyNilsson/ResearchReplay/commit/0a2eee167a3e2acce71d728e3b583d700c26bc66) | Six manuscripts on diversity, invasion and voter consensus |
| 2026-12-27 14:04:04 | [3be9e09d5](https://github.com/WillyNilsson/ResearchReplay/commit/3be9e09d56c64f380ac8143e98c0b0ef28f99e39) | Unit distances, Borsuk covers, Schreier growth, transportation costs, maximal inequalities and geometric progressions |
| 2026-12-27 14:05:28 | [932031d42](https://github.com/WillyNilsson/ResearchReplay/commit/932031d42a05e04a7704831faa090ec2a12671ad) | Lₚ nonembedding, growth profiles and labelled trees |
| 2026-12-27 14:07:02 | [c9ee9588f](https://github.com/WillyNilsson/ResearchReplay/commit/c9ee9588f09c667a24d0710abcdab3e9006d7338) | Perfect sets, analytic images and a Cantor set in every positive-measure target |
| 2026-12-27 14:08:35 | [18316d146](https://github.com/WillyNilsson/ResearchReplay/commit/18316d1468a84a6e9e1b49d6631131c663ea834e) | The countable dual test, finite row norms, Lipschitz classes and two surface graph papers |
| 2026-12-27 14:14:16 | [9efcf004b](https://github.com/WillyNilsson/ResearchReplay/commit/9efcf004b397b60a881848e8052c324779705d5c) | Quasi-reflexivity, Hamming concentration, Johnson graphs, sparse examples, uniform classification, property Q and weak sequential completeness |
| 2026-12-27 14:20:45 | [d7e27dacf](https://github.com/WillyNilsson/ResearchReplay/commit/d7e27dacfce37471cdc8b82e6f89121ff87a5414) | Superstability, harmonic meeting times, polygon partitions, forbidden distances and four earlier ProofAtlas studies |
| 2026-12-27 14:27:20 | [ebbacab3d](https://github.com/WillyNilsson/ResearchReplay/commit/ebbacab3d219666921584907370bcc9f6ced1170) | Splitting scales and an alternative proof of the strict antipodal exclusion |
| 2026-12-27 14:49:44 | [3e9281daa](https://github.com/WillyNilsson/ResearchReplay/commit/3e9281daa9f079baad247d500b041753d0b49548) | Lean project for the unit-distance construction and a guide to all 18 formal projects |

The [current Borel files](../proofatlas/borel/) use the [BorelCompression version](https://github.com/WillyNilsson/BorelCompression/tree/b8a9e2b040dd501c06271d15eb9359440f3bb1ae), including the flow bound on a set of net senders and its Lean proof. The first public ResearchReplay commit above contains an earlier version of both manuscripts with 29 Lean modules. The current version has 30 modules. The former command remains available through a wrapper. For the latest verification records and files, consult the [manuscript index](README.md) and [full change history](https://github.com/WillyNilsson/ResearchReplay/commits/main/open-problems/).
