# Reuse of OpenAI Yang–Mills sources in the Lean 4.24 baseline

This historical note describes the original port. The current source tree uses Lean 4.35.0.

## Fixed source and compatibility

The release inspected is [OpenAI-YM-20261028](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464), commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. Its toolchain is Lean 4.32.0 and its Mathlib revision is `81a5d257c8e410db227a6665ed08f64fea08e997`. This uniqueness project retains Lean 4.24.0 and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

The release's stated subject is a Wilson-lattice construction of quantum Yang–Mills and continuum correlation hierarchies. Its local matrix-group library is useful to this classical weak-flow project. The reference snapshot was downloaded to the separate working directory. All 9,477 Lean sources and eight selected metadata/license files matched the pinned Git tree blobs. The group's assessment repository, revision `55ba9fc36293b3f4d52c6b1f813169a0be76ee98`, contains byte-identical Git blobs for those 9,477 submitted Lean files.

Only the adapted modules listed below enter this project's import closure and local audit. The upstream headline quantum-field-theory theorems have not been independently rebuilt in this continuation.

## Adapted and locally checked

| Released source | Local implementation | Mathematical contribution |
| --- | --- | --- |
| [YM/Gauge/MatrixGroup.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean), compact matrix-group organization | `Geometry/ClosedMatrixGroup.lean`, `ClosedGroupPoints.lean` | A closed orthogonal subset with actual group operations; compactness follows from the proved orthogonal norm bound. Proper and disconnected groups are allowed. |
| [YM/Gauge/Lie.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/Lie.lean), power estimate and tangent-generation argument | `Geometry/ClosedMatrixGroup.lean`, `Geometry/ClosedMatrixLie.lean` | Orthogonal power telescoping; derivatives of group curves generate actual one-parameter subgroups; these generators form a closed real submodule, are skew, and are closed under conjugation and the matrix commutator. |
| [YM/Gauge/Chart.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/Chart.lean) | `Geometry/ClosedGroupSlice.lean`, `ClosedGroupChart.lean` | Normal isolation and actual analytic exponential coordinates, with both local inverse identities. Coordinates use the actual Lie subspace and its Frobenius orthogonal complement. |
| [YM/Gauge/Nearest.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/Nearest.lean) | `Geometry/ClosedGroupNearest.lean` | Compact nearest-point existence, derived normal equation, a single positive uniqueness tube radius for the chosen group, and the strict derivative as Frobenius Lie projection. |

The port uses the existing real `MatrixFiber`, explicit real exponentials, existing Frobenius isometries, and the pinned derivative APIs. New corollaries require group membership only near the differentiation point, identify the actual logarithmic derivative with the constructed Lie algebra, and prove that the full orthogonal group's Lie algebra equals the project's previous skew-matrix subspace.

`Spatial/ClosedGroupNeumann.lean` supplies that actual Lie algebra to the existing ball solver. Skewness and commutator closure are proved, while coefficient/forcing membership and the established smallness condition remain the data hypotheses. `Gauge/ClosedGroupWeakGauge.lean` derives compactness and every exponential variation direction from the actual group, then constructs a group-valued weak variational gauge whose Lie projection satisfies the full weak normal Coulomb identity.

## New weak-calculus application of the adapted geometry

`Geometry/ClosedGroupProjection.lean` proves that the actual compact nearest-point selection is analytic near every group element. Its derivative is the translated Frobenius tangent projection with norm at most one, has the correct tangent range, and fixes tangent vectors. The tube radius is uniform over the points and components of the chosen group.

`ClosedGroupSmoothProjection` constructs a compact cutoff inside the actual C1 regularity neighborhood, using Mathlib's smooth Urysohn theorem. It gives an ambient C1 map with globally bounded derivative that fixes the entire group and has the actual tangent derivative there. No projection or derivative bound is supplied as a premise.

`Spatial/WeakChainData.lean` constructs nonlinear L2 compositions and their derivative actions and proves strong graph-limit continuity. `WeakChainRule.lean` derives the literal weak chain rule for C1 matrix maps with globally bounded derivative from actual smooth graph density and distributional closedness. The approximation is in the ambient matrix space; it does not assume smooth group-valued approximation of a Sobolev map.

`WeakClosedGroupTangent.logarithmicDerivative_mem_lie` applies that chain rule to the constructed ambient projection extension. Gradient uniqueness proves `SᵀdS ∈ G.lie` for every actual W1,2 map into the closed group. `Gauge/ClosedGroupCoulomb.exists_weak_normal_coulomb` then constructs a group-valued W1,2 minimizing gauge whose transformed L2 connection is Lie-valued and satisfies the full weak normal Coulomb condition, for every actual Lie-valued L2 physical connection. This removes the Lie projection in the general-subgroup case. The original L2 and gradient bounds and global variational minimum are retained.

The subsequent local `WeakCoulombPath` construction also uses the actual closed-group spatial tangent theorem to prove Lie-valuedness of the canonical measurable temporal connection. The weak connection limit, actual coefficient adjoints, partition sampling and measurable-family construction are local developments, recorded in `REUSE_PROVENANCE.json`; no matching continuum temporal-flow theorem is assumed from the released source.

## Other inspected candidates

| Source | Finding for this project |
| --- | --- |
| `YM/Pert/Lattice/GaugeFix.lean` | Perturbative finite-lattice gauge parameters and Faddeev–Popov derivatives. Its inspected statements do not give the continuum four-ball Uhlenbeck construction required here. |
| `YM/SectorTools/PHYSICAL_GAUSSIAN_SWITCH/Elliptic.lean`, `YM/UVNext/PRICED_KERNELS/Elliptic.lean` | Bounds for finite covariance/precision matrices and weighted inverses; these inspected statements do not give the boundary Hodge regularity needed here. |
| `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Neumann.lean` | A geometric matrix inverse series, with counting estimates. The existing continuum Neumann solver uses Lax–Milgram on the actual weak Sobolev graph. |
| `VerifyJoint.lean` | Kernel-replay and statement-comparison methods. A separate two-environment regression check confirmed that all 3,492 declarations from the preceding 216-module checkpoint retain identical universe parameters, types and bodies in the 230-module temporal Sobolev continuation. The existing local axiom audit remains in use. |

Filename and content searches were used to locate candidates; they are not a semantic proof that no further reusable theorem exists in the release.

## Precise remaining scope

The actual group Lie algebra, local charts, nearest-point geometry, bounded-derivative weak chain rule, spatial W1,2 tangency and full weak normal Coulomb existence for Lie-valued physical data are now checked. These statements apply to closed orthogonal matrix groups, including disconnected groups. The transformed connection is constructed in L2. The Lie-valued generator of the same full space-valued temporal limit is now constructed using the proved Bochner strong derivative and countable group secants. It has the actual logarithmic formula, evolution equation and exact velocity norm. The locally proved normalized extension now also passes mean zero from actual minimizing nodes to this same generator. Realizing the geometric bundle/flow data and constructing the small H1 nodes remain open.

The critical H1/L4 transformed-connection construction, curvature-controlled small branch, curved boundary analysis and the complete uniqueness theorem remain open. The release is not treated as supplying these results without a matching theorem and a checked adaptation.

## Attribution

The release uses Apache-2.0. The ported files identify their sources and changes, `NOTICE` records attribution, `third_party_licenses/OpenAI-YM-Apache-2.0.txt` preserves the license, and `REUSE_PROVENANCE.json` records exact source and adapted-file hashes. The external source snapshot and this project's original manuscripts and reused projects were left unchanged.
