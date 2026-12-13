# Uniqueness of weak solutions of the Yang–Mills flow in four dimensions

Lean 4.35.0 formalization of the uniqueness argument for the Struwe class in Theorem 1.1 of Chak Hoi Chan and Min-Chun Hong, *Uniqueness of the weak solutions of the Yang–Mills flow in four dimensions*.

[arXiv:2610.38134](https://arxiv.org/abs/2610.38134) · [Main theorem](yang-mills-uniqueness-lean-package/YangMillsUniqueness/Geometry/OriginalRestrictedPreterminalUniqueness.lean#L138) · [Hypotheses](yang-mills-uniqueness-lean-package/YangMillsUniqueness/Geometry/OriginalRestrictedPreterminalUniqueness.lean#L101) · [Proof sources](yang-mills-uniqueness-lean-package) · [Build and audit files](yang-mills-uniqueness-supporting-files)

## What Lean proves

Consider two weak Yang–Mills flows on a compact Riemannian four-manifold with the same initial $H^1$ connection. For the class encoded by `OriginalRestrictedPreterminalUniqueness.Data`, the following conclusions hold on the common interval $[0,T)$ before a singular time. No irreducibility assumption is required.

| Lean theorem | Conclusion |
| --- | --- |
| [`coefficient_eq`](yang-mills-uniqueness-lean-package/YangMillsUniqueness/Geometry/OriginalRestrictedPreterminalUniqueness.lean#L138) | The connection coefficients agree in $L^2$ at every time $0 \le t < T$. |
| [`weakCurvature_ae_eq`](yang-mills-uniqueness-lean-package/YangMillsUniqueness/Geometry/OriginalRestrictedPreterminalUniqueness.lean#L152) | The weak curvatures agree in $L^2$ for almost every time in $[0,T)$. |

Theorem 1.1 refers to the solutions constructed by Michael Struwe in *The Yang–Mills flow in four dimensions*, Calc. Var. **2** (1994), 123–150, Theorem 2.3(i), p. 127. For each flow, the Lean hypotheses include a solution smooth for positive time, a fixed $H^1$ gauge relating it to the weak solution, and a sequence of smooth gauges converging strongly in $H^1$ to that gauge. Along times tending to zero, the same sequence pulls the smooth connections back to the common initial connection in $H^1$.

The formalization takes this structure as input. It leaves open here whether the weak equation and time regularity alone imply it. The comparison stops at $T$ and makes no claim about continuation through singularities.

## Build and check

Install [Lean via elan](https://lean-lang.org/install/) and Git. Clone or download the whole repository. Keep both directories together because [Lake](yang-mills-uniqueness-supporting-files/lakefile.toml) reads the proof sources from its sibling directory.

Run these commands from the repository root.

```sh
cd yang-mills-uniqueness-supporting-files
lake exe cache get
lake build
lake env lean Lean435EndpointAudit.lean
lake env lean Lean435ProjectAudit.lean
```

The [endpoint audit](yang-mills-uniqueness-supporting-files/Lean435EndpointAudit.lean) prints the hypotheses, theorem types and axiom dependencies. The [project audit](yang-mills-uniqueness-supporting-files/Lean435ProjectAudit.lean) checks all project declarations, including private declarations. It produces a large log and ends with `YM435_AUDIT_COMPLETE|43362` for this release.

## Reproducibility

The [toolchain](yang-mills-uniqueness-supporting-files/lean-toolchain) pins Lean 4.35.0. The [manifest](yang-mills-uniqueness-supporting-files/lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and its dependencies.

The [verification summary](yang-mills-uniqueness-supporting-files/VERIFICATION.txt) records 1,405 Lean source files and 43,362 declarations. Both final theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. To check the source and configuration files against [SHA256SUMS](SHA256SUMS), run `shasum -a 256 -c SHA256SUMS` from the repository root.

See the [attribution notice](yang-mills-uniqueness-supporting-files/NOTICE) and [third-party licenses](yang-mills-uniqueness-supporting-files/third_party_licenses) for code adapted from OpenAI-YM, Mathlib and Carleson.
