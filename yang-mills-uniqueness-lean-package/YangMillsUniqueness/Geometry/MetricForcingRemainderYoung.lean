import YangMillsUniqueness.Geometry.MetricPatchSymmetricForm
import YangMillsUniqueness.Analysis.CoercivePairingYoung

/-! The genuine metric one-form forcing energy absorbs each actual L2
remainder pairing. Its positive coefficient is derived from the actual
metric patch, not a supplied parabolic comparison hypothesis. -/
namespace YangMillsUniqueness.Geometry.MetricForcingRemainderYoung
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open MetricPatchWeakPairing
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

theorem pairing_young {ε m : ℝ} (hε : 0<ε) (hm : 0≤m)
    (X Y : OneSpace (V := MatrixFiber rank) s) :
    m*‖inner ℝ X Y‖≤ε*onePair s X X+
      (m^2/(4*ε*((s).densityLower/(s).traceBound)))*‖Y‖^2 :=
  CoercivePairingYoung.norm_pairing_le (div_pos (s).densityLower_pos (s).traceBound_pos)
    hε hm X Y (MetricPatchSymmetricForm.diagonal_bounds s X).1

end
end YangMillsUniqueness.Geometry.MetricForcingRemainderYoung
