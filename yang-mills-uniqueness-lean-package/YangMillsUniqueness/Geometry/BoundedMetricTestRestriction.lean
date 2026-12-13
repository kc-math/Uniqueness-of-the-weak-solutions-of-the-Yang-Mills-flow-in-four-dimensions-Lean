import YangMillsUniqueness.Geometry.MetricPairingRestriction
import YangMillsUniqueness.Geometry.MetricPatchCovariantPairing

/-! The actual covariant exterior tensor of a bounded weak test commutes
with restriction. Its support and the resulting metric curvature pairing
restrict exactly at every L2 physical connection. -/

namespace YangMillsUniqueness.Geometry.BoundedMetricTestRestriction
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric MetricPatchWeakPairing MetricPatchCovariantPairing MetricPatchSubdomain
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {p : M} (s : IntrinsicMetricPatch.Patch p) {W : Set Domain} (hW : IsOpen W) (hWU : W ⊆ s.U)

theorem full_restrict (D : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure s.U))
    (a : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) (P : Lp (CoefficientFiber rank) ∞ (domainMeasure s.U)) :
    BoundedTestCovariantTensor.full (domainMeasure W) (mapLp s hW hWU 2 D) (mapLp s hW hWU 2 a) (mapLp s hW hWU ∞ P)=
      mapLp s hW hWU 2 (BoundedTestCovariantTensor.full (domainMeasure s.U) D a P) := by
  apply Lp.ext
  filter_upwards [BoundedTestCovariantTensor.full_ae (domainMeasure W)
      (mapLp s hW hWU 2 D) (mapLp s hW hWU 2 a) (mapLp s hW hWU ∞ P),
    mapLp_ae s hW hWU 2 (BoundedTestCovariantTensor.full (domainMeasure s.U) D a P),
    (BoundedTestCovariantTensor.full_ae (domainMeasure s.U) D a P).filter_mono
      (ae_mono (Measure.restrict_mono hWU le_rfl)),mapLp_ae s hW hWU 2 D,
    mapLp_ae s hW hWU 2 a,mapLp_ae s hW hWU ∞ P] with x ht hm hg hd ha hp
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  rw [ht i j,hm,hg i j,hd,ha,hp]

theorem full_support (D : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure s.U))
    (a : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) (P : Lp (CoefficientFiber rank) ∞ (domainMeasure s.U))
    (hD : ∀ᵐ x ∂domainMeasure s.U, x ∉ W → D x=0)
    (hP : ∀ᵐ x ∂domainMeasure s.U, x ∉ W → P x=0) :
    ∀ᵐ x ∂domainMeasure s.U, x ∉ W → BoundedTestCovariantTensor.full (domainMeasure s.U) D a P x=0 := by
  filter_upwards [BoundedTestCovariantTensor.full_ae (domainMeasure s.U) D a P,hD,hP] with x he hd hp
  intro hn
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  rw [he i j,hd hn,hp hn]
  simp [Ring.lie_def]

variable [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

theorem curvaturePair_restrict (F D : TwoSpace (rank := rank) s) (a : OneSpace (rank := rank) s)
    (P : BoundedSpace (rank := rank) s)
    (hD : ∀ᵐ x ∂domainMeasure s.U, x ∉ W → D x=0)
    (hP : ∀ᵐ x ∂domainMeasure s.U, x ∉ W → P x=0) :
    curvaturePair (patch s hW hWU) (mapLp s hW hWU 2 F) (mapLp s hW hWU 2 D)
      (mapLp s hW hWU 2 a) (mapLp s hW hWU ∞ P)=curvaturePair s F D a P := by
  unfold curvaturePair
  rw [full_restrict]
  exact MetricPairingRestriction.twoPair_restrict s hW hWU F _ (full_support s D a P hD hP)

end
end YangMillsUniqueness.Geometry.BoundedMetricTestRestriction
