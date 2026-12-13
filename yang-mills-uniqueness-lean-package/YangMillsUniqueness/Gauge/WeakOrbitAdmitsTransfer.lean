import YangMillsUniqueness.Gauge.GaugeNodeAssembly
import YangMillsUniqueness.Gauge.SmoothOrbitCurvature
import YangMillsUniqueness.Spatial.SmoothH1ConnectionData

/-!
# Exact transfer of small Coulomb nodes along weak group gauge orbits

The original physical field is only L2. The actual product weak gauge
and the exact composition of curvature conjugates transfer admissibility
without assuming H1 regularity of that original physical connection.
-/

namespace YangMillsUniqueness.Gauge.WeakOrbitAdmitsTransfer
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment SobolevGroupGauge
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r ρ : ℝ} {G : ClosedMatrixGroup rank}

theorem transfer (hr : 0<r) (R : Data G c r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)))
    (h : SmallGaugeBranch.Admits G c r ρ (R.gauged A)
      (TensorCurvatureTransfer.conjugate R.value.val F R.orthogonal)) :
    SmallGaugeBranch.Admits G c r ρ A F := by
  obtain ⟨P,hP,hsmall,hcurv⟩ := h
  let W := R.compose hr (GaugeNodeAssembly.ofNode P)
  have he : W.gauged A=P.connection.two := by
    rw [SobolevGroupGauge.Data.gauged_compose,← hP,GaugeNodeAssembly.ofNode_gauged]
  refine ⟨GaugeNodeAssembly.node W A P.connection P.lie he,rfl,hsmall,?_⟩
  exact hcurv.trans (WeakGaugeComposition.conjugate_compose R.value.val P.gauge.val
    R.orthogonal P.orthogonal.property F)

theorem curvature_of_smooth_image (hr : 0<r) (R : Data G c r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)))
    (hF : WeakExterior.WeakCurvature (ball c r) A F)
    (B : MatrixConnection rank) (hB : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
    (himage : R.gauged A=SmoothConnectionGauge.valueLp c r B hB) :
    TensorCurvatureTransfer.conjugate R.value.val F R.orthogonal=SmoothConnectionGauge.curvatureLp c r B hB := by
  obtain ⟨F0,_hF0,_hnorm,hunique,hcov⟩ :=
    SmoothOrbitCurvature.exists_curvature_covariance_of_smooth_image hr A B hB R.value.val R.derivative
      R.weak_gradient R.orthogonal himage
  have hFF0 := hunique F hF
  have htrans := hcov R.value.val R.derivative R.orthogonal R.weak_gradient
  change WeakExterior.WeakCurvature (ball c r) (R.gauged A)
    (TensorCurvatureTransfer.conjugate R.value.val F0 R.orthogonal) at htrans
  rw [himage,← hFF0] at htrans
  have hactual := WeakConnectionSobolev.weakCurvature c hr
    (SmoothH1ConnectionData.values c B (fun i => (hB i).of_le (by simp)))
    (SmoothH1ConnectionData.gradient c B (fun i => (hB i).of_le (by simp)))
    (SmoothH1ConnectionData.weak_gradient c B (fun i => (hB i).of_le (by simp)))
  change WeakExterior.WeakCurvature (ball c r)
    (SmoothH1ConnectionData.valueTwo c B (fun i => (hB i).of_le (by simp))) _ at hactual
  rw [SmoothH1ConnectionData.valueTwo_eq c B hB,SmoothH1ConnectionData.curvature_eq c hr B hB] at hactual
  exact WeakExterior.weakCurvature_unique _ _ _ htrans hactual

end
end YangMillsUniqueness.Gauge.WeakOrbitAdmitsTransfer
