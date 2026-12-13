import YangMillsUniqueness.Gauge.AdmitsGaugeTransfer
import YangMillsUniqueness.Gauge.BoundedFieldGroupGauge
import YangMillsUniqueness.Spatial.SmoothH1ConnectionData
import YangMillsUniqueness.Spatial.BoundaryGaugePreparation

/-!
# Actual transfer from the prepared endpoint to the original connection

The smooth gauge is realized as the same actual weak gauge. Composing
its action with a constructed Coulomb node gives a node for the original
physical connection, with genuine curvature covariance and the identical
small Coulomb connection. This is an actual existence implication.
-/

namespace YangMillsUniqueness.Gauge.SmoothGaugeAdmitsTransfer
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r ρ : ℝ} (G : ClosedMatrixGroup rank)

theorem smooth_transfer (hr : 0 < r) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (Q : Domain → MatrixFiber rank) (hQ : ContDiff ℝ (⊤ : ℕ∞) Q) (hG : ∀ x, Q x ∈ G.carrier)
    (K : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)))
    (h : SmallGaugeBranch.Admits G c r ρ
      (SmoothConnectionGauge.valueLp c r (CoordinateGauge.orthogonalGaugeTransform A Q)
        (CoordinateGauge.contDiff_orthogonalGaugeTransform A Q hA hQ)) K) :
    SmallGaugeBranch.Admits G c r ρ (SmoothConnectionGauge.valueLp c r A hA)
      (SmoothConnectionGauge.curvatureLp c r A hA) := by
  let W := BoundedFieldGroupGauge.ofSmooth (r := r) c G Q (hQ.of_le (by simp)) hG
  let q := SmoothH1ConnectionData.values (r := r) c A (fun i => (hA i).of_le (by simp))
  let D := SmoothH1ConnectionData.gradient (r := r) c A (fun i => (hA i).of_le (by simp))
  have hw := SmoothH1ConnectionData.weak_gradient (r := r) c A (fun i => (hA i).of_le (by simp))
  have hvalue : WeakConnectionSobolev.valueTwo q=SmoothConnectionGauge.valueLp c r A hA :=
    SmoothH1ConnectionData.valueTwo_eq c A hA
  have he : W.gauged (WeakConnectionSobolev.valueTwo q)=
      SmoothConnectionGauge.valueLp c r (CoordinateGauge.orthogonalGaugeTransform A Q)
        (CoordinateGauge.contDiff_orthogonalGaugeTransform A Q hA hQ) := by
    rw [hvalue]
    apply Lp.ext
    filter_upwards [BoundedFieldGroupGauge.gauged_ae c G A hA Q (hQ.of_le (by simp)) hG,
      SmoothConnectionGauge.valueLp_ae c r (CoordinateGauge.orthogonalGaugeTransform A Q)
        (CoordinateGauge.contDiff_orthogonalGaugeTransform A Q hA hQ)] with x hg hv
    exact PiLp.ext fun i => (hg i).trans (congrArg (fun v : CoefficientFiber rank => v i) hv).symm
  have hh : SmallGaugeBranch.Admits G c r ρ (W.gauged (WeakConnectionSobolev.valueTwo q)) K := he.symm ▸ h
  have ht := AdmitsGaugeTransfer.transfer hr W q D hw K hh
  rw [hvalue,show WeakConnectionSobolev.curvature c hr q D hw=SmoothConnectionGauge.curvatureLp c r A hA from
    SmoothH1ConnectionData.curvature_eq c hr A hA] at ht
  exact ht

theorem prepared_transfer (hr : 0 < r) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (hLie : ∀ x i, A x i ∈ G.lie)
    (K : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (h : SmallGaugeBranch.Admits G (0 : Domain) r ρ
      (SmoothConnectionGauge.valueLp 0 r (BoundaryGaugePreparation.prepared r A)
        (BoundaryGaugePreparation.prepared_contDiff A hA)) K) :
    SmallGaugeBranch.Admits G (0 : Domain) r ρ (SmoothConnectionGauge.valueLp 0 r A hA)
      (SmoothConnectionGauge.curvatureLp 0 r A hA) :=
  smooth_transfer G hr A hA (BoundaryGaugePreparation.gauge r A)
    (BoundaryGaugePreparation.gauge_contDiff A hA) (BoundaryGaugePreparation.gauge_mem G A hLie) K h

end
end YangMillsUniqueness.Gauge.SmoothGaugeAdmitsTransfer
