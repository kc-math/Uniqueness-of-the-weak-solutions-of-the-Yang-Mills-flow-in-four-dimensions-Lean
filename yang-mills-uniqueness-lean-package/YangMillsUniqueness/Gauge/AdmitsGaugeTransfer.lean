import YangMillsUniqueness.Gauge.GaugeNodeAssembly

/-!
# Transfer of actual small Coulomb nodes through weak group gauges

A node for the genuinely transformed physical connection composes with
the actual initial weak gauge. Original H1 physical data then identify the
curvature by uniqueness. No assumed inverse gauge action on H1 one-forms
or transferred curvature law is needed.
-/

namespace YangMillsUniqueness.Gauge.AdmitsGaugeTransfer
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace SobolevGroupGauge
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r ρ : ℝ} {G : ClosedMatrixGroup rank}

theorem transfer (hr : 0 < r) (W : Data G c r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (K : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)))
    (h : SmallGaugeBranch.Admits G c r ρ (W.gauged (WeakConnectionSobolev.valueTwo q)) K) :
    SmallGaugeBranch.Admits G c r ρ (WeakConnectionSobolev.valueTwo q)
      (WeakConnectionSobolev.curvature c hr q D hw) := by
  obtain ⟨P,hP,hsmall,_hcurv⟩ := h
  let V := W.compose hr (GaugeNodeAssembly.ofNode P)
  have he : V.gauged (WeakConnectionSobolev.valueTwo q)=P.connection.two := by
    rw [SobolevGroupGauge.Data.gauged_compose,← hP,GaugeNodeAssembly.ofNode_gauged]
  exact GaugeNodeAssembly.admits hr V q D hw P.connection P.lie he hsmall

end
end YangMillsUniqueness.Gauge.AdmitsGaugeTransfer
