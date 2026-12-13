import YangMillsUniqueness.Spatial.LocalChartCompactTestLp

/-! The same actual local inverse-chart test has compatible bounded
and L2 values, proper Lie membership and a fixed compact physical support.
Its covariant exterior derivative recovers the original test exactly. -/

namespace YangMillsUniqueness.Spatial.LocalChartCompactTestCovariance
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open LocalChartCompactTestLp
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (w : Window2)
  (hi : ContDiffOn ℝ (⊤ : ℕ∞) w.chart.symm w.chart.target)
  {c : Domain} {r : ℝ} (hw : w.toWindow.image⊆ball c r)
  (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
  (hs : tsupport φ⊆w.U) (v : CoefficientFiber rank)

theorem source_compatible : sourceValue w hi (c := c) (r := r) φ hφ hc hs v 2 =ᵐ[domainMeasure (ball c r)]
    sourceValue w hi (c := c) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞) :=
  (sourceValue_ae w hi (c := c) (r := r) φ hφ hc hs v 2).trans
    (sourceValue_ae w hi (c := c) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞)).symm

theorem image_compact {L : Set Domain} (hL : IsCompact L) (hLU : L⊆w.U) : IsCompact (w.chart '' L) :=
  hL.image_of_continuousOn (w.chart.continuousOn.mono (hLU.trans w.patch_source))

include hw in
theorem image_subset_physical {L : Set Domain} (hLU : L⊆w.U) : w.chart '' L⊆ball c r :=
  (image_mono hLU).trans hw

include hc in
theorem field_support {L : Set Domain} (hφL : tsupport φ⊆L) (hLU : L⊆w.U) :
    tsupport (LocalChartCompactOneForm.field w.chart φ v)⊆w.chart '' L :=
  (LocalChartCompactOneForm.support_subset w.chart φ hc (hφL.trans (hLU.trans w.patch_source)) v).trans (image_mono hφL)

theorem source_mem_lie (G : ClosedMatrixGroup rank) (hv : ∀ a,v a∈G.lie)
    (p : ℝ≥0∞) [Fact (1≤p)] : ∀ᵐ x ∂domainMeasure (ball c r),∀ i,
    sourceValue w hi (c := c) (r := r) φ hφ hc hs v p x i∈G.lie := by
  filter_upwards [sourceValue_ae w hi (c := c) (r := r) φ hφ hc hs v p] with x he
  rw [he]
  exact LocalChartCompactOneForm.mem_lie w.chart G φ v hv x

theorem source_value_support {L : Set Domain} (hφL : tsupport φ⊆L) (hLU : L⊆w.U)
    (p : ℝ≥0∞) [Fact (1≤p)] : ∀ᵐ x ∂domainMeasure (ball c r),x∉w.chart '' L →
    sourceValue w hi (c := c) (r := r) φ hφ hc hs v p x=0 := by
  filter_upwards [sourceValue_ae w hi (c := c) (r := r) φ hφ hc hs v p] with x he
  intro hn
  rw [he]
  exact image_eq_zero_of_notMem_tsupport (fun ht => hn (field_support w φ hc v hφL hLU ht))

theorem source_derivative_support {L : Set Domain} (hφL : tsupport φ⊆L) (hLU : L⊆w.U) :
    ∀ᵐ x ∂domainMeasure (ball c r),x∉w.chart '' L →sourceDerivative w hi (c := c) (r := r) φ hφ hc hs v x=0 :=
  CompactSmoothOneFormLp.derivative_support (domainMeasure (ball c r))
    (LocalChartCompactOneForm.field w.chart φ v) (smooth_component w hi φ hφ hc hs v)
    (compact_support w φ hc hs v) (field_support w φ hc v hφL hLU)

theorem covariant_roundtrip (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    BoundedTestCovariantTensor.full w.sourceMeasure (targetDerivative w φ hφ hc v)
      (C2ChartOneForm.valueL w hw 2 (by norm_num) A) (targetValue w φ hφ hc v (⊤ : ℝ≥0∞)) =
    C2ChartOneForm.principalPull w hw (BoundedTestCovariantTensor.full (domainMeasure (ball c r))
      (sourceDerivative w hi (c := c) (r := r) φ hφ hc hs v) A
      (sourceValue w hi (c := c) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞))) := by
  have h := C2ChartCovariantTensor.covariance w hw
    (sourceDerivative w hi (c := c) (r := r) φ hφ hc hs v) A
    (sourceValue w hi (c := c) (r := r) φ hφ hc hs v 2)
    (sourceValue w hi (c := c) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞))
    (source_compatible w hi φ hφ hc hs v)
  rw [gradient_roundtrip w hi hw φ hφ hc hs v,
    bounded_roundtrip w hi hw φ hφ hc hs v] at h
  exact h

end
end YangMillsUniqueness.Spatial.LocalChartCompactTestCovariance
