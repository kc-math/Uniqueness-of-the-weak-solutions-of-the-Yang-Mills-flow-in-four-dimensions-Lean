import YangMillsUniqueness.Geometry.IntrinsicMetricPatch
import YangMillsUniqueness.Spatial.NonlinearChartRestriction

/-! An open subdomain of an actual compact metric patch retains the
same chart center and compact metric window. Its Lp classes are actual
bounded restrictions, with their literal representatives. -/

namespace YangMillsUniqueness.Geometry.MetricPatchSubdomain
noncomputable section
open MeasureTheory Set Filter Spatial Spatial.WeakCoulombAlignment
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1600000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {p : M} (s : IntrinsicMetricPatch.Patch p) {W : Set Domain} (hW : IsOpen W) (hWU : W ⊆ s.U)

def patch : IntrinsicMetricPatch.Patch p where
  K := s.K
  compact := s.compact
  nonempty := s.nonempty
  compact_target := s.compact_target
  U := W
  open_patch := hW
  patch_compact := hWU.trans s.patch_compact

def mapLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp E q (domainMeasure s.U) →L[ℝ] Lp E q (domainMeasure (patch s hW hWU).U) :=
  NonlinearChartRestriction.restrictL (Measure.restrict_mono hWU le_rfl) q

theorem mapLp_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Lp E q (domainMeasure s.U)) :
    mapLp s hW hWU q A =ᵐ[domainMeasure W] A :=
  NonlinearChartRestriction.restrictL_ae (Measure.restrict_mono hWU le_rfl) q A

theorem norm_mapLp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Lp E q (domainMeasure s.U)) :
    ‖mapLp s hW hWU q A‖≤‖A‖ :=
  NonlinearChartRestriction.norm_restrict_le (Measure.restrict_mono hWU le_rfl) q A

end
end YangMillsUniqueness.Geometry.MetricPatchSubdomain
