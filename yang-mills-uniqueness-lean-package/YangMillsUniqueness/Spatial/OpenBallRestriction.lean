import YangMillsUniqueness.Spatial.NonlinearChartRestriction
import YangMillsUniqueness.Spatial.WeakGradientOpenLocalization
import YangMillsUniqueness.Spatial.WeakCurlOpenLocalization
import YangMillsUniqueness.Spatial.WeakCurvatureLimit

/-! Actual bounded restriction maps from a coordinate patch to an
interior ball, with literal representatives and weak derivative/curvature
equations. No extension across the boundary is used. -/

namespace YangMillsUniqueness.Spatial.OpenBallRestriction
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment WeakExterior
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {U : Set Domain} {c : Domain} {r : ℝ} (hBU : ball c r ⊆ U)

include hBU in
theorem measure_le : domainMeasure (ball c r) ≤ domainMeasure U := Measure.restrict_mono hBU le_rfl

def map {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp V p (domainMeasure U) →L[ℝ] Lp V p (domainMeasure (ball c r)) :=
  NonlinearChartRestriction.restrictL (measure_le hBU) p

theorem map_ae {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Lp V p (domainMeasure U)) :
    map hBU p A =ᵐ[domainMeasure (ball c r)] A := NonlinearChartRestriction.restrictL_ae (measure_le hBU) p A

theorem norm_map_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Lp V p (domainMeasure U)) : ‖map hBU p A‖≤‖A‖ :=
  NonlinearChartRestriction.norm_restrict_le (measure_le hBU) p A

theorem enorm_map {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Lp V p (domainMeasure U)) :
    ‖map hBU p A‖ₑ=eLpNorm A p (domainMeasure (ball c r)) :=
  Lp.enorm_toLp ((Lp.memLp A).mono_measure (measure_le hBU))

include hBU in
theorem transfer_ae {P : Domain → Prop} (h : ∀ᵐ x ∂domainMeasure U, P x) :
    ∀ᵐ x ∂domainMeasure (ball c r), P x := h.filter_mono (ae_mono (measure_le hBU))

theorem weakGradient {rank : ℕ}
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U q D) : WeakGradient (ball c r) (map hBU 2 q) (map hBU 2 D) :=
  SmoothWeakGradient.weakGradient_congr (WeakGradientOpenLocalization.restrict hw hBU)
    (map_ae hBU 2 q).symm (map_ae hBU 2 D).symm

theorem weakCurvature {rank : ℕ}
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U))
    (hw : WeakCurvature U A F) : WeakCurvature (ball c r) (map hBU 2 A) (map hBU 2 F) :=
  (WeakCurlOpenLocalization.curvature_restrict hw hBU).congr (map_ae hBU 2 A).symm (map_ae hBU 2 F).symm

end
end YangMillsUniqueness.Spatial.OpenBallRestriction
