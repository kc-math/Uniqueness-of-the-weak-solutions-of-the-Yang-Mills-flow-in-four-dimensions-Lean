import YangMillsUniqueness.Spatial.CompactChartOperator

/-! Evaluation, almost-everywhere identification and norm control for
the already constructed continuous Lp chart multiplier. Stating these
at the operator level avoids expanding its linearity proof at each use. -/

namespace YangMillsUniqueness.Spatial.CompactChartOperator
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment NonlinearChartMeasure
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  (w : Window) (F : Domain → V →L[ℝ] W) (hF : ContinuousOn F w.chart.source)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem multiplyL_apply (q : Lp V p w.sourceMeasure) :
    multiplyL w F hF p q = multiply w F hF p q := rfl

theorem multiplyL_ae (q : Lp V p w.sourceMeasure) :
    multiplyL w F hF p q =ᵐ[w.sourceMeasure] fun x => F x (q x) := by
  rw [multiplyL_apply]
  exact multiply_ae w F hF p q

theorem norm_multiplyL_le (q : Lp V p w.sourceMeasure) :
    ‖multiplyL w F hF p q‖ ≤ bound w F*‖q‖ := by
  rw [multiplyL_apply]
  exact norm_multiply_le w F hF p q

end
end YangMillsUniqueness.Spatial.CompactChartOperator
