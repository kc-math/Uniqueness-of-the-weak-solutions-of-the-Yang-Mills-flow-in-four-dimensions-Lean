import YangMillsUniqueness.Geometry.MetricGaugePairingInvariance
import YangMillsUniqueness.Geometry.MetricWeakTestTimeLimit
import YangMillsUniqueness.Gauge.OpenGaugeTestCovariance
import YangMillsUniqueness.Analysis.TemporalDistributionalEquation

/-! Exact transport of the actual separated metric weak-flow integral.
The gauge is spatial and fixed in time. Its stationary affine correction
is retained and its time integral is proved to vanish for time tests. -/

namespace YangMillsUniqueness.Geometry.MetricFixedGaugeTimeEquation
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric MetricPatchWeakPairing
open MetricPatchCovariantPairing MetricGaugePairingInvariance
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure s.U))
  (D : OneSpace (rank := rank) s)
  (hS : ∀ᵐ x ∂domainMeasure s.U, S x*MatrixFiber.transpose (S x)=1)

def offset (R : OneSpace (rank := rank) s) : OneSpace (rank := rank) s :=
  OpenGaugeTestData.logarithmicDerivative S D hS+
    FixedOrthogonalConjugation.coefficient S hS R-R

def deviation (R b : OneSpace (rank := rank) s) : OneSpace (rank := rank) s :=
  OpenGaugeTestCovariance.transformedConnection S D hS (R+b)-R

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem deviation_eq_offset (R b : OneSpace (rank := rank) s) :
    deviation s S D hS R b = offset s S D hS R+FixedOrthogonalConjugation.coefficient S hS b := by
  have hadd := (FixedOrthogonalConjugation.coefficientL S hS).map_add R b
  simp only [FixedOrthogonalConjugation.coefficientL_apply] at hadd
  change OpenGaugeTestData.logarithmicDerivative S D hS+
    FixedOrthogonalConjugation.coefficient S hS (R+b)-R=_
  rw [hadd]
  unfold offset
  abel

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem continuousOn_transformedConnection {a : ℝ → OneSpace (rank := rank) s} {T : ℝ}
    (ha : ContinuousOn a (Icc 0 T)) :
    ContinuousOn (fun t => OpenGaugeTestCovariance.transformedConnection S D hS (a t)) (Icc 0 T) := by
  exact (continuousOn_const (c := OpenGaugeTestData.logarithmicDerivative S D hS)).add
    ((FixedOrthogonalConjugation.coefficientL S hS).continuous.comp_continuousOn ha)

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem continuousOn_deviation {b : ℝ → OneSpace (rank := rank) s} {T : ℝ}
    (hb : ContinuousOn b (Icc 0 T)) (R : OneSpace (rank := rank) s) :
    ContinuousOn (fun t => deviation s S D hS R (b t)) (Icc 0 T) := by
  simp_rw [deviation_eq_offset]
  exact (continuousOn_const (c := offset s S D hS R)).add
    ((FixedOrthogonalConjugation.coefficientL S hS).continuous.comp_continuousOn hb)

variable (Q : OneSpace (rank := rank) s) (L E : TwoSpace (rank := rank) s)
  (P χ : BoundedSpace (rank := rank) s)
  (hcov : ∀ A : OneSpace (rank := rank) s,
    BoundedTestCovariantTensor.full (domainMeasure s.U) E
      (OpenGaugeTestCovariance.transformedConnection S D hS A) χ =
      TensorCurvatureTransfer.conjugate S (BoundedTestCovariantTensor.full (domainMeasure s.U) L A P) hS)

include hcov

theorem curvaturePair_invariant (F : TwoSpace (rank := rank) s) (A : OneSpace (rank := rank) s) :
    curvaturePair s (TensorCurvatureTransfer.conjugate S F hS) E
      (OpenGaugeTestCovariance.transformedConnection S D hS A) χ = curvaturePair s F L A P := by
  unfold curvaturePair
  rw [hcov A]
  exact twoPair_invariant s S hS F _

theorem timeIntegrand_eq (b a : ℝ → OneSpace (rank := rank) s)
    (F : ℝ → TwoSpace (rank := rank) s) (Z : OneSpace (rank := rank) s) (θ : ℝ → ℝ) (t : ℝ) :
    MetricWeakTestTimeLimit.timeIntegrand s
      (fun τ => Z+FixedOrthogonalConjugation.coefficient S hS (b τ))
      (fun τ => OpenGaugeTestCovariance.transformedConnection S D hS (a τ))
      (fun τ => TensorCurvatureTransfer.conjugate S (F τ) hS)
      (FixedOrthogonalConjugation.coefficient S hS Q) E χ θ t =
      MetricWeakTestTimeLimit.timeIntegrand s b a F Q L P θ t+
        onePair s Z (FixedOrthogonalConjugation.coefficient S hS Q)*deriv θ t := by
  unfold MetricWeakTestTimeLimit.timeIntegrand
  rw [onePair_add_left,onePair_invariant s S hS,
    curvaturePair_invariant s S D hS L E P χ hcov]
  ring

theorem integral_eq {b a : ℝ → OneSpace (rank := rank) s}
    {F : ℝ → TwoSpace (rank := rank) s} {T : ℝ} (hT : 0 ≤ T)
    (hb : ContinuousOn b (Icc 0 T)) (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (Z : OneSpace (rank := rank) s) {θ : ℝ → ℝ} (hθ : Model.IsTimeTest T θ) :
    (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand s
      (fun τ => Z+FixedOrthogonalConjugation.coefficient S hS (b τ))
      (fun τ => OpenGaugeTestCovariance.transformedConnection S D hS (a τ))
      (fun τ => TensorCurvatureTransfer.conjugate S (F τ) hS)
      (FixedOrthogonalConjugation.coefficient S hS Q) E χ θ t) =
      ∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand s b a F Q L P θ t := by
  have hθ₁ : ContDiff ℝ 1 θ := hθ.1.of_le (by simp)
  have hi := MetricWeakTestTimeLimit.timeIntegrand_integrable s hb ha hF Q L P hθ₁
  have hz : IntegrableOn
      (fun t => onePair s Z (FixedOrthogonalConjugation.coefficient S hS Q)*deriv θ t) (Icc 0 T) :=
    (continuous_const.mul hθ₁.continuous_deriv_one).integrableOn_Icc
  simp_rw [timeIntegrand_eq s S D hS Q L E P χ hcov]
  rw [integral_add hi hz,integral_const_mul,
    TemporalDistributionalEquation.integral_time_test_derivative hT hθ,mul_zero,add_zero]

theorem equation_iff {b a : ℝ → OneSpace (rank := rank) s}
    {F : ℝ → TwoSpace (rank := rank) s} {T : ℝ} (hT : 0 ≤ T)
    (hb : ContinuousOn b (Icc 0 T)) (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (Z : OneSpace (rank := rank) s) {θ : ℝ → ℝ} (hθ : Model.IsTimeTest T θ) :
    ((∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand s
      (fun τ => Z+FixedOrthogonalConjugation.coefficient S hS (b τ))
      (fun τ => OpenGaugeTestCovariance.transformedConnection S D hS (a τ))
      (fun τ => TensorCurvatureTransfer.conjugate S (F τ) hS)
      (FixedOrthogonalConjugation.coefficient S hS Q) E χ θ t) = 0) ↔
      ((∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand s b a F Q L P θ t) = 0) := by
  rw [integral_eq s S D hS Q L E P χ hcov hT hb ha hF Z hθ]

end
end YangMillsUniqueness.Geometry.MetricFixedGaugeTimeEquation
