import YangMillsUniqueness.Geometry.MetricWeakTestTimeLimit
import YangMillsUniqueness.Analysis.TemporalDistributionalEquation

/-! Adding the actual stationary reference to the temporal coefficient
preserves the metric separated weak-flow integral. Its fixed pairing is
retained until the compact time test makes its integral vanish. -/

namespace YangMillsUniqueness.Geometry.MetricStationaryReference
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric MetricPatchWeakPairing MetricPatchCovariantPairing
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

theorem integral_add_reference {b a : ℝ → OneSpace (rank := rank) s}
    {F : ℝ → TwoSpace (rank := rank) s} {T : ℝ} (hT : 0 ≤ T)
    (hb : ContinuousOn b (Icc 0 T)) (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (Q : OneSpace (rank := rank) s) (D : TwoSpace (rank := rank) s) (P : BoundedSpace (rank := rank) s)
    (R : OneSpace (rank := rank) s) {θ : ℝ → ℝ} (hθ : Model.IsTimeTest T θ) :
    (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand s (fun τ => R+b τ) a F Q D P θ t)=
      ∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand s b a F Q D P θ t := by
  have hθ₁ : ContDiff ℝ 1 θ := hθ.1.of_le (by simp)
  have hi := MetricWeakTestTimeLimit.timeIntegrand_integrable s hb ha hF Q D P hθ₁
  have hz : IntegrableOn (fun t => onePair s R Q*deriv θ t) (Icc 0 T) :=
    (continuous_const.mul hθ₁.continuous_deriv_one).integrableOn_Icc
  have he (t : ℝ) : MetricWeakTestTimeLimit.timeIntegrand s (fun τ => R+b τ) a F Q D P θ t=
      MetricWeakTestTimeLimit.timeIntegrand s b a F Q D P θ t+onePair s R Q*deriv θ t := by
    unfold MetricWeakTestTimeLimit.timeIntegrand
    dsimp only
    rw [show onePair s (R+b t) Q=onePair s R Q+onePair s (b t) Q from inner_add_left _ _ _]
    ring
  simp_rw [he]
  rw [integral_add hi hz,integral_const_mul,TemporalDistributionalEquation.integral_time_test_derivative hT hθ,
    mul_zero,add_zero]

end
end YangMillsUniqueness.Geometry.MetricStationaryReference
