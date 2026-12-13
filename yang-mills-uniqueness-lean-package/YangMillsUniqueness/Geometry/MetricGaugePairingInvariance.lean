import YangMillsUniqueness.Geometry.MetricPatchCovariantPairing
import YangMillsUniqueness.Gauge.FixedOrthogonalConjugation

/-! Actual metric-volume L2 pairings are invariant under the same fixed
measurable orthogonal gauge on both factors. The metric contractions and
the half-ordered two-form normalization are retained. -/

namespace YangMillsUniqueness.Geometry.MetricGaugePairingInvariance
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric MetricPatchWeakPairing
open scoped Bundle ContDiff Topology BigOperators ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem inner_conjugate {S : MatrixFiber rank}
    (hS : S * MatrixFiber.transpose S = 1) (a b : MatrixFiber rank) :
    inner ℝ (MatrixFiber.transpose S*a*S) (MatrixFiber.transpose S*b*S) = inner ℝ a b := by
  rw [MatrixFiber.inner_mul_right,
    mul_assoc (MatrixFiber.transpose S*b) S (MatrixFiber.transpose S), hS, mul_one,
    MatrixFiber.inner_mul_left, MatrixFiber.transpose_transpose,
    ← mul_assoc S (MatrixFiber.transpose S) b, hS, one_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure s.U))
  (hS : ∀ᵐ x ∂domainMeasure s.U, S x*MatrixFiber.transpose (S x)=1)

theorem onePair_invariant (A B : OneSpace (V := MatrixFiber rank) s) :
    onePair s (FixedOrthogonalConjugation.coefficient S hS A)
      (FixedOrthogonalConjugation.coefficient S hS B) = onePair s A B := by
  rw [one_eq_integral, one_eq_integral]
  apply integral_congr_ae
  filter_upwards [FixedOrthogonalConjugation.coefficient_ae S hS A,
    FixedOrthogonalConjugation.coefficient_ae S hS B, hS] with x ha hb hs
  dsimp only [oneIntegrand]
  rw [ha,hb]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [GaugeForcing.action_apply, GaugeForcing.action_apply, inner_conjugate hs]

theorem twoPair_invariant (F H : TwoSpace (V := MatrixFiber rank) s) :
    twoPair s (TensorCurvatureTransfer.conjugate S F hS)
      (TensorCurvatureTransfer.conjugate S H hS) = twoPair s F H := by
  rw [two_eq_integral,two_eq_integral]
  apply integral_congr_ae
  filter_upwards [TensorCurvatureTransfer.conjugate_ae S F hS,
    TensorCurvatureTransfer.conjugate_ae S H hS, hS] with x hf hh hs
  dsimp only [twoIntegrand]
  rw [hf,hh]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [TensorCurvatureTransfer.action_apply, TensorCurvatureTransfer.action_apply, inner_conjugate hs]

theorem onePair_add_left (A B Q : OneSpace (V := MatrixFiber rank) s) :
    onePair s (A+B) Q = onePair s A Q+onePair s B Q := by
  exact inner_add_left _ _ _

end
end YangMillsUniqueness.Geometry.MetricGaugePairingInvariance
