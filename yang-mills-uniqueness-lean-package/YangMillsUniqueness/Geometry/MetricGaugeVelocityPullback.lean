import YangMillsUniqueness.Geometry.MetricGaugePairingInvariance
import YangMillsUniqueness.Gauge.OpenGaugeTestValueIdentification

/-! Exact metric velocity-expression covariance for the actual bounded
weak pullback of a compact smooth one-form test. The metric contractions,
volume and one-half two-form factor are retained in both pairings. -/

namespace YangMillsUniqueness.Geometry.MetricGaugeVelocityPullback
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric MetricPatchWeakPairing MetricPatchCovariantPairing
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) [IsFiniteMeasure (domainMeasure s.U)]
  (S : Lp (MatrixFiber rank) 2 (domainMeasure s.U)) (D : OneSpace (rank := rank) s)
  (hS : ∀ᵐ x ∂domainMeasure s.U, S x*MatrixFiber.transpose (S x)=1)

theorem expression_eq
    (f : Domain → CoefficientFiber rank) (Q : OneSpace (rank := rank) s)
    (L : TwoSpace (rank := rank) s) (P : BoundedSpace (rank := rank) s)
    (q : Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure s.U))
    (E : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure s.U))
    (χ : BoundedSpace (rank := rank) s)
    (hQ : Q =ᵐ[domainMeasure s.U] f) (hP : P =ᵐ[domainMeasure s.U] f)
    (hL : L =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (fun j : Fin 4 => WithLp.toLp 2
      (fun k : Fin 4 => fderiv ℝ (fun y => f y j) x (EuclideanSpace.single k 1))))
    (hχq : χ =ᵐ[domainMeasure s.U] HilbertArrayLp.assemble (domainMeasure s.U) 2 q)
    (hχ : χ =ᵐ[domainMeasure s.U] fun x => GaugeForcing.action (S x) (S x) (f x))
    (hE : ∀ j, E j =ᵐ[domainMeasure s.U] OpenWeakGaugeConjugation.rawGradient S D (fun x => f x j))
    (v A : OneSpace (rank := rank) s) (F : TwoSpace (rank := rank) s) :
    onePair s (FixedOrthogonalConjugation.coefficient S hS v) (HilbertArrayLp.assemble (domainMeasure s.U) 2 q)+
      curvaturePair s (TensorCurvatureTransfer.conjugate S F hS) (HilbertArrayLp.assemble (domainMeasure s.U) 2 E)
        (OpenGaugeTestCovariance.transformedConnection S D hS A) χ =
      onePair s v Q+curvaturePair s F L A P := by
  have hlow : FiniteMeasureTop.lower (domainMeasure s.U) 2 P=Q :=
    Lp.ext ((FiniteMeasureTop.lower_ae (domainMeasure s.U) 2 P).trans (hP.trans hQ.symm))
  have hq := OpenGaugeTestValueIdentification.assembled_eq S hS q χ P f hχq hχ hP
  rw [hlow] at hq
  rw [hq,MetricGaugePairingInvariance.onePair_invariant s S hS]
  unfold curvaturePair
  rw [OpenGaugeOneFormCovariance.covariance S D hS f P L E χ hP hL hE hχ A,
    MetricGaugePairingInvariance.twoPair_invariant s S hS]

end
end YangMillsUniqueness.Geometry.MetricGaugeVelocityPullback
