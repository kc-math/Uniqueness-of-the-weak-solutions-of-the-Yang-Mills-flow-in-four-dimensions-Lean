import YangMillsUniqueness.Geometry.MetricGaugePairingInvariance
import YangMillsUniqueness.Gauge.FixedRoughGaugeTimeTransport

/-! The actual local metric-volume energy and velocity dissipation
are preserved by a fixed rough frame. Interval integrability follows
from the genuine L2 velocity and the constructed metric operator bound. -/

namespace YangMillsUniqueness.Geometry.MetricRoughGaugeDissipation
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric MetricPatchWeakPairing
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure s.U))
  (hS : ∀ᵐ x ∂domainMeasure s.U, S x*MatrixFiber.transpose (S x)=1)

theorem velocity_pair_invariant (v w : OneSpace (V := MatrixFiber rank) s) :
    onePair s (FixedRoughGaugeTimeTransport.linear S hS v)
      (FixedRoughGaugeTimeTransport.linear S hS w)=onePair s v w :=
  MetricGaugePairingInvariance.onePair_invariant s (FixedOrthogonalConjugationInverse.inverseValue S)
    (FixedOrthogonalConjugationInverse.inverse_orthogonal S hS) v w

theorem curvature_pair_invariant (F H : TwoSpace (V := MatrixFiber rank) s) :
    twoPair s (FixedOrthogonalConjugationInverse.tensor S hS F)
      (FixedOrthogonalConjugationInverse.tensor S hS H)=twoPair s F H :=
  MetricGaugePairingInvariance.twoPair_invariant s (FixedOrthogonalConjugationInverse.inverseValue S)
    (FixedOrthogonalConjugationInverse.inverse_orthogonal S hS) F H

theorem velocity_energy_integrable {v : ℝ → OneSpace (V := MatrixFiber rank) s} {T : ℝ}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    IntegrableOn (fun t => onePair s (v t) (v t)) (Icc 0 T) := by
  have hi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  apply (hi.const_mul (oneBound (V := MatrixFiber rank) s)).mono'
  · exact hv.aestronglyMeasurable.inner
      ((oneOperator s).continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
  · exact Eventually.of_forall fun t => by
      simpa only [pow_two,mul_assoc] using one_norm_le s (v t) (v t)

theorem weighted_velocity_integrable {v : ℝ → OneSpace (V := MatrixFiber rank) s} {T : ℝ}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) {η : ℝ → ℝ}
    (hη : ContinuousOn η (Icc 0 T)) :
    IntegrableOn (fun t => onePair s (v t) (v t)*η t) (Icc 0 T) :=
  (velocity_energy_integrable s hv).mul_continuousOn hη isCompact_Icc

theorem weighted_dissipation_eq {v : ℝ → OneSpace (V := MatrixFiber rank) s} {T : ℝ} (η : ℝ → ℝ) :
    (∫ t in Icc 0 T, onePair s (FixedRoughGaugeTimeTransport.linear S hS (v t))
      (FixedRoughGaugeTimeTransport.linear S hS (v t))*η t)=
      ∫ t in Icc 0 T, onePair s (v t) (v t)*η t := by
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by dsimp only; rw [velocity_pair_invariant s S hS]

theorem weighted_curvature_energy_eq {F : ℝ → TwoSpace (V := MatrixFiber rank) s} {T : ℝ} (η : ℝ → ℝ) :
    (∫ t in Icc 0 T, twoPair s (FixedOrthogonalConjugationInverse.tensor S hS (F t))
      (FixedOrthogonalConjugationInverse.tensor S hS (F t))*η t)=
      ∫ t in Icc 0 T, twoPair s (F t) (F t)*η t := by
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by dsimp only; rw [curvature_pair_invariant s S hS]

end
end YangMillsUniqueness.Geometry.MetricRoughGaugeDissipation
