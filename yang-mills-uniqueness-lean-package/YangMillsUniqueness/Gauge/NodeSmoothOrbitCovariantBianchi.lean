import YangMillsUniqueness.Gauge.NodeSmoothOrbitCurvatureRegularity
import YangMillsUniqueness.Geometry.CoordinateBianchi

/-! The actual L2 covariant curvature derivatives constructed on the
same composed weak gauge orbit obey the pointwise cyclic Bianchi identity.
The proof conjugates the genuine smooth source Bianchi identity using
the actual bounded gauge action. -/

namespace YangMillsUniqueness.Gauge.NodeSmoothOrbitCovariantBianchi
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment NodeSmoothOrbitCurvatureRegularity
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}
  (P : DiscreteRelativeGenerator.Node G b r) (R : SobolevGroupGauge.Data G b r)
  (B : MatrixConnection rank) (hB : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
local notation "μ" => domainMeasure (ball b r)

theorem covariant_ae (i j : Fin 4) : ∀ᵐ x ∂μ,∀ k,NodeSmoothOrbitCurvatureRegularity.covariant P R B hB i j x k=
    MatrixFiber.transpose (WeakOrthogonalProduct.value (inverseValue R) P.gauge.val P.orthogonal.property x)*
      CoordinateCovariant.derivative B (fun y => CoordinateCurvature.curvature B y i j) x k*
      WeakOrthogonalProduct.value (inverseValue R) P.gauge.val P.orthogonal.property x :=
  WeakCovariantGauge.covariant_ae B hB (fun y => CoordinateCurvature.curvature B y i j)
    (CoordinateCovariant.contDiff_curvature B hB i j)
    (WeakOrthogonalProduct.value (inverseValue R) P.gauge.val P.orthogonal.property)
    (WeakOrthogonalProduct.orthogonal (inverseValue R) P.gauge.val (inverse_orthogonal R) P.orthogonal.property)

theorem cyclic (i j k : Fin 4) : ∀ᵐ x ∂μ,
    NodeSmoothOrbitCurvatureRegularity.covariant P R B hB j k x i+
    NodeSmoothOrbitCurvatureRegularity.covariant P R B hB k i x j+
    NodeSmoothOrbitCurvatureRegularity.covariant P R B hB i j x k=0 := by
  filter_upwards [covariant_ae P R B hB j k,covariant_ae P R B hB k i,covariant_ae P R B hB i j] with x h1 h2 h3
  rw [h1 i,h2 j,h3 k,←add_mul,←mul_add,←add_mul,←mul_add,CoordinateBianchi.bianchi B hB x i j k,mul_zero,zero_mul]

end
end YangMillsUniqueness.Gauge.NodeSmoothOrbitCovariantBianchi
