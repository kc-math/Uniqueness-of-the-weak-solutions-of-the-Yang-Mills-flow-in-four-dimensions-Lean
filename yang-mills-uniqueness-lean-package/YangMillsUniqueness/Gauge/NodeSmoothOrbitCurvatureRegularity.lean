import YangMillsUniqueness.Gauge.SmoothOrbitCovariant
import YangMillsUniqueness.Gauge.GaugeNodeAssembly
import YangMillsUniqueness.Spatial.CurvatureScalarTestForms

/-! The actual curvature of a Coulomb node on a genuine smooth gauge
orbit has spatial H1 components and actual L2 covariant derivatives.
The inverse source gauge and node gauge are the same W1,2 gauges already
provided. Weak-curvature uniqueness identifies the actual node curvature;
no physical-H1 or curvature-H1 hypothesis is inserted. -/

namespace YangMillsUniqueness.Gauge.NodeSmoothOrbitCurvatureRegularity
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakCovariantGauge WeakNeumannSolver
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}
  (P : DiscreteRelativeGenerator.Node G b r) (R : SobolevGroupGauge.Data G b r)
  (B : MatrixConnection rank) (hB : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
  (hImage : R.gauged P.physical=SmoothConnectionGauge.valueLp b r B hB)
local notation "μ" => domainMeasure (ball b r)

def inverseValue : Lp (MatrixFiber rank) 2 μ := WeakOrthogonalTangent.transposeValue R.value.val
def inverseGradient : Lp (CoefficientFiber rank) 2 μ := WeakOrthogonalTangent.transposeGradient R.derivative

theorem inverse_orthogonal : ∀ᵐ x ∂μ,inverseValue R x*MatrixFiber.transpose (inverseValue R x)=1 :=
  WeakGaugeComposition.inverse_orthogonal R.value.val R.orthogonal

theorem inverse_weak_gradient : WeakGradient (ball b r) (inverseValue R) (inverseGradient R) :=
  WeakOrthogonalTangent.weakGradient_transpose R.value.val R.derivative R.weak_gradient

include hImage in
theorem physical_eq (hr : 0<r) : P.physical=SmoothConnectionGauge.gauged B hB
    (inverseValue R) (inverseGradient R) (inverse_orthogonal R) := by
  have he := WeakGaugeComposition.gauged_inverse R.value.val R.orthogonal hr P.physical R.derivative R.weak_gradient
  have hi : SobolevConnectionGauge.gauged P.physical R.value.val R.derivative R.orthogonal=
      SmoothConnectionGauge.valueLp b r B hB := hImage
  rw [hi] at he
  exact he.symm

include hImage in
theorem target_eq (hr : 0<r) : SobolevConnectionGauge.gauged
    (SmoothConnectionGauge.gauged B hB (inverseValue R) (inverseGradient R) (inverse_orthogonal R))
    P.gauge.val P.derivative P.orthogonal.property=P.connection.two := by
  rw [←physical_eq P R B hB hImage hr]
  exact GaugeNodeAssembly.ofNode_gauged P

include hImage in
theorem curvature_eq (hr : 0<r) : P.connection.curvature=TensorCurvatureTransfer.conjugate P.gauge.val
    (SmoothConnectionGauge.gaugedCurvature B hB (inverseValue R) (inverse_orthogonal R)) P.orthogonal.property := by
  have he := SmoothOrbitCurvature.weakCurvature_gauged hr B hB (inverseValue R) P.gauge.val
    (inverseGradient R) P.derivative (inverse_weak_gradient R) P.weak_gradient
    (inverse_orthogonal R) P.orthogonal.property
  rw [target_eq P R B hB hImage hr] at he
  exact WeakExterior.weakCurvature_unique _ _ _ (P.connection.weak_curvature hr) he

def covariant (i j : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  SmoothOrbitCovariant.derivative B hB (inverseValue R) P.gauge.val (inverse_orthogonal R) P.orthogonal.property i j

theorem norm_covariant (i j : Fin 4) : ‖covariant P R B hB i j‖=
    ‖SmoothConnectionGauge.valueLp b r
      (covariantCoefficients B (fun x => CoordinateCurvature.curvature B x i j))
      (smooth_covariantCoefficients B hB _ (CoordinateCovariant.contDiff_curvature B hB i j))‖ :=
  SmoothOrbitCovariant.norm_derivative B hB (inverseValue R) P.gauge.val (inverse_orthogonal R) P.orthogonal.property i j

include hImage in
theorem hasCovariantGradient (hr : 0<r) (i j : Fin 4) : HasCovariantGradient (ball b r) P.connection.two
    (fun x => P.connection.curvature x i j) (covariant P R B hB i j) := by
  have he := SmoothOrbitCovariant.hasCovariantGradient B hB (inverseValue R) P.gauge.val
    (inverse_orthogonal R) P.orthogonal.property hr (inverseGradient R) P.derivative
    (inverse_weak_gradient R) P.weak_gradient i j
  rw [target_eq P R B hB hImage hr,←curvature_eq P R B hB hImage hr] at he
  exact he

def component (i j : Fin 4) : Lp (MatrixFiber rank) 2 μ :=
  CurvatureScalarTestForms.tensorCoefficient b r i j P.connection.curvature

theorem component_ae (i j : Fin 4) : component P i j =ᵐ[μ] fun x => P.connection.curvature x i j :=
  CurvatureScalarTestForms.tensorCoefficient_ae b r i j _

include hImage in
theorem exists_gradient (hr : 0<r) (i j : Fin 4) : ∃ E : Lp (CoefficientFiber rank) 2 μ,
    WeakGradient (ball b r) (component P i j) E ∧
    ∀ᵐ x ∂μ,E x+coefficientBracket (P.connection.two x) (component P i j x)=covariant P R B hB i j x := by
  obtain ⟨E,hw,he⟩ := SmoothOrbitCovariant.exists_weakGradient B hB (inverseValue R) P.gauge.val
    (inverse_orthogonal R) P.orthogonal.property hr (inverseGradient R) P.derivative
    (inverse_weak_gradient R) P.weak_gradient i j
  rw [target_eq P R B hB hImage hr,←curvature_eq P R B hB hImage hr] at he
  rw [←curvature_eq P R B hB hImage hr] at hw
  refine ⟨E,SmoothWeakGradient.weakGradient_congr hw (component_ae P i j).symm (EventuallyEq.refl _ _),?_⟩
  filter_upwards [he,component_ae P i j] with x hx hc
  rw [hc]
  exact hx

include hImage in
theorem component_memLp_four (hr : 0<r) (i j : Fin 4) : MemLp (component P i j) 4 μ := by
  obtain ⟨E,hw,_he⟩ := exists_gradient P R B hB hImage hr i j
  exact WeakBallCritical.memLp_four b hr _ E hw

end
end YangMillsUniqueness.Gauge.NodeSmoothOrbitCurvatureRegularity
