import YangMillsUniqueness.Spatial.BoundedCriticalFieldAlgebra
import YangMillsUniqueness.Spatial.WeakConnectionSobolev
import YangMillsUniqueness.Gauge.SmoothConnectionGaugeData

/-!
# Actual H1 data and curvature of the same smooth physical connection

Smooth C1 coefficients supply the actual L2 value/gradient (r := r) classes and
weak derivative. The assembled value and genuine Sobolev curvature are
identified with the existing smooth physical classes, without a separate
curvature or derivative identification premise.
-/

namespace YangMillsUniqueness.Spatial.SmoothH1ConnectionData
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BoundedCriticalFieldAlgebra
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ}

def values (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) :
    WeakNormalBallTrace.Values (rank := rank) c r :=
  fun i => BoundedCriticalFieldAlgebra.valueTwo (r := r) c (ofSmooth c (fun x => A x i) (hA i))

def gradient (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) :
    WeakNormalBallTrace.Gradients (rank := rank) c r :=
  fun i => gradientTwo c (ofSmooth c (fun x => A x i) (hA i))

theorem weak_gradient (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (i : Fin 4) :
    WeakGradient (ball c r) (values (r := r) c A hA i) (gradient (r := r) c A hA i) :=
  weak_gradient_two c (ofSmooth c (fun x => A x i) (hA i))

theorem values_ae (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (i : Fin 4) :
    values (r := r) c A hA i =ᵐ[domainMeasure (ball c r)] fun x => A x i :=
  (BoundedCriticalFieldAlgebra.valueTwo_ae (r := r) c _).trans (ofSmooth_value_ae c _ _)

theorem gradient_ae (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (i : Fin 4) :
    gradient (r := r) c A hA i =ᵐ[domainMeasure (ball c r)] BallPoincare.coordinateGradient (fun x => A x i) :=
  (gradientTwo_ae c _).trans (ofSmooth_gradient_ae (r := r) c _ _)

def valueTwo (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  WeakConnectionSobolev.valueTwo (values (r := r) c A hA)

theorem valueTwo_ae (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) :
    valueTwo (r := r) c A hA =ᵐ[domainMeasure (ball c r)] Gauge.SmoothConnectionGauge.valueField A := by
  filter_upwards [WeakConnectionSobolev.valueTwo_ae (values (r := r) c A hA),
    ae_all_iff.mpr (values_ae (r := r) c A hA)] with x ha hi
  exact ha.trans (PiLp.ext hi)

theorem valueTwo_eq (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) :
    valueTwo (r := r) c A (fun i => (hA i).of_le (by simp))=Gauge.SmoothConnectionGauge.valueLp c r A hA := by
  apply Lp.ext
  exact (valueTwo_ae (r := r) c A _).trans (Gauge.SmoothConnectionGauge.valueLp_ae c r A hA).symm

theorem valueFour_ae (hr : 0 < r) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) :
    WeakConnectionSobolev.valueFour c hr (values (r := r) c A hA) (gradient (r := r) c A hA) (weak_gradient (r := r) c A hA)
      =ᵐ[domainMeasure (ball c r)] Gauge.SmoothConnectionGauge.valueField A := by
  filter_upwards [WeakConnectionSobolev.valueFour_ae c hr (values (r := r) c A hA)
      (gradient (r := r) c A hA) (weak_gradient (r := r) c A hA),ae_all_iff.mpr (values_ae (r := r) c A hA)] with x ha hi
  exact ha.trans (PiLp.ext hi)

theorem curvature_eq (hr : 0 < r) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) :
    WeakConnectionSobolev.curvature c hr
      (values (r := r) c A (fun i => (hA i).of_le (by simp)))
      (gradient (r := r) c A (fun i => (hA i).of_le (by simp)))
      (weak_gradient (r := r) c A (fun i => (hA i).of_le (by simp))) =
      Gauge.SmoothConnectionGauge.curvatureLp c r A hA := by
  apply Lp.ext
  filter_upwards [HilbertCurvature.curvature_ae_coordinate A
      (WeakConnectionSobolev.valueFour c hr (values (r := r) c A _) (gradient (r := r) c A _) (weak_gradient (r := r) c A _))
      (gradient (r := r) c A _) (valueFour_ae c hr A _) (gradient_ae (r := r) c A _),
    Gauge.SmoothConnectionGauge.curvatureLp_ae c r A hA] with x hc hs
  rw [hs]
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  exact hc i j

end
end YangMillsUniqueness.Spatial.SmoothH1ConnectionData
