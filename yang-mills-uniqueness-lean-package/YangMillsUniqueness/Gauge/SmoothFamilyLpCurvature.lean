import YangMillsUniqueness.Geometry.JointSmoothGaugeTransform
import YangMillsUniqueness.Gauge.SmoothConnectionGaugeData
import YangMillsUniqueness.Analysis.ContinuousBallLp

/-!
# Genuine continuous L2 physical data for jointly smooth families

Joint spatial derivatives are the actual derivatives of parameter slices.
The resulting connection and curvature classes on the ball vary strongly
in L2. The curvature class is constructed from the actual coordinate
formula, not supplied as independent family data.
-/

namespace YangMillsUniqueness.Gauge.SmoothFamilyLpCurvature
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem smooth_at (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × Domain => A z.1 z.2 i)) (t : P) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => A t x i) := (hA i).comp (contDiff_const.prodMk contDiff_id)

theorem joint_curvature (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × Domain => A z.1 z.2 i)) (i j : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : P × Domain => CoordinateCurvature.curvature (A z.1) z.2 i j) :=
  ((JointSmoothGaugeTransform.contDiff_spatial_fderiv (fun z => A z.1 z.2 j) (hA j)
      (EuclideanSpace.basisFun (Fin 4) ℝ i)).sub
    (JointSmoothGaugeTransform.contDiff_spatial_fderiv (fun z => A z.1 z.2 i) (hA i)
      (EuclideanSpace.basisFun (Fin 4) ℝ j))).add
    ((CoordinateGauge.Calculus.contDiff_mul (hA i) (hA j)).sub
      (CoordinateGauge.Calculus.contDiff_mul (hA j) (hA i)))

theorem joint_tensor (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × Domain => A z.1 z.2 i)) :
    Continuous (fun z : P × Domain => SmoothConnectionGauge.curvatureField (A z.1) z.2) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => (joint_curvature A hA i j).continuous))

def value (c : Domain) (r : ℝ) (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × Domain => A z.1 z.2 i)) (t : P) :=
  SmoothConnectionGauge.valueLp c r (A t) (smooth_at A hA t)

def curvature (c : Domain) (r : ℝ) (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × Domain => A z.1 z.2 i)) (t : P) :=
  SmoothConnectionGauge.curvatureLp c r (A t) (smooth_at A hA t)

theorem continuous_value (c : Domain) (r : ℝ) (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × Domain => A z.1 z.2 i)) : Continuous (value c r A hA) := by
  have hF : Continuous (fun z : P × Domain => SmoothConnectionGauge.valueField (A z.1) z.2) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (hA i).continuous)
  have hc : Continuous (fun z : P × closedBall c r => SmoothConnectionGauge.valueField (A z.1) z.2.val) := by
    change Continuous ((fun z : P × Domain => SmoothConnectionGauge.valueField (A z.1) z.2) ∘
      (fun z : P × closedBall c r => (z.1,z.2.val)))
    exact hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact ContinuousBallLp.continuous_of_ae_eq c r _ hc (value c r A hA)
    (fun t => SmoothConnectionGauge.valueLp_ae c r (A t) (smooth_at A hA t))

theorem continuous_curvature (c : Domain) (r : ℝ) (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × Domain => A z.1 z.2 i)) : Continuous (curvature c r A hA) := by
  have hc : Continuous (fun z : P × closedBall c r => SmoothConnectionGauge.curvatureField (A z.1) z.2.val) := by
    change Continuous ((fun z : P × Domain => SmoothConnectionGauge.curvatureField (A z.1) z.2) ∘
      (fun z : P × closedBall c r => (z.1,z.2.val)))
    exact (joint_tensor A hA).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact ContinuousBallLp.continuous_of_ae_eq c r _ hc (curvature c r A hA)
    (fun t => SmoothConnectionGauge.curvatureLp_ae c r (A t) (smooth_at A hA t))

end
end YangMillsUniqueness.Gauge.SmoothFamilyLpCurvature
