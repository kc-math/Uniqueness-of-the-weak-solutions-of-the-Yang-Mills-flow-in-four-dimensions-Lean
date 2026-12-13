import YangMillsUniqueness.Gauge.WeakCovariantGauge
import YangMillsUniqueness.Spatial.WeakGradientOpenLocalization

/-! A smooth adjoint test conjugated by an actual W1,2 orthogonal gauge
has the literal weak derivative on every open Euclidean domain. The
proved ball identity is restricted and patched; no ball shape, stronger
gauge regularity or derivative of a physical connection is assumed. -/

namespace YangMillsUniqueness.Gauge.OpenWeakGaugeConjugation
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNeumannSolver
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain}

def rawValue (S : Domain → MatrixFiber rank) (φ : Domain → MatrixFiber rank) (x : Domain) : MatrixFiber rank :=
  MatrixFiber.transpose (S x)*φ x*S x

def rawGradient (S : Domain → MatrixFiber rank) (D : Domain → CoefficientFiber rank)
    (φ : Domain → MatrixFiber rank) (x : Domain) : CoefficientFiber rank :=
  WithLp.toLp 2 (fun i : Fin 4 =>
    MatrixFiber.transpose (S x)*fderiv ℝ φ x (EuclideanSpace.single i 1)*S x-
      ⁅MatrixFiber.transpose (S x)*D x i,rawValue S φ x⁆)

theorem weakGradient (hU : IsOpen U)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1)
    (φ : Domain → MatrixFiber rank) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    WeakGradient U (rawValue S φ) (rawGradient S D φ) := by
  apply WeakGradientOpenLocalization.of_open_neighborhoods
  intro x hx
  obtain ⟨r,hr,hBU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  refine ⟨ball x r,isOpen_ball,mem_ball_self hr,?_⟩
  have hμ : domainMeasure (ball x r) ≤ domainMeasure U := Measure.restrict_mono hBU le_rfl
  have hq := (Lp.memLp S).mono_measure hμ
  have hd := (Lp.memLp D).mono_measure hμ
  let Sv := hq.toLp S
  let Dv := hd.toLp D
  have hSv : ∀ᵐ y ∂domainMeasure (ball x r), Sv y*MatrixFiber.transpose (Sv y)=1 := by
    filter_upwards [hq.coeFn_toLp,hS.filter_mono (ae_mono hμ)] with y he ho
    change Sv y=S y at he
    rwa [he]
  have hwv : WeakGradient (ball x r) Sv Dv :=
    SmoothWeakGradient.weakGradient_congr (WeakGradientOpenLocalization.restrict hw hBU)
      hq.coeFn_toLp.symm hd.coeFn_toLp.symm
  let A : MatrixConnection rank := fun _ _ => 0
  have hA : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun y => A y j) := fun _ => contDiff_const
  have hlocal := WeakCovariantGauge.hasCovariantGradient hr A hA φ hφ Sv Dv hwv hSv
  apply SmoothWeakGradient.weakGradient_congr hlocal
  · filter_upwards [WeakCovariantGauge.value_ae φ hφ.continuous Sv hSv,hq.coeFn_toLp] with y hv he
    change Sv y=S y at he
    change WeakCovariantGauge.value φ hφ.continuous Sv hSv y=rawValue S φ y
    simpa only [WeakCovariantGauge.valueField,rawValue,he] using hv
  · filter_upwards [WeakCovariantGauge.covariant_ae A hA φ hφ Sv hSv,
      SmoothConnectionGauge.gauged_ae A hA Sv Dv hSv,
      WeakCovariantGauge.value_ae φ hφ.continuous Sv hSv,hq.coeFn_toLp,hd.coeFn_toLp] with y hc ha hv hqv hdv
    change Sv y=S y at hqv
    change Dv y=D y at hdv
    apply PiLp.ext
    intro j
    change WeakCovariantGauge.covariant A hA φ hφ Sv hSv y j-
      ⁅SmoothConnectionGauge.gauged A hA Sv Dv hSv y j,WeakCovariantGauge.value φ hφ.continuous Sv hSv y⁆=_
    rw [hc j,ha j,hv]
    simp only [A,CoordinateCovariant.derivative,EuclideanSpace.basisFun_apply,
      WeakCovariantGauge.valueField,rawGradient,rawValue,PiLp.toLp_apply,hqv,hdv,
      Ring.lie_def,zero_mul,mul_zero,sub_self,add_zero]

end
end YangMillsUniqueness.Gauge.OpenWeakGaugeConjugation
