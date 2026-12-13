import YangMillsUniqueness.Spatial.OneFormWeakComponents
import YangMillsUniqueness.Spatial.LocalSmoothWeakGradient

/-! A locally C1 coefficient field on a neighborhood of a compact window
has its actual H1 graph on the window. Values and derivatives are obtained
from the same field, with no global smooth extension premise. -/

namespace YangMillsUniqueness.Spatial.CompactSmoothOneFormH1
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {K U V : Set Domain}

theorem memLp_of_continuous_compact {W : Type*} [NormedAddCommGroup W]
    (hK : IsCompact K) (hUK : U⊆K) (f : Domain → W) (hf : ContinuousOn f K) (p : ℝ≥0∞) :
    MemLp f p (domainMeasure U) := by
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf
  have hm : AEStronglyMeasurable f (volume.restrict K) := hf.aestronglyMeasurable hK.measurableSet
  have hb : ∀ᵐ x ∂volume.restrict K, ‖f x‖≤C :=
    (ae_restrict_mem hK.measurableSet).mono fun x hx => hC x hx
  exact ((memLp_top_of_bound hm C hb).mono_exponent le_top).mono_measure
    (Measure.restrict_mono hUK le_rfl)

def gradientField (A : Domain → CoefficientFiber rank) (x : Domain) : TensorFiber rank :=
  WithLp.toLp 2 (fun a => BallPoincare.coordinateGradient (fun y => A y a) x)

theorem gradient_continuous (hV : IsOpen V) (A : Domain → CoefficientFiber rank)
    (hA : ∀ a : Fin 4, ContDiffOn ℝ 1 (fun x => A x a) V) :
    ContinuousOn (gradientField A) V := by
  unfold gradientField BallPoincare.coordinateGradient
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro a
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  exact ((hA a).continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const

variable (hK : IsCompact K) (hU : IsOpen U) (hV : IsOpen V) (hUK : U⊆K) (hKV : K⊆V)
  [IsFiniteMeasure (domainMeasure U)] (A : Domain → CoefficientFiber rank)
  (hA : ∀ a : Fin 4, ContDiffOn ℝ 1 (fun x => A x a) V)

def valueLp : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  (MemLp.of_eval_piLp fun a => memLp_of_continuous_compact hK hUK
    (fun x => A x a) ((hA a).continuousOn.mono hKV) 2).toLp A

def gradientLp : Lp (TensorFiber rank) 2 (domainMeasure U) :=
  (memLp_of_continuous_compact hK hUK (gradientField A) ((gradient_continuous hV A hA).mono hKV) 2).toLp
    (gradientField A)

omit [IsFiniteMeasure (domainMeasure U)] in
theorem valueLp_ae : valueLp hK hUK hKV A hA =ᵐ[domainMeasure U] A := MemLp.coeFn_toLp _
omit [IsFiniteMeasure (domainMeasure U)] in
theorem gradientLp_ae : gradientLp hK hV hUK hKV A hA =ᵐ[domainMeasure U] gradientField A := MemLp.coeFn_toLp _

def graph : OneFormH1Space.Space (rank := rank) U :=
  OneFormH1Space.ofWeakGradient U (valueLp hK hUK hKV A hA) (gradientLp hK hV hUK hKV A hA) (by
    intro a
    apply SmoothWeakGradient.weakGradient_congr
      (LocalSmoothWeakGradient.weakGradient_coordinateGradient_on hU ((hA a).mono (hUK.trans hKV)))
    · filter_upwards [WeakSobolevClosed.coefficientProjection_ae U a (valueLp hK hUK hKV A hA),
        valueLp_ae hK hUK hKV A hA] with x hp hv
      exact (hp.trans (congrArg (fun v : CoefficientFiber rank => v a) hv)).symm
    · filter_upwards [C2ChartOneForm.row_ae (domainMeasure U) a (gradientLp hK hV hUK hKV A hA),
        gradientLp_ae hK hV hUK hKV A hA] with x hp hd
      exact (hp.trans (congrArg (fun v : TensorFiber rank => v a) hd)).symm)

theorem graph_value_ae : OneFormH1Space.value U (graph hK hU hV hUK hKV A hA) =ᵐ[domainMeasure U] A :=
  valueLp_ae hK hUK hKV A hA

theorem graph_derivative_ae : OneFormH1Space.derivative U (graph hK hU hV hUK hKV A hA)
    =ᵐ[domainMeasure U] gradientField A :=
  gradientLp_ae hK hV hUK hKV A hA

end
end YangMillsUniqueness.Spatial.CompactSmoothOneFormH1
