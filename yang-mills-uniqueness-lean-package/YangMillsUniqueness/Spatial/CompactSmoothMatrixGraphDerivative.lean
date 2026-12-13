import YangMillsUniqueness.Spatial.CompactSmoothOneFormH1
import YangMillsUniqueness.Spatial.MatrixH1Restriction
import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness

/-! A literal H1 graph of a locally smooth matrix has its ACTUAL ordinary
derivative. The comparison L2 derivative is constructed from compactness;
no derivative compatibility or global proper extension is assumed. -/
namespace YangMillsUniqueness.Spatial.CompactSmoothMatrixGraphDerivative
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

variable {rank : ℕ} {U K V : Set Domain} (hK : IsCompact K) (hV : IsOpen V)
  (hUK : U⊆K) (hKV : K⊆V) (f : Domain→MatrixFiber rank) (hf : ContDiffOn ℝ 1 f V)

include hV hf in
private theorem coordinate_gradient_continuous : ContinuousOn (BallPoincare.coordinateGradient f) V := by
  unfold BallPoincare.coordinateGradient
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro n
  exact (hf.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const

/-- The ordinary derivative is genuinely L2 on the actual compact patch. -/
def derivativeClass : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  (CompactSmoothOneFormH1.memLp_of_continuous_compact hK hUK
    (BallPoincare.coordinateGradient f) ((coordinate_gradient_continuous hV f hf).mono hKV) 2).toLp _

theorem derivativeClass_ae : derivativeClass hK hV hUK hKV f hf=ᵐ[domainMeasure U]
    BallPoincare.coordinateGradient f := MemLp.coeFn_toLp _

variable (hU : IsOpen U) [IsFiniteMeasure (domainMeasure U)]
  (z : WeakSobolevClosed.weakGraph (rank := rank) U)
  (hz : MatrixH1Restriction.value U z=ᵐ[domainMeasure U] f)

include hz hU in
/-- Genuine local weak-gradient uniqueness forces the supplied H1 graph
onto the constructed ordinary derivative class. -/
theorem derivative_eq : MatrixH1Restriction.gradient U z=derivativeClass hK hV hUK hKV f hf := by
  have hw := SmoothWeakGradient.weakGradient_congr
    (LocalSmoothWeakGradient.weakGradient_coordinateGradient_on hU (hf.mono (hUK.trans hKV)))
    hz.symm (derivativeClass_ae hK hV hUK hKV f hf).symm
  exact LocalWeakGradientUniqueness.weakGradient_unique hU (MatrixH1Restriction.value U z)
    (MatrixH1Restriction.gradient U z) (derivativeClass hK hV hUK hKV f hf)
    (MatrixH1Restriction.weak_gradient U z) hw

include hK hV hUK hKV hf hU hz in
/-- The SAME weak graph's actual derivative equals the literal ordinary
coordinate derivative AE; no derivative identity is an input. -/
theorem derivative_ae : MatrixH1Restriction.gradient U z=ᵐ[domainMeasure U] BallPoincare.coordinateGradient f := by
  rw [derivative_eq hK hV hUK hKV f hf hU z hz]
  exact derivativeClass_ae hK hV hUK hKV f hf

end
end YangMillsUniqueness.Spatial.CompactSmoothMatrixGraphDerivative
