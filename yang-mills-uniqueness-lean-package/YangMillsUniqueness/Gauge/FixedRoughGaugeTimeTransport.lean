import YangMillsUniqueness.Gauge.OpenGaugeConnectionPreimage
import YangMillsUniqueness.Analysis.WeakTimeDerivativeMap
import YangMillsUniqueness.Analysis.TemporalDistributionalEquation

/-! Literal weak time derivatives, interval L2 velocities and initial
values under the fixed inverse affine gauge action. The actual static
reference/logarithmic-derivative offset is retained. No time derivative
of the gauge or spatial derivative of the physical curve is supplied. -/

namespace YangMillsUniqueness.Gauge.FixedRoughGaugeTimeTransport
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain}
  (S : Lp (MatrixFiber rank) 2 (domainMeasure U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
  (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1)

def linear : Lp (CoefficientFiber rank) 2 (domainMeasure U) →L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  FixedOrthogonalConjugation.coefficientL (FixedOrthogonalConjugationInverse.inverseValue S)
    (FixedOrthogonalConjugationInverse.inverse_orthogonal S hS)

def offset (R : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  linear S hS (R-OpenGaugeTestData.logarithmicDerivative S D hS)

def path (R : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (a : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure U)) (t : ℝ) :
    Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  OpenGaugeConnectionPreimage.connection S D hS (R+a t)

theorem path_eq (R : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (a : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure U)) (t : ℝ) :
    path S D hS R a t=offset S D hS R+linear S hS (a t) := by
  change linear S hS ((R+a t)-OpenGaugeTestData.logarithmicDerivative S D hS)=_
  have he : (R+a t)-OpenGaugeTestData.logarithmicDerivative S D hS=
      (R-OpenGaugeTestData.logarithmicDerivative S D hS)+a t := by abel
  rw [he,map_add]
  rfl

theorem continuousOn_path {a : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure U)} {T : ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (R : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    ContinuousOn (path S D hS R a) (Icc 0 T) := by
  change ContinuousOn (fun t => path S D hS R a t) (Icc 0 T)
  simp_rw [path_eq]
  exact (continuousOn_const (c := offset S D hS R)).add ((linear S hS).continuous.comp_continuousOn ha)

theorem weakTimeDerivative {a v : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure U)} {T : ℝ}
    (hT : 0 ≤ T) (ha : ContinuousOn a (Icc 0 T)) (hw : Model.HasWeakTimeDerivative a v T)
    (R : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    Model.HasWeakTimeDerivative (path S D hS R a) (fun t => linear S hS (v t)) T := by
  change Model.HasWeakTimeDerivative (fun t => path S D hS R a t) (fun t => linear S hS (v t)) T
  simp_rw [path_eq]
  exact TemporalDistributionalEquation.add_reference hT ((linear S hS).continuous.comp_continuousOn ha)
    (WeakTimeDerivativeMap.map (linear S hS) hw) (offset S D hS R)

theorem velocity_memLp {v : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure U)} {T : ℝ}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    MemLp (fun t => linear S hS (v t)) 2 (volume.restrict (Icc 0 T)) :=
  hv.continuousLinearMap_comp (linear S hS)

def velocity {v : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure U)} {T : ℝ}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    Lp (Lp (CoefficientFiber rank) 2 (domainMeasure U)) 2 (volume.restrict (Icc 0 T)) :=
  WeakTimeDerivativeMap.velocity (linear S hS) hv

theorem velocity_ae {v : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure U)} {T : ℝ}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    velocity S hS hv =ᵐ[volume.restrict (Icc 0 T)] fun t => linear S hS (v t) :=
  WeakTimeDerivativeMap.velocity_ae (linear S hS) hv

theorem norm_linear (v : Lp (CoefficientFiber rank) 2 (domainMeasure U)) : ‖linear S hS v‖=‖v‖ :=
  FixedOrthogonalConjugation.norm_coefficient (FixedOrthogonalConjugationInverse.inverseValue S)
    (FixedOrthogonalConjugationInverse.inverse_orthogonal S hS) v

theorem norm_velocity {v : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure U)} {T : ℝ}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) : ‖velocity S hS hv‖=‖hv.toLp v‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [velocity_ae S hS hv,hv.coeFn_toLp] with t hm hv
  rw [hm,hv,norm_linear]

theorem initial_value {a : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    (R a₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U)) (h₀ : a 0=a₀) :
    path S D hS R a 0=OpenGaugeConnectionPreimage.connection S D hS (R+a₀) := by
  rw [path,h₀]

end
end YangMillsUniqueness.Gauge.FixedRoughGaugeTimeTransport
