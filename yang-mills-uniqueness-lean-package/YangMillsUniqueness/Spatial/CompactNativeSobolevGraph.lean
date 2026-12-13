import YangMillsUniqueness.Spatial.CompactSobolevGraphOperator
import YangMillsUniqueness.Spatial.GlobalWeakGradientUniqueness

/-! Actual native weak H1 pairs have a bounded compact extension to the
complete global graph. Equality of the actual global values identifies
the SAME graph element and its full cutoff product-rule gradient. -/
namespace YangMillsUniqueness.Spatial.CompactNativeSobolevGraph
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]

abbrev Space := WeakSobolevClosed.weakGraph (rank := rank) U

def value : Space (rank := rank) (U := U) →L[ℝ] Lp (MatrixFiber rank) 2 (domainMeasure U) :=
  (WeakSobolevClosed.valueProjection U).comp (WeakSobolevClosed.weakGraph U).subtypeL

def gradient : Space (rank := rank) (U := U) →L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  (WeakSobolevClosed.gradientProjection U).comp (WeakSobolevClosed.weakGraph U).subtypeL

theorem weak_gradient (z : Space (rank := rank) (U := U)) : WeakGradient U (value z) (gradient z) :=
  (WeakSobolevClosed.mem_weakGraph_iff U z.val).mp z.property

def ofWeakGradient (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) (hw : WeakGradient U q D) : Space (rank := rank) (U := U) :=
  ⟨WithLp.toLp 2 (q,D),(WeakSobolevClosed.mem_weakGraph_iff U _).mpr hw⟩

variable {a : Domain} (φ : ContDiffBump a) (hφ : tsupport φ⊆U) (hU : MeasurableSet U)

def operator : Space (rank := rank) (U := U) →L[ℝ] GlobalSobolevGraph.Space rank :=
  CompactSobolevGraphOperator.operator hU φ hφ (value (rank := rank) (U := U))
    (gradient (rank := rank) (U := U)) weak_gradient

theorem value_ae (z : Space (rank := rank) (U := U)) :
    GlobalSobolevGraph.value (operator φ hφ hU z) =ᵐ[volume] fun x => φ x • value z x :=
  CompactSobolevGraphOperator.value_ae hU φ hφ value z

theorem gradient_ae (z : Space (rank := rank) (U := U)) :
    GlobalSobolevGraph.gradient (operator φ hφ hU z) =ᵐ[volume] WeakCutoff.cutoffGradient φ (value z) (gradient z) :=
  CompactSobolevGraphOperator.gradient_ae hU φ hφ value gradient z

theorem global_eq_of_value_eq (z w : GlobalSobolevGraph.Space rank)
    (hv : GlobalSobolevGraph.value z=GlobalSobolevGraph.value w) : z=w := by
  have hw := GlobalSobolevGraph.weak_gradient w
  rw [←hv] at hw
  have hD := GlobalWeakGradientUniqueness.weakGradient_unique (GlobalSobolevGraph.value z)
    (GlobalSobolevGraph.gradient z) (GlobalSobolevGraph.gradient w) (GlobalSobolevGraph.weak_gradient z) hw
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (GlobalSobolevGraph.Value rank) (GlobalSobolevGraph.Gradient rank)).injective
  exact Prod.ext hv hD

theorem eq_of_value_ae (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) (hw : WeakGradient U q D)
    (z : GlobalSobolevGraph.Space rank) (hz : GlobalSobolevGraph.value z =ᵐ[volume] fun x => φ x • q x) :
    z=operator φ hφ hU (ofWeakGradient q D hw) :=
  global_eq_of_value_eq z _ (Lp.ext (hz.trans (value_ae φ hφ hU (ofWeakGradient q D hw)).symm))

include hφ hU in
theorem gradient_of_value_ae (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) (hw : WeakGradient U q D)
    (z : GlobalSobolevGraph.Space rank) (hz : GlobalSobolevGraph.value z =ᵐ[volume] fun x => φ x • q x) :
    GlobalSobolevGraph.gradient z =ᵐ[volume] WeakCutoff.cutoffGradient φ q D := by
  rw [eq_of_value_ae φ hφ hU q D hw z hz]
  exact gradient_ae φ hφ hU (ofWeakGradient q D hw)

include hφ hU in
omit [IsFiniteMeasure (domainMeasure U)] in
theorem cutoff_congr (q v : Domain → MatrixFiber rank) (he : q =ᵐ[domainMeasure U] v) :
    (fun x => φ x • q x) =ᵐ[volume] fun x => φ x • v x := by
  have hh := (ae_restrict_iff' hU).mp he
  filter_upwards [hh] with x hx
  by_cases hxu : x∈U
  · exact congrArg (fun z : MatrixFiber rank => φ x • z) (hx hxu)
  · have hz : φ x=0 := image_eq_zero_of_notMem_tsupport (fun ht => hxu (hφ ht))
    simp only [hz,zero_smul]

end
end YangMillsUniqueness.Spatial.CompactNativeSobolevGraph
