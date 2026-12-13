import YangMillsUniqueness.Spatial.SmoothOperatorWeakProduct
import YangMillsUniqueness.Spatial.OneFormOperatorActions
import YangMillsUniqueness.Spatial.OneFormH1Space

/-!
# Bounded smooth frame multiplication on the complete one-form H1 graph

The actual operator and its actual first derivative yield the entire
weak derivative, with compact bounds proved through the existing L2
multiplier construction. Pointwise inverse smooth fields induce genuine
continuous linear equivalences of the complete weak H1 spaces.
-/

namespace YangMillsUniqueness.Spatial.SmoothOneFormMultiplier
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment HilbertCurvature OneFormOperatorActions NonlinearChartMeasure
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance (w : Window) : IsFiniteMeasure (domainMeasure w.U) := w.source_finite
variable {rank : ℕ} (w : Window) (F : Domain → MatrixFiber rank →L[ℝ] MatrixFiber rank)
  (hF : ContDiffOn ℝ (⊤ : ℕ∞) F w.chart.source)

include hF in
theorem derivative_continuousOn : ContinuousOn (fun x => fun i => SmoothOperatorWeakProduct.derivative F x i) w.chart.source :=
  continuousOn_pi.mpr fun i =>
    (hF.continuousOn_fderiv_of_isOpen w.chart.open_source (by simp)).clm_apply continuousOn_const

def valueL : Lp (CoefficientFiber rank) 2 w.sourceMeasure →L[ℝ] Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.multiplyL w (fun x => BundleFrameLpTransport.actionL (F x))
    (BundleFrameLpTransport.continuous_actionL.comp_continuousOn hF.continuousOn) 2
def principalL : Lp (TensorFiber rank) 2 w.sourceMeasure →L[ℝ] Lp (TensorFiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.multiplyL w (fun x => tensorL (F x))
    (continuous_tensorL.comp_continuousOn hF.continuousOn) 2
def lowerTermL : Lp (CoefficientFiber rank) 2 w.sourceMeasure →L[ℝ] Lp (TensorFiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.multiplyL w (fun x => lowerL (fun i => SmoothOperatorWeakProduct.derivative F x i))
    (continuous_lowerL.comp_continuousOn (derivative_continuousOn w F hF)) 2
def derivativeL : OneFormH1Space.Space (rank := rank) w.U →L[ℝ] Lp (TensorFiber rank) 2 w.sourceMeasure :=
  (principalL w F hF).comp (OneFormH1Space.derivative w.U) + (lowerTermL w F hF).comp (OneFormH1Space.value w.U)

theorem valueL_ae (A : Lp (CoefficientFiber rank) 2 w.sourceMeasure) :
    ∀ᵐ x ∂w.sourceMeasure, ∀ a : Fin 4, valueL w F hF A x a = F x (A x a) := by
  filter_upwards [CompactChartOperator.multiply_ae w _
    (BundleFrameLpTransport.continuous_actionL.comp_continuousOn hF.continuousOn) 2 A] with x hx
  intro a
  exact congrArg (fun v : CoefficientFiber rank => v a) hx

theorem derivativeL_ae (z : OneFormH1Space.Space (rank := rank) w.U) :
    ∀ᵐ x ∂w.sourceMeasure, ∀ a i : Fin 4,
      derivativeL w F hF z x a i =
        F x (OneFormH1Space.derivative w.U z x a i) +
        SmoothOperatorWeakProduct.derivative F x i (OneFormH1Space.value w.U z x a) := by
  filter_upwards [Lp.coeFn_add (principalL w F hF (OneFormH1Space.derivative w.U z))
    (lowerTermL w F hF (OneFormH1Space.value w.U z)),
    CompactChartOperator.multiply_ae w _ (continuous_tensorL.comp_continuousOn hF.continuousOn) 2 (OneFormH1Space.derivative w.U z),
    CompactChartOperator.multiply_ae w _ (continuous_lowerL.comp_continuousOn (derivative_continuousOn w F hF)) 2 (OneFormH1Space.value w.U z)]
    with x hs hp hl
  change principalL w F hF (OneFormH1Space.derivative w.U z) x = tensorL (F x) (OneFormH1Space.derivative w.U z x) at hp
  change lowerTermL w F hF (OneFormH1Space.value w.U z) x =
    lowerL (fun i => SmoothOperatorWeakProduct.derivative F x i) (OneFormH1Space.value w.U z x) at hl
  intro a i
  change (principalL w F hF (OneFormH1Space.derivative w.U z) + lowerTermL w F hF (OneFormH1Space.value w.U z)) x a i = _
  rw [hs]
  change principalL w F hF (OneFormH1Space.derivative w.U z) x a i +
    lowerTermL w F hF (OneFormH1Space.value w.U z) x a i = _
  rw [hp, hl]
  rfl

theorem weakGradient (z : OneFormH1Space.Space (rank := rank) w.U) (a : Fin 4) :
    WeakGradient w.U (WeakSobolevClosed.coefficientProjection w.U a (valueL w F hF (OneFormH1Space.value w.U z)))
      (OneFormH1Space.row w.U a (derivativeL w F hF z)) := by
  let q := WeakSobolevClosed.coefficientProjection w.U a (OneFormH1Space.value w.U z)
  let D := OneFormH1Space.row w.U a (OneFormH1Space.derivative w.U z)
  have hp := SmoothOperatorWeakProduct.weakGradient F w.open_patch (hF.mono w.patch_source)
    (Lp.memLp q) (Lp.memLp D) (OneFormH1Space.weakGradient w.U z a)
  apply SmoothWeakGradient.weakGradient_congr hp
  · filter_upwards [WeakSobolevClosed.coefficientProjection_ae w.U a (valueL w F hF (OneFormH1Space.value w.U z)),
      valueL_ae w F hF (OneFormH1Space.value w.U z), WeakSobolevClosed.coefficientProjection_ae w.U a (OneFormH1Space.value w.U z)] with x h1 h2 h3
    exact (congrArg (F x) h3).trans ((h2 a).symm.trans h1.symm)
  · filter_upwards [(PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) a).coeFn_compLpL (derivativeL w F hF z),
      derivativeL_ae w F hF z, (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) a).coeFn_compLpL
        (OneFormH1Space.derivative w.U z), WeakSobolevClosed.coefficientProjection_ae w.U a (OneFormH1Space.value w.U z)]
      with x h1 h2 h3 h4
    change OneFormH1Space.row w.U a (derivativeL w F hF z) x = derivativeL w F hF z x a at h1
    apply PiLp.ext
    intro i
    change SmoothOperatorWeakProduct.derivative F x i (q x) + F x (D x i) = _
    rw [show q x = OneFormH1Space.value w.U z x a from h4,
      show D x = OneFormH1Space.derivative w.U z x a from h3, h1, h2 a i]
    exact add_comm _ _

def ambientL : OneFormH1Space.Space (rank := rank) w.U →L[ℝ] OneFormH1Space.Ambient (rank := rank) w.U :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (((valueL w F hF).comp (OneFormH1Space.value w.U)).prod (derivativeL w F hF))
def map : OneFormH1Space.Space (rank := rank) w.U →L[ℝ] OneFormH1Space.Space (rank := rank) w.U :=
  (ambientL w F hF).codRestrict (OneFormH1Space.graph w.U)
    (fun z => (OneFormH1Space.mem_graph_iff w.U _).mpr (weakGradient w F hF z))

theorem value_map (z : OneFormH1Space.Space (rank := rank) w.U) :
    OneFormH1Space.value w.U (map w F hF z) = valueL w F hF (OneFormH1Space.value w.U z) := rfl
theorem derivative_map (z : OneFormH1Space.Space (rank := rank) w.U) :
    OneFormH1Space.derivative w.U (map w F hF z) = derivativeL w F hF z := rfl

variable (G : Domain → MatrixFiber rank →L[ℝ] MatrixFiber rank)
  (hG : ContDiffOn ℝ (⊤ : ℕ∞) G w.chart.source)

theorem left_inverse (hGF : ∀ x ∈ w.U, ∀ v, G x (F x v) = v) :
    Function.LeftInverse (map w G hG) (map w F hF) := by
  intro z
  apply OneFormH1Space.value_injective w.U w.open_patch
  rw [value_map, value_map]
  apply Lp.ext
  filter_upwards [valueL_ae w G hG (valueL w F hF (OneFormH1Space.value w.U z)),
    valueL_ae w F hF (OneFormH1Space.value w.U z), ae_restrict_mem w.open_patch.measurableSet] with x h1 h2 hx
  apply PiLp.ext
  intro a
  rw [h1 a, h2 a, hGF x hx]

def equivalence (hGF : ∀ x ∈ w.U, ∀ v, G x (F x v) = v)
    (hFG : ∀ x ∈ w.U, ∀ v, F x (G x v) = v) :
    OneFormH1Space.Space (rank := rank) w.U ≃L[ℝ] OneFormH1Space.Space (rank := rank) w.U :=
  { map w F hF with
    invFun := map w G hG
    left_inv := left_inverse w F hF G hG hGF
    right_inv := left_inverse w G hG F hF hFG
    continuous_toFun := (map w F hF).continuous
    continuous_invFun := (map w G hG).continuous }

end
end YangMillsUniqueness.Spatial.SmoothOneFormMultiplier
