import YangMillsUniqueness.Spatial.GlobalSobolevGraph
import YangMillsUniqueness.Spatial.OpenChartSobolev

/-! Actual bounded chart pullback of the value and weak gradient of a
global H1 field. No derivative of a boundary zeroextension is asserted. -/
namespace YangMillsUniqueness.Spatial.GlobalSobolevChartPull
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment NonlinearChartMeasure
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

def univValue : GlobalSobolevGraph.Space rank →L[ℝ] Lp (MatrixFiber rank) 2 (domainMeasure univ) :=
  (LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 2 univ).comp GlobalSobolevGraph.value

def univGradient : GlobalSobolevGraph.Space rank →L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure univ) :=
  (LpToLpRestrictCLM Domain (CoefficientFiber rank) ℝ volume 2 univ).comp GlobalSobolevGraph.gradient

theorem univValue_ae (z : GlobalSobolevGraph.Space rank) :
    univValue z =ᵐ[domainMeasure univ] GlobalSobolevGraph.value z :=
  LpToLpRestrictCLM_coeFn ℝ univ (GlobalSobolevGraph.value z)

theorem univGradient_ae (z : GlobalSobolevGraph.Space rank) :
    univGradient z =ᵐ[domainMeasure univ] GlobalSobolevGraph.gradient z :=
  LpToLpRestrictCLM_coeFn ℝ univ (GlobalSobolevGraph.gradient z)

theorem univ_weakGradient (z : GlobalSobolevGraph.Space rank) :
    WeakGradient univ (univValue z) (univGradient z) :=
  SmoothWeakGradient.weakGradient_congr (GlobalSobolevGraph.weak_gradient z)
    (univValue_ae z).symm (univGradient_ae z).symm

variable (w : Window)

def valueL : GlobalSobolevGraph.Space rank →L[ℝ] Lp (MatrixFiber rank) 2 w.sourceMeasure :=
  (OpenChartSobolev.valueL w (subset_univ w.image)).comp univValue

def gradientL : GlobalSobolevGraph.Space rank →L[ℝ] Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  (OpenChartSobolev.gradientL w (subset_univ w.image)).comp univGradient

theorem weakGradient (z : GlobalSobolevGraph.Space rank) :
    WeakGradient w.U (valueL w z) (gradientL w z) :=
  OpenChartSobolev.weakGradient_pull w (subset_univ w.image) isOpen_univ
    (univValue z) (univGradient z) (univ_weakGradient z)

theorem value_ae (z : GlobalSobolevGraph.Space rank) : valueL w z =ᵐ[w.sourceMeasure]
    fun x => GlobalSobolevGraph.value z (point w.chart x) := by
  have hp := (NonlinearChartRestriction.quasiFrom w
    (OpenChartSobolev.image_measure_le w (subset_univ w.image))).ae (univValue_ae z)
  filter_upwards [OpenChartSobolev.valueL_ae w (subset_univ w.image) (univValue z),hp] with x hv ht
  exact hv.trans ht

theorem gradient_ae (z : GlobalSobolevGraph.Space rank) : gradientL w z =ᵐ[w.sourceMeasure]
    fun x => NonlinearChartDifferential.action (fderiv ℝ w.chart x)
      (GlobalSobolevGraph.gradient z (point w.chart x)) := by
  have hp := (NonlinearChartRestriction.quasiFrom w
    (OpenChartSobolev.image_measure_le w (subset_univ w.image))).ae (univGradient_ae z)
  filter_upwards [OpenChartSobolev.gradientL_ae w (subset_univ w.image) (univGradient z),hp] with x hv ht
  exact hv.trans (congrArg (NonlinearChartDifferential.action (fderiv ℝ w.chart x)) ht)

end
end YangMillsUniqueness.Spatial.GlobalSobolevChartPull
