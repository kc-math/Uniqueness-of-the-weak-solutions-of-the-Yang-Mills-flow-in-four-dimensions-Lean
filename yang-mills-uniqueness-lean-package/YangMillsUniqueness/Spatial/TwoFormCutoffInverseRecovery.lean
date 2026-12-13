import YangMillsUniqueness.Spatial.TwoFormCutoffH1Operator
import YangMillsUniqueness.Spatial.InverseC2ChartWindow

/-! Actual inverse chart pullback of the SAME two-form recovers its
original physical coefficients after compact localization. Both tensor
indices use the genuine inverse differential identity. -/
namespace YangMillsUniqueness.Spatial.TwoFormCutoffInverseRecovery
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment HilbertCurvature C2ChartCoefficients NonlinearChartMeasure
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} (w : Window2)
  (hInv : ContDiffOn ℝ (⊤ : ℕ∞) w.chart.symm w.chart.target)
def inverseWindow : Window2 := InverseC2ChartWindow.inverse w
  (hInv.of_le (WithTop.coe_le_coe.mpr le_top))
local notation "v" => inverseWindow w hInv

include hInv in
theorem inverse_principal {x : Domain} (hx : x∈w.toWindow.image) (F : TensorFiber rank) :
    principal (jacobian v x) (principal (jacobian w (point w.chart.symm x)) F)=F := by
  have hxt : x∈w.chart.target := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact w.chart.map_source (w.patch_source hy)
  have hd : (fderiv ℝ w.chart (point w.chart.symm x)).comp (fderiv ℝ w.chart.symm x)=
      ContinuousLinearMap.id ℝ Domain := by
    rw [point_eq _ hxt]
    exact (v).toWindow.inverse_derivative hxt
  change TwoTensorLinearPullback.action (fderiv ℝ w.chart.symm x)
    (TwoTensorLinearPullback.action (fderiv ℝ w.chart (point w.chart.symm x)) F)=F
  exact TwoTensorLinearPullback.inverse_recovery _ _ hd F

variable {b : Domain} (φ : ContDiffBump b) (hφU : tsupport φ⊆w.toWindow.image)

theorem value_recovery (Z : TwoFormCutoffH1Operator.Fields rank) (F : Domain → TensorFiber rank)
    (hZ : ∀ z : TwoFormCutoffH1Operator.Pair,GlobalSobolevGraph.value (Z z) =ᵐ[w.sourceMeasure]
      fun y => principal (jacobian w y) (F (point w.chart y)) z.1 z.2) (i k : Fin 4) :
    GlobalSobolevGraph.value (TwoFormCutoffH1Operator.operator v hInv φ hφU i k Z) =ᵐ[volume]
      fun x => φ x • F x i k := by
  have hback := w.toWindow.quasi_inverse.ae (ae_all_iff.mpr hZ)
  have hbackG := (ae_restrict_iff' w.toWindow.image_open.measurableSet).mp hback
  filter_upwards [TwoFormCutoffH1Operator.value_ae v hInv φ hφU i k Z,hbackG] with x hv hz
  rw [hv]
  change φ x • (∑ z : TwoFormCutoffH1Operator.Pair,
    SmoothChartTwoFormCoefficients.coefficient v i k z.1 z.2 x •
      GlobalSobolevGraph.value (Z z) (point w.chart.symm x))=φ x • F x i k
  by_cases hx : x∈w.toWindow.image
  · have he := hz hx
    have hsum : (∑ z : TwoFormCutoffH1Operator.Pair,
        SmoothChartTwoFormCoefficients.coefficient v i k z.1 z.2 x •
          GlobalSobolevGraph.value (Z z) (point w.chart.symm x))=
        principal (jacobian v x) (principal (jacobian w (point w.chart.symm x)) (F x)) i k := by
      rw [principal_apply]
      simp only [Fintype.sum_prod_type,SmoothChartTwoFormCoefficients.coefficient]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro d _
      rw [he (a,d),w.toWindow.point_right_inv hx]
    rw [hsum,inverse_principal w hInv hx]
  · rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hφU ht)),zero_smul,zero_smul]

end
end YangMillsUniqueness.Spatial.TwoFormCutoffInverseRecovery
