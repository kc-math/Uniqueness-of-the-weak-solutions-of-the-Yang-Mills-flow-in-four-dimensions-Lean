import YangMillsUniqueness.Spatial.C2ChartOneForm

/-!
# Actual weak curvature covariance for H1 connections in C2 charts

The proved full weak derivative has a Hessian contribution. Its actual
symmetry cancels in the exterior derivative. The matrix commutator is
transported by the two Jacobian factors, giving genuine weak curvature
covariance with an actual target L2 curvature class.
-/

namespace YangMillsUniqueness.Spatial.C2ChartWeakCurvature
noncomputable section
open MeasureTheory Geometry Set Filter Metric
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature C2ChartCoefficients
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

def formAction (J : Jacobian) (A : CoefficientFiber rank) : CoefficientFiber rank :=
  WithLp.toLp 2 (fun i => ∑ a : Fin 4, J i a • A a)
def polynomial (A : CoefficientFiber rank) (D : TensorFiber rank) : TensorFiber rank :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => D j i - D i j + ⁅A i, A j⁆))

theorem bracket_action (J : Jacobian) (A : CoefficientFiber rank) (i j : Fin 4) :
    ⁅formAction J A i, formAction J A j⁆ =
      ∑ a : Fin 4, ∑ b : Fin 4, (J i a * J j b) • ⁅A a, A b⁆ := by
  change Reuse.realCommutator (∑ a : Fin 4, J i a • A a) (∑ b : Fin 4, J j b • A b) = _
  simp only [map_sum, sum_apply, map_smul, smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm]
  rfl

theorem polynomial_covariance (J : Jacobian) (H : Hessian) (hH : ∀ i j a, H i j a = H j i a)
    (A : CoefficientFiber rank) (D : TensorFiber rank) :
    polynomial (formAction J A) (principal J D + lower H A) = principal J (polynomial A D) := by
  ext i j
  have hL : lower H A j i = lower H A i j := by
    simp only [lower_apply, hH j i]
  have hP : principal J D j i = ∑ a : Fin 4, ∑ b : Fin 4, (J i a * J j b) • D b a := by
    rw [principal_apply, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_comm]
  change (principal J D j i + lower H A j i) - (principal J D i j + lower H A i j) +
    ⁅formAction J A i, formAction J A j⁆ = _
  rw [hL, hP, bracket_action]
  simp only [principal_apply, polynomial, PiLp.toLp_apply, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

variable (w : Window2) {c : Domain} {r : ℝ} (hw : w.toWindow.image ⊆ ball c r)

theorem source_polynomial (hr : 0 < r) (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hD : ∀ a, WeakGradient (ball c r) (q a) (D a)) :
    WeakConnectionSobolev.curvature c hr q D hD =ᵐ[domainMeasure (ball c r)] fun x =>
      polynomial (WeakConnectionSobolev.valueTwo q x) (gradientTensor D x) := by
  filter_upwards [HilbertCurvature.curvature_ae_components (WeakConnectionSobolev.valueFour c hr q D hD) D,
    (WeakConnectionSobolev.valueFour_ae c hr q D hD).trans (WeakConnectionSobolev.valueTwo_ae q).symm,
    HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 2 D] with x hF ha hd
  change ∀ i j, WeakConnectionSobolev.curvature c hr q D hD x i j = _ at hF
  change gradientTensor D x = _ at hd
  ext i j
  change WeakConnectionSobolev.curvature c hr q D hD x i j = _
  rw [hF i j, ha]
  change D j x i - D i x j + ⁅WeakConnectionSobolev.valueTwo q x i, WeakConnectionSobolev.valueTwo q x j⁆ = _
  simp only [polynomial, PiLp.toLp_apply, hd]

def curvature (hr : 0 < r) (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hD : ∀ a, WeakGradient (ball c r) (q a) (D a)) : Lp (TensorFiber rank) 2 w.sourceMeasure :=
  C2ChartOneForm.principalPull w hw (WeakConnectionSobolev.curvature c hr q D hD)

/-- Genuine weak curvature of the actual pulled H1 one-form; the
curvature representative and its L2 membership are constructed. -/
theorem weakCurvature (hr : 0 < r) (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hD : ∀ a, WeakGradient (ball c r) (q a) (D a)) :
    WeakExterior.WeakCurvature w.U
      (C2ChartOneForm.valueL w hw 2 (by norm_num) (WeakConnectionSobolev.valueTwo q))
      (curvature w hw hr q D hD) := by
  let A := C2ChartOneForm.valueL w hw 2 (by norm_num) (WeakConnectionSobolev.valueTwo q)
  let E := C2ChartOneForm.gradient w hw (WeakConnectionSobolev.valueTwo q) (gradientTensor D)
  have hgrad (i : Fin 4) : WeakGradient w.U (fun x => A x i) (C2ChartOneForm.derivatives w hw q D i) :=
    SmoothWeakGradient.weakGradient_congr (C2ChartOneForm.weakGradient w hw hr q D hD i)
      (WeakSobolevClosed.coefficientProjection_ae w.U i A) (EventuallyEq.refl _ _)
  apply (WeakExterior.weakCurl_of_component_gradients A (fun i x => C2ChartOneForm.derivatives w hw q D i x) hgrad).congr
    (EventuallyEq.refl _ _)
  filter_upwards [C2ChartOneForm.valueL_ae w hw 2 (by norm_num) (WeakConnectionSobolev.valueTwo q),
    C2ChartOneForm.gradient_ae w hw (WeakConnectionSobolev.valueTwo q) (gradientTensor D),
    ae_all_iff.mpr (fun i => C2ChartOneForm.row_ae w.sourceMeasure i E),
    CompactChartOperator.pullL_ae w.toWindow (principalField w) (principalField_continuousOn w)
      (NonlinearChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num)
      (WeakConnectionSobolev.curvature c hr q D hD),
    (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae
      (source_polynomial hr q D hD), ae_restrict_mem w.open_patch.measurableSet]
    with x ha he hrw hf hs hx
  change A x = _ at ha
  change E x = _ at he
  change curvature w hw hr q D hD x = _ at hf
  change ∀ i, C2ChartOneForm.derivatives w hw q D i x = E x i at hrw
  have hA : A x = formAction (jacobian w x) (WeakConnectionSobolev.valueTwo q (NonlinearChartMeasure.point w.chart x)) := ha
  rw [hs] at hf
  ext i j
  change C2ChartOneForm.derivatives w hw q D j x i - C2ChartOneForm.derivatives w hw q D i x j =
    (curvature w hw hr q D hD x - bracketFiber (A x) (A x)) i j
  rw [hrw j, hrw i, he, hf, hA]
  change (principal (jacobian w x) (gradientTensor D (NonlinearChartMeasure.point w.chart x)) +
      lower (hessian w x) (WeakConnectionSobolev.valueTwo q (NonlinearChartMeasure.point w.chart x))) j i -
    (principal (jacobian w x) (gradientTensor D (NonlinearChartMeasure.point w.chart x)) +
      lower (hessian w x) (WeakConnectionSobolev.valueTwo q (NonlinearChartMeasure.point w.chart x))) i j = _
  exact eq_sub_iff_add_eq.mpr (congrArg (fun F : TensorFiber rank => F i j)
    (polynomial_covariance (jacobian w x) (hessian w x)
      (fun i j a => C2ChartCalculus.hessian_symm w (w.patch_source hx) i j a) _ _))

end
end YangMillsUniqueness.Spatial.C2ChartWeakCurvature
