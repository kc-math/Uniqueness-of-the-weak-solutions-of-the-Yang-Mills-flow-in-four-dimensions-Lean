import YangMillsUniqueness.Spatial.CompactChartOperator
import YangMillsUniqueness.Spatial.NonlinearChartDifferential
import YangMillsUniqueness.Geometry.HilbertCurvature

/-!
# Actual C2 Jacobian coefficients and connection derivative operators

Tensor rows are connection components, and their columns are derivative
directions. The principal term has two Jacobian factors. The lower term
uses the actual derivative of a Jacobian entry and the undifferentiated
connection. Continuity follows from C2 regularity on the open source.
-/

namespace YangMillsUniqueness.Spatial.C2ChartCoefficients
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment HilbertCurvature
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

structure Window2 extends NonlinearChartMeasure.Window where
  smooth_two : ContDiffOn ℝ 2 chart chart.source

abbrev Jacobian := Fin 4 → Fin 4 → ℝ
abbrev Hessian := Fin 4 → Fin 4 → Fin 4 → ℝ

def jacobian (w : Window2) (x : Domain) : Jacobian :=
  fun i a => (fderiv ℝ w.chart x (EuclideanSpace.single i 1)) a
def hessian (w : Window2) (x : Domain) : Hessian :=
  fun i j a => fderiv ℝ (fun y => jacobian w y i a) x (EuclideanSpace.single j 1)

theorem fderiv_c1 (w : Window2) : ContDiffOn ℝ 1 (fderiv ℝ w.chart) w.chart.source := by
  intro x hx
  exact ((w.smooth_two.contDiffAt (w.chart.open_source.mem_nhds hx)).fderiv_right
    (m := 1) (by norm_num)).contDiffWithinAt

theorem jacobian_c1 (w : Window2) (i a : Fin 4) :
    ContDiffOn ℝ 1 (fun x => jacobian w x i a) w.chart.source :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) a).contDiff.comp_contDiffOn
    ((fderiv_c1 w).clm_apply contDiffOn_const)

theorem jacobian_continuousOn (w : Window2) : ContinuousOn (jacobian w) w.chart.source :=
  continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun a => (jacobian_c1 w i a).continuousOn

theorem hessian_continuousOn (w : Window2) : ContinuousOn (hessian w) w.chart.source :=
  continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun a =>
    ((jacobian_c1 w i a).continuousOn_fderiv_of_isOpen w.chart.open_source le_rfl).clm_apply
      (continuousOn_const (c := EuclideanSpace.single j 1))

variable {rank : ℕ}

def principal (J : Jacobian) (D : TensorFiber rank) : TensorFiber rank :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => ∑ a : Fin 4, ∑ b : Fin 4, (J i a * J j b) • D a b))
def lower (H : Hessian) (A : CoefficientFiber rank) : TensorFiber rank :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => ∑ a : Fin 4, H i j a • A a))

@[simp] theorem principal_apply (J : Jacobian) (D : TensorFiber rank) (i j : Fin 4) :
    principal J D i j = ∑ a : Fin 4, ∑ b : Fin 4, (J i a * J j b) • D a b := rfl
@[simp] theorem lower_apply (H : Hessian) (A : CoefficientFiber rank) (i j : Fin 4) :
    lower H A i j = ∑ a : Fin 4, H i j a • A a := rfl

private def principalLinear (J : Jacobian) : TensorFiber rank →ₗ[ℝ] TensorFiber rank where
  toFun := principal J
  map_add' D E := by
    ext i j
    simp only [principal_apply, PiLp.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' s D := by
    ext i j
    simp only [principal_apply, PiLp.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => smul_comm _ _ _))

private def lowerLinear (H : Hessian) : CoefficientFiber rank →ₗ[ℝ] TensorFiber rank where
  toFun := lower H
  map_add' A B := by ext i j; simp only [lower_apply, PiLp.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' s A := by
    ext i j
    simp only [lower_apply, PiLp.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun a _ => smul_comm _ _ _)

def principalL (J : Jacobian) : TensorFiber rank →L[ℝ] TensorFiber rank :=
  (principalLinear J).toContinuousLinearMap
def lowerL (H : Hessian) : CoefficientFiber rank →L[ℝ] TensorFiber rank :=
  (lowerLinear H).toContinuousLinearMap

theorem continuous_principalL : Continuous (principalL (rank := rank)) := by
  apply continuous_clm_apply.mpr
  intro D
  change Continuous (fun J : Jacobian => principal J D)
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => CoefficientFiber rank)).comp
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => MatrixFiber rank)).comp
  apply continuous_pi
  intro j
  fun_prop

theorem continuous_lowerL : Continuous (lowerL (rank := rank)) := by
  apply continuous_clm_apply.mpr
  intro A
  change Continuous (fun H : Hessian => lower H A)
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => CoefficientFiber rank)).comp
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => MatrixFiber rank)).comp
  apply continuous_pi
  intro j
  fun_prop

def principalField (w : Window2) (x : Domain) : TensorFiber rank →L[ℝ] TensorFiber rank := principalL (jacobian w x)
def lowerField (w : Window2) (x : Domain) : CoefficientFiber rank →L[ℝ] TensorFiber rank := lowerL (hessian w x)

theorem principalField_continuousOn (w : Window2) : ContinuousOn (principalField (rank := rank) w) w.chart.source :=
  continuous_principalL.comp_continuousOn (jacobian_continuousOn w)
theorem lowerField_continuousOn (w : Window2) : ContinuousOn (lowerField (rank := rank) w) w.chart.source :=
  continuous_lowerL.comp_continuousOn (hessian_continuousOn w)

end
end YangMillsUniqueness.Spatial.C2ChartCoefficients
