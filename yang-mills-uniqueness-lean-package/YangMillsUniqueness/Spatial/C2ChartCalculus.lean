import YangMillsUniqueness.Spatial.C2ChartCoefficients
import YangMillsUniqueness.Spatial.NonlinearChartSobolev
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Literal local C2 connection derivative calculus

The derivative contains the principal two-Jacobian term and the actual
Hessian times the original value. Mixed Hessian symmetry is derived
from C2 regularity, with the real minSmoothness threshold explicit.
-/

namespace YangMillsUniqueness.Spatial.C2ChartCalculus
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment BallPoincare HilbertCurvature C2ChartCoefficients
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ} (w : Window2)

def sourceValue (A : MatrixConnection rank) (x : Domain) : CoefficientFiber rank :=
  WithLp.toLp 2 (A x)
def sourceGradient (A : MatrixConnection rank) (x : Domain) : TensorFiber rank :=
  WithLp.toLp 2 (fun a => coordinateGradient (fun y => A y a) x)
def oneForm (A : MatrixConnection rank) (x : Domain) (i : Fin 4) : MatrixFiber rank :=
  ∑ a : Fin 4, jacobian w x i a • A (w.chart x) a

theorem oneForm_c1 (A : MatrixConnection rank)
    (hA : ∀ a, ContDiff ℝ 1 (fun x => A x a)) (i : Fin 4) :
    ContDiffOn ℝ 1 (fun x => oneForm w A x i) w.chart.source := by
  apply ContDiffOn.sum
  intro a _
  exact (jacobian_c1 w i a).smul ((hA a).comp_contDiffOn w.smooth)

theorem derivative_oneForm (A : MatrixConnection rank)
    (hA : ∀ a, ContDiff ℝ 1 (fun x => A x a)) {x : Domain} (hx : x ∈ w.U) (i j : Fin 4) :
    coordinateGradient (fun y => oneForm w A y i) x j =
      principal (jacobian w x) (sourceGradient A (w.chart x)) i j +
        lower (hessian w x) (sourceValue A (w.chart x)) i j := by
  have hj (a : Fin 4) : DifferentiableAt ℝ (fun y => jacobian w y i a) x :=
    ((jacobian_c1 w i a).contDiffAt (w.chart.open_source.mem_nhds (w.patch_source hx))).differentiableAt (by simp)
  have hq (a : Fin 4) : DifferentiableAt ℝ (fun y => A (w.chart y) a) x :=
    (hA a).differentiable (by simp) (w.chart x) |>.comp x (w.differentiable (w.patch_source hx))
  have hc (a : Fin 4) : fderiv ℝ (fun y => A (w.chart y) a) x (EuclideanSpace.single j 1) =
      NonlinearChartDifferential.action (fderiv ℝ w.chart x)
        (coordinateGradient (fun y => A y a) (w.chart x)) j := by
    simpa only [SmoothWeakGradient.coordinateGradient_apply] using
      congrArg (fun D : CoefficientFiber rank => D j)
        (NonlinearChartSobolev.coordinateGradient_comp w.toWindow (hA a) hx)
  have ht (a : Fin 4) :
      fderiv ℝ (fun y => jacobian w y i a • A (w.chart y) a) x (EuclideanSpace.single j 1) =
        jacobian w x i a • NonlinearChartDifferential.action (fderiv ℝ w.chart x)
          (coordinateGradient (fun y => A y a) (w.chart x)) j + hessian w x i j a • A (w.chart x) a := by
    rw [fderiv_fun_smul (hj a) (hq a), add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, hc a]
    rfl
  rw [SmoothWeakGradient.coordinateGradient_apply]
  change fderiv ℝ (fun y => ∑ a : Fin 4, jacobian w y i a • A (w.chart y) a) x (EuclideanSpace.single j 1) = _
  rw [fderiv_fun_sum (A := fun a y => jacobian w y i a • A (w.chart y) a)
    (fun a _ => (hj a).smul (hq a))]
  simp only [sum_apply]
  simp_rw [ht]
  simp only [Finset.sum_add_distrib, NonlinearChartDifferential.action_apply, Finset.smul_sum,
    smul_smul, principal_apply, lower_apply, sourceGradient, sourceValue, PiLp.toLp_apply, jacobian]

theorem hessian_eq {x : Domain} (hx : x ∈ w.chart.source) (i j a : Fin 4) :
    hessian w x i j a = (fderiv ℝ (fderiv ℝ w.chart) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1)) a := by
  let E : (Domain →L[ℝ] Domain) →L[ℝ] ℝ :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) a).comp
      (ContinuousLinearMap.apply ℝ Domain (EuclideanSpace.single i 1))
  have hd := ((fderiv_c1 w).contDiffAt (w.chart.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hf := (E.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => jacobian w y i a) x = _ at hf
  change fderiv ℝ (fun y => jacobian w y i a) x (EuclideanSpace.single j 1) = _
  rw [hf]
  rfl

theorem hessian_symm {x : Domain} (hx : x ∈ w.chart.source) (i j a : Fin 4) :
    hessian w x i j a = hessian w x j i a := by
  rw [hessian_eq w hx, hessian_eq w hx]
  have hf := w.smooth_two.contDiffAt (w.chart.open_source.mem_nhds hx)
  have hmin : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
  exact congrArg (fun v : Domain => v a)
    (hf.isSymmSndFDerivAt hmin (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))

end
end YangMillsUniqueness.Spatial.C2ChartCalculus
