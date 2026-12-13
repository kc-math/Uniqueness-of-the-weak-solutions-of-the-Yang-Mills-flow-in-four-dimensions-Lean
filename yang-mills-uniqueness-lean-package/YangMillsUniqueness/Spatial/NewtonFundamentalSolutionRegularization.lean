import YangMillsUniqueness.Spatial.FourDimensionalNewtonKernel
import YangMillsUniqueness.Geometry.BallTraceEstimate
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Smooth positive regularization of the four-dimensional Newton source

The actual globally smooth potential `(epsilon^2+||x||^2)^-1` has negative
Laplacian `8 epsilon^2/(epsilon^2+||x||^2)^3`. This nonnegative source is
later integrated and shown to concentrate at the origin. No distributional
fundamental-solution or singular-integral identity is a hypothesis.
-/

namespace YangMillsUniqueness.Spatial.NewtonFundamentalSolutionRegularization
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment FourDimensionalNewtonKernel
open scoped ContDiff Topology BigOperators
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 2

def denominator (ε : ℝ) (x : Domain) : ℝ := ε^2+squareNorm x
def regularized (ε : ℝ) (x : Domain) : ℝ := (denominator ε x)⁻¹
def source (ε : ℝ) (x : Domain) : ℝ := 8*ε^2*(regularized ε x)^3

theorem denominator_pos {ε : ℝ} (hε : 0 < ε) (x : Domain) : 0 < denominator ε x := by
  unfold denominator squareNorm
  positivity

theorem regularized_nonneg (ε : ℝ) (x : Domain) : 0 ≤ regularized ε x := by
  unfold regularized denominator squareNorm
  positivity

theorem source_nonneg (ε : ℝ) (x : Domain) : 0 ≤ source ε x := by
  unfold source
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg ε)) (pow_nonneg (regularized_nonneg ε x) 3)

theorem contDiff_regularized {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (regularized ε) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).inv (fun x => (denominator_pos hε x).ne')

theorem hasFDerivAt_regularized {ε : ℝ} (hε : 0 < ε) (x : Domain) :
    HasFDerivAt (regularized ε) ((-2*(regularized ε x)^2) • innerSL ℝ x) x := by
  have h := (hasDerivAt_inv (denominator_pos hε x).ne').comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (ε^2))
  convert h using 1
  · funext y
    rfl
  · ext y
    simp only [smul_apply,smul_eq_mul,regularized,denominator,squareNorm]
    field_simp
    ring

def first (ε : ℝ) (i : Fin 4) (x : Domain) : ℝ := -2*x i*(regularized ε x)^2
def hessian (ε : ℝ) (i j : Fin 4) (x : Domain) : ℝ :=
  -2*(if i=j then 1 else 0)*(regularized ε x)^2 + 8*x i*x j*(regularized ε x)^3
def firstDerivative (ε : ℝ) (i : Fin 4) (x : Domain) : Domain →L[ℝ] ℝ :=
  (-2*(regularized ε x)^2) • coordinate i +
    (8*x i*(regularized ε x)^3) • innerSL ℝ x

theorem testDerivative_regularized {ε : ℝ} (hε : 0 < ε) (i : Fin 4) (x : Domain) :
    testDerivative (regularized ε) x i = first ε i x := by
  rw [testDerivative,(hasFDerivAt_regularized hε x).fderiv]
  simp only [smul_apply,innerSL_apply_apply,EuclideanSpace.inner_single_right,
    one_mul,smul_eq_mul,first,starRingEnd_apply,star_trivial]
  ring

theorem hasFDerivAt_first {ε : ℝ} (hε : 0 < ε) (i : Fin 4) (x : Domain) :
    HasFDerivAt (first ε i) (firstDerivative ε i x) x := by
  have hp := hasFDerivAt_regularized hε x
  have h := ((coordinate i).hasFDerivAt.mul (hp.pow 2)).const_mul (-2)
  convert h using 1
  · funext y
    change -2*y i*(regularized ε y)^2 = -2*(y i*(regularized ε y)^2)
    ring
  · ext y
    simp only [firstDerivative,add_apply,smul_apply,
      coordinate_apply,smul_eq_mul]
    ring

theorem testDerivative_first {ε : ℝ} (hε : 0 < ε) (i j : Fin 4) (x : Domain) :
    testDerivative (first ε i) x j = hessian ε i j x := by
  rw [testDerivative,(hasFDerivAt_first hε i x).fderiv]
  simp only [firstDerivative,add_apply,smul_apply,
    coordinate_apply,PiLp.single_apply,innerSL_apply_apply,EuclideanSpace.inner_single_right,
    one_mul,smul_eq_mul,hessian,starRingEnd_apply,star_trivial]
  split_ifs <;> ring

theorem second_testDerivative {ε : ℝ} (hε : 0 < ε) (i j : Fin 4) (x : Domain) :
    testDerivative (fun y => testDerivative (regularized ε) y i) x j = hessian ε i j x := by
  have he : (fun y => testDerivative (regularized ε) y i) = first ε i :=
    funext (testDerivative_regularized hε i)
  rw [he]
  exact testDerivative_first hε i j x

theorem trace_hessian (ε : ℝ) (x : Domain) :
    (∑ i : Fin 4, hessian ε i i x) = -source ε x := by
  have hs := squareNorm_sum x
  have hi : denominator ε x*(regularized ε x)^3 = (regularized ε x)^2 := by
    unfold regularized
    field_simp
  calc
    _ = -8*(regularized ε x)^2 + 8*(∑ i : Fin 4, (x i)^2)*(regularized ε x)^3 := by
      simp only [hessian,ite_true,Fin.sum_univ_four]
      ring
    _ = -source ε x := by
      rw [hs]
      unfold source denominator at *
      nlinarith [hi]

theorem negative_laplacian {ε : ℝ} (hε : 0 < ε) (x : Domain) :
    -(∑ i : Fin 4, testDerivative (fun y => testDerivative (regularized ε) y i) x i) = source ε x := by
  simp_rw [second_testDerivative hε]
  rw [trace_hessian ε,neg_neg]

end
end YangMillsUniqueness.Spatial.NewtonFundamentalSolutionRegularization
