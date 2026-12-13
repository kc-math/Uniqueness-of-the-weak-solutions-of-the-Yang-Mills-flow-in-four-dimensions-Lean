import YangMillsUniqueness.Spatial.NewtonFundamentalSolutionDistribution
import YangMillsUniqueness.Spatial.NewtonRegularizedL2Scalar

/-!
# Actual regularized Hessian identity for compact smooth potentials

Two ordinary compact-test integrations by parts and commutation of
actual scalar derivatives give H-epsilon convolved with minus Delta w
equal to the actual positive source convolved with the same Hessian of
w. Its proved source mass and approximate identity give a pointwise
limit. No principal-value representation or elliptic solver is assumed.
-/

namespace YangMillsUniqueness.Spatial.NewtonCompactHessianIdentity
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment NewtonFundamentalSolutionDistribution
open NewtonFundamentalSolutionRegularization
open scoped ENNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {ε : ℝ}

def second (f : Domain → ℝ) (i j : Fin 4) : Domain → ℝ := derivative (derivative f j) i

theorem smooth_second {f : Domain → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (second f i j) := smooth_derivative (smooth_derivative hf j) i

theorem compact_second {f : Domain → ℝ} (hs : HasCompactSupport f) (i j : Fin 4) :
    HasCompactSupport (second f i j) := compact_derivative (compact_derivative hs j) i

theorem derivative_neg (f : Domain → ℝ) (i : Fin 4) : derivative (-f) i = -derivative f i := by
  funext x
  simp only [derivative,testDerivative,fderiv_neg,neg_apply,Pi.neg_apply]

theorem derivative_comm {f : Domain → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin 4) :
    derivative (derivative f i) j = derivative (derivative f j) i := by
  funext x
  exact WeakPoissonCalculus.testDerivative_commute hf x j i

theorem derivative_sum {ι : Type*} [Fintype ι] (f : ι → Domain → ℝ)
    (hf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k)) (i : Fin 4) :
    derivative (fun x => ∑ k, f k x) i = fun x => ∑ k, derivative (f k) i x := by
  funext x
  simp only [derivative,testDerivative,fderiv_fun_sum
    (fun k _ => (hf k).differentiable (by simp) x),sum_apply]

theorem derivative_laplacian_comm {f : Domain → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 4) :
    derivative (laplacian f) i = laplacian (derivative f i) := by
  change derivative (fun x => ∑ k : Fin 4, derivative (derivative f k) k x) i = _
  rw [derivative_sum (fun k : Fin 4 => derivative (derivative f k) k)
    (fun k => smooth_derivative (smooth_derivative hf k) k) i]
  funext x
  apply Finset.sum_congr rfl
  intro k _
  rw [derivative_comm (smooth_derivative hf k) k i,derivative_comm hf k i]

theorem second_laplacian_comm {f : Domain → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin 4) :
    second (laplacian f) i j = laplacian (second f i j) := by
  unfold second
  rw [derivative_laplacian_comm hf j,derivative_laplacian_comm (smooth_derivative hf j) i]

theorem integral_second_comm {f g : Domain → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hs : HasCompactSupport g) (i j : Fin 4) :
    (∫ x, derivative (derivative f i) j x*g x) = ∫ x, f x*second g i j x := by
  have h₁ := integral_parts (smooth_derivative hf i) hg hs j
  have h₂ := integral_parts hf (smooth_derivative hg j) (compact_derivative hs j) i
  change _ = ∫ x, f x*derivative (derivative g j) i x
  rw [h₂]
  simpa only [neg_neg] using (congrArg Neg.neg h₁).symm

theorem integral_hessian_laplacian (hε : 0 < ε) (g : Domain → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hs : HasCompactSupport g) (i j : Fin 4) :
    (∫ x, NewtonFundamentalSolutionRegularization.hessian ε i j x*laplacian g x) =
      -(∫ x, source ε x*second g i j x) := by
  have he : NewtonFundamentalSolutionRegularization.hessian ε i j =
      derivative (derivative (regularized ε) i) j := by
    funext x
    exact (second_testDerivative hε i j x).symm
  rw [he,integral_second_comm (contDiff_regularized hε) (smooth_laplacian hg)
    (compact_laplacian hs) i j,second_laplacian_comm hg i j]
  exact integral_regularized_laplacian hε (second g i j) (smooth_second hg i j) (compact_second hs i j)

def reflected (x : Domain) (f : Domain → ℝ) (y : Domain) : ℝ := f (x-y)

theorem smooth_reflected {f : Domain → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Domain) :
    ContDiff ℝ (⊤ : ℕ∞) (reflected x f) := hf.comp (contDiff_const.sub contDiff_id)

theorem compact_reflected {f : Domain → ℝ} (hs : HasCompactSupport f) (x : Domain) :
    HasCompactSupport (reflected x f) := hs.comp_homeomorph (Homeomorph.subLeft x)

theorem derivative_reflected {f : Domain → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : Domain) (i : Fin 4) : derivative (reflected x f) i = -reflected x (derivative f i) := by
  funext y
  exact WeakDerivativeConvolution.testDerivative_reflected hf x y i

theorem second_reflected {f : Domain → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : Domain) (i j : Fin 4) : second (reflected x f) i j = reflected x (second f i j) := by
  unfold second
  rw [derivative_reflected hf x j,derivative_neg,derivative_reflected (smooth_derivative hf j) x i,neg_neg]

theorem laplacian_reflected {f : Domain → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : Domain) : laplacian (reflected x f) = reflected x (laplacian f) := by
  funext y
  change (∑ k : Fin 4, second (reflected x f) k k y) = ∑ k : Fin 4, second f k k (x-y)
  simp_rw [second_reflected hf x]
  rfl

/-- The actual regularized kernel, actual forcing, and actual Hessian of w are identified. -/
theorem convolution_neg_laplacian_eq_source (hε : 0 < ε) (w : Domain → ℝ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) (i j : Fin 4) (x : Domain) :
    NewtonRegularizedL2Scalar.convolution ε i j (fun y => -laplacian w y) x =
      ∫ y, source ε y*second w i j (x-y) := by
  have h := integral_hessian_laplacian hε (reflected x w) (smooth_reflected hw x) (compact_reflected hs x) i j
  rw [laplacian_reflected hw x,second_reflected hw x i j] at h
  change (∫ y, NewtonFundamentalSolutionRegularization.hessian ε i j y*(-laplacian w (x-y))) = _
  simp only [mul_neg,integral_neg]
  exact neg_eq_iff_eq_neg.mpr h

theorem convolution_neg_laplacian_tendsto (w : Domain → ℝ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) (i j : Fin 4) (x : Domain) :
    Tendsto (fun n => NewtonRegularizedL2Scalar.convolution (scale n) i j (fun y => -laplacian w y) x)
      atTop (𝓝 (4*Real.pi^2*second w i j x)) := by
  simp_rw [convolution_neg_laplacian_eq_source (scale_pos _) w hw hs i j x]
  have h := integral_source_test_tendsto scale_pos scale_tendsto (reflected x (second w i j))
    (smooth_reflected (smooth_second hw i j) x).continuous (compact_reflected (compact_second hs i j) x)
  simpa only [reflected,sub_zero] using h

end
end YangMillsUniqueness.Spatial.NewtonCompactHessianIdentity
