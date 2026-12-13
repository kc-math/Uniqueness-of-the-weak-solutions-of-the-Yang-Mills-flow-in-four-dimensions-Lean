import YangMillsUniqueness.Geometry.NormalBallGreen
import YangMillsUniqueness.Geometry.WeakBallGreen
import YangMillsUniqueness.Spatial.HilbertArrayLp

/-!
# Full-ball a priori estimates for actual smooth Neumann potentials

Applying the proved normal Hodge estimate to an actual gradient gives
the Hessian bound with constant one. Genuine Green integration and the
proved ball Poincare inequality also control the first derivative and
mean-zero value. These are smooth a priori estimates, not a claim that
an arbitrary weak Neumann solution already has second derivatives.
-/

namespace YangMillsUniqueness.Spatial.SmoothNeumannHessianEstimate
noncomputable section
open MeasureTheory Geometry Set Metric
open WeakCoulombAlignment BallPoincare CompactSupportHodge CoordinateCurvature
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ}

def gradientConnection (u : Domain → MatrixFiber rank) : MatrixConnection rank := fun x i => coordDeriv u i x

def laplacian (u : Domain → MatrixFiber rank) : Domain → MatrixFiber rank := divergence (gradientConnection u)

theorem coordDeriv_smooth {u : Domain → MatrixFiber rank} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (coordDeriv u i) :=
  (hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

theorem gradient_curl_zero {u : Domain → MatrixFiber rank} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : Domain) :
    exteriorDerivative (gradientConnection u) x = 0 := by
  funext i j
  change coordDeriv (coordDeriv u j) i x - coordDeriv (coordDeriv u i) j x = 0
  exact sub_eq_zero.mpr (coordDeriv_commute (hu.of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) i j x)

theorem integral_hessian_le (c : Domain) {r : ℝ} (hr : 0 < r)
    {u : Domain → MatrixFiber rank} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x ∈ sphere c r, (∑ i : Fin 4, (x-c) i • coordDeriv u i x) = 0) :
    (∫ x in ball c r, gradientNormSq (gradientConnection u) x) ≤
      ∫ x in ball c r, ‖laplacian u x‖^2 := by
  have h := NormalBallHodge.integral_gradientNormSq_le c hr (gradientConnection u)
    (fun i => (coordDeriv_smooth hu i).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) hν
  have hz : (fun x => twoFormNormSq (exteriorDerivative (gradientConnection u) x)) = fun _ => (0 : ℝ) := by
    funext x
    simp only [gradient_curl_zero hu x, twoFormNormSq, Pi.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      Finset.sum_const_zero, mul_zero]
  simpa only [hz, integral_zero, zero_add, laplacian] using h

theorem integral_gradient_identity (c : Domain) {r : ℝ} (hr : 0 < r)
    {u : Domain → MatrixFiber rank} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x ∈ sphere c r, (∑ i : Fin 4, (x-c) i • coordDeriv u i x) = 0) :
    (∫ x in ball c r, ‖coordinateGradient u x‖^2) =
      -(∫ x in ball c r, inner ℝ (u x) (laplacian u x)) := by
  have h := NormalBallGreen.integral_inner_divergence c hr (gradientConnection u)
    (fun i => (coordDeriv_smooth hu i).of_le (by simp)) hν u (hu.of_le (by simp))
  have he (x : Domain) :
      (∑ i : Fin 4, inner ℝ (BallFluxSign.directional u i x) (gradientConnection u x i)) = ‖coordinateGradient u x‖^2 := by
    change (∑ i : Fin 4, inner ℝ (coordDeriv u i x) (coordDeriv u i x)) = _
    simp only [real_inner_self_eq_norm_sq, coordinateGradient, PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply]
    rfl
  simp only [he] at h
  change (∫ x in ball c r, inner ℝ (u x) (laplacian u x)) =
    -(∫ x in ball c r, ‖coordinateGradient u x‖^2) at h
  linarith

theorem lp_gradient_identity (c : Domain) {r : ℝ} (hr : 0 < r)
    {u : Domain → MatrixFiber rank} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x ∈ sphere c r, (∑ i : Fin 4, (x-c) i • coordDeriv u i x) = 0)
    (q f : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hq : q =ᵐ[domainMeasure (ball c r)] u)
    (hD : D =ᵐ[domainMeasure (ball c r)] coordinateGradient u)
    (hf : f =ᵐ[domainMeasure (ball c r)] laplacian u) :
    ‖D‖^2 = -inner ℝ q f := by
  have hd : ‖D‖^2 = ∫ x in ball c r, ‖coordinateGradient u x‖^2 := by
    rw [HilbertArrayLp.norm_sq_eq_integral (domainMeasure (ball c r))]
    exact integral_congr_ae (hD.mono fun _ hx => congrArg (fun v : CoefficientFiber rank => ‖v‖^2) hx)
  exact hd.trans ((integral_gradient_identity c hr hu hν).trans
    (congrArg Neg.neg (WeakBallGreen.inner_eq_integral_of_ae hq hf).symm))

theorem norm_gradient_le_laplacian (c : Domain) {r : ℝ} (hr : 0 < r)
    {u : Domain → MatrixFiber rank} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x ∈ sphere c r, (∑ i : Fin 4, (x-c) i • coordDeriv u i x) = 0)
    (q f : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hq : q =ᵐ[domainMeasure (ball c r)] u)
    (hD : D =ᵐ[domainMeasure (ball c r)] coordinateGradient u)
    (hf : f =ᵐ[domainMeasure (ball c r)] laplacian u)
    (hm : (∫ x, q x ∂domainMeasure (ball c r)) = 0) : ‖D‖ ≤ 8*r*‖f‖ := by
  have hp := smooth_meanZero_norm_le c hr (hu.of_le (by simp)) q D hq hD hm
  have hi := lp_gradient_identity c hr hu hν q f D hq hD hf
  have hb := (neg_le_abs (inner ℝ q f)).trans (abs_real_inner_le_norm q f)
  have hm := mul_le_mul_of_nonneg_right hp (norm_nonneg f)
  by_cases hz : ‖D‖ = 0
  · rw [hz]
    positivity
  · have hd : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg D) (Ne.symm hz)
    nlinarith

theorem norm_value_le_laplacian (c : Domain) {r : ℝ} (hr : 0 < r)
    {u : Domain → MatrixFiber rank} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x ∈ sphere c r, (∑ i : Fin 4, (x-c) i • coordDeriv u i x) = 0)
    (q f : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hq : q =ᵐ[domainMeasure (ball c r)] u)
    (hD : D =ᵐ[domainMeasure (ball c r)] coordinateGradient u)
    (hf : f =ᵐ[domainMeasure (ball c r)] laplacian u)
    (hm : (∫ x, q x ∂domainMeasure (ball c r)) = 0) : ‖q‖ ≤ 64*r^2*‖f‖ := by
  calc
    _ ≤ 8*r*‖D‖ := smooth_meanZero_norm_le c hr (hu.of_le (by simp)) q D hq hD hm
    _ ≤ 8*r*(8*r*‖f‖) := mul_le_mul_of_nonneg_left
      (norm_gradient_le_laplacian c hr hu hν q f D hq hD hf hm) (by positivity)
    _ = _ := by ring

end
end YangMillsUniqueness.Spatial.SmoothNeumannHessianEstimate
