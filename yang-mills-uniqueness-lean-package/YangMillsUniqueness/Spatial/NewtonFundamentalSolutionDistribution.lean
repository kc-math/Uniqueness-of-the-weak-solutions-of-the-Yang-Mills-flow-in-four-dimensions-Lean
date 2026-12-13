import YangMillsUniqueness.Spatial.NewtonFundamentalSolutionIntegrability
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The actual normalized Newton distribution in four dimensions

Compact-test Green integration by parts identifies the smooth regularized
potential's Laplacian with its positive unit-mass source. Genuine local
integrability and dominated convergence pass to the singular potential.
The resulting distributional identity has its actual coefficient 4*pi^2.
No Green representation or fundamental-solution assertion is assumed.
-/

namespace YangMillsUniqueness.Spatial.NewtonFundamentalSolutionDistribution
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment FourDimensionalNewtonKernel
open NewtonFundamentalSolutionRegularization NewtonFundamentalSolutionMass
open NewtonFundamentalSolutionApproximateIdentity NewtonFundamentalSolutionIntegrability
open scoped ContDiff Topology BigOperators BoundedContinuousFunction
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 2

def derivative (f : Domain → ℝ) (i : Fin 4) (x : Domain) : ℝ := testDerivative f x i
def laplacian (f : Domain → ℝ) (x : Domain) : ℝ := ∑ i : Fin 4, derivative (derivative f i) i x

theorem smooth_derivative {f : Domain → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (derivative f i) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem compact_derivative {f : Domain → ℝ} (hs : HasCompactSupport f) (i : Fin 4) :
    HasCompactSupport (derivative f i) := hs.fderiv_apply ℝ _

theorem smooth_laplacian {f : Domain → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (laplacian f) := ContDiff.sum fun i _ => smooth_derivative (smooth_derivative hf i) i

theorem compact_laplacian {f : Domain → ℝ} (hs : HasCompactSupport f) :
    HasCompactSupport (laplacian f) := by
  unfold laplacian
  simp_rw [Fin.sum_univ_four]
  exact
    (((compact_derivative (compact_derivative hs 0) 0).add
      (compact_derivative (compact_derivative hs 1) 1)).add
      (compact_derivative (compact_derivative hs 2) 2)).add
      (compact_derivative (compact_derivative hs 3) 3)

theorem integral_parts {f g : Domain → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsg : HasCompactSupport g) (i : Fin 4) :
    (∫ x : Domain, f x*derivative g i x) = -(∫ x : Domain, derivative f i x*g x) := by
  have hi1 : Integrable (fun x => derivative f i x*g x) volume :=
    ((smooth_derivative hf i).continuous.mul hg.continuous).integrable_of_hasCompactSupport hsg.mul_left
  have hi2 : Integrable (fun x => f x*derivative g i x) volume :=
    (hf.continuous.mul (smooth_derivative hg i).continuous).integrable_of_hasCompactSupport (compact_derivative hsg i).mul_left
  have hi0 : Integrable (fun x => f x*g x) volume :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hsg.mul_left
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) hi1 hi2 hi0
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

theorem integral_laplacian_comm {f g : Domain → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsg : HasCompactSupport g) :
    (∫ x : Domain, f x*laplacian g x) = ∫ x : Domain, laplacian f x*g x := by
  have hterm (i : Fin 4) : (∫ x : Domain, f x*derivative (derivative g i) i x) =
      ∫ x : Domain, derivative (derivative f i) i x*g x := by
    rw [integral_parts hf (smooth_derivative hg i) (compact_derivative hsg i) i,
      integral_parts (smooth_derivative hf i) hg hsg i,neg_neg]
  have hi1 (i : Fin 4) : Integrable (fun x => f x*derivative (derivative g i) i x) volume :=
    (hf.continuous.mul (smooth_derivative (smooth_derivative hg i) i).continuous).integrable_of_hasCompactSupport
      (compact_derivative (compact_derivative hsg i) i).mul_left
  have hi2 (i : Fin 4) : Integrable (fun x => derivative (derivative f i) i x*g x) volume :=
    ((smooth_derivative (smooth_derivative hf i) i).continuous.mul hg.continuous).integrable_of_hasCompactSupport hsg.mul_left
  simp only [laplacian,Finset.mul_sum,Finset.sum_mul]
  rw [integral_finsetSum Finset.univ (fun i _ => hi1 i),integral_finsetSum Finset.univ (fun i _ => hi2 i)]
  exact Finset.sum_congr rfl fun i _ => hterm i

theorem integral_regularized_laplacian {ε : ℝ} (hε : 0 < ε)
    (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    (∫ x : Domain, regularized ε x*laplacian f x) = -(∫ x : Domain, source ε x*f x) := by
  rw [integral_laplacian_comm (contDiff_regularized hε) hf hs]
  have he : laplacian (regularized ε) = fun x => -source ε x := by
    funext x
    exact neg_eq_iff_eq_neg.mp (negative_laplacian hε x)
  rw [he]
  simp only [neg_mul,integral_neg]

def boundedTest (f : Domain → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) : Domain →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f,hf⟩
    (2*Classical.choose (hs.exists_bound_of_continuous hf)) (by
      intro x y
      have hx := Classical.choose_spec (hs.exists_bound_of_continuous hf) x
      have hy := Classical.choose_spec (hs.exists_bound_of_continuous hf) y
      exact (dist_le_norm_add_norm (f x) (f y)).trans (by linarith))

theorem integral_source_test_tendsto {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) (f : Domain → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun n => ∫ x : Domain, source (ε n) x*f x) atTop (𝓝 (4*Real.pi^2*f 0)) := by
  have h := (integral_density_test_tendsto hε hlim (boundedTest f hf hs)).const_mul (4*Real.pi^2)
  have he (n : ℕ) : (4*Real.pi^2)*(∫ x : Domain, density (ε n) x*boundedTest f hf hs x) =
      ∫ x : Domain, source (ε n) x*f x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (4*Real.pi^2)*(source (ε n) x/(4*Real.pi^2)*f x) = _
      field_simp
  exact h.congr' (Eventually.of_forall he)

def scale (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹
theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem scale_tendsto : Tendsto scale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

theorem fundamental_solution (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) :
    (∫ x : Domain, potential x*(-laplacian f x)) = 4*Real.pi^2*f 0 := by
  have hL := integral_regularized_test_tendsto scale_pos scale_tendsto
    (laplacian f) (smooth_laplacian hf).continuous (compact_laplacian hs)
  have hR := (integral_source_test_tendsto scale_pos scale_tendsto f hf.continuous hs).neg
  have he : (fun n => ∫ x : Domain, regularized (scale n) x*laplacian f x) =
      (fun n => -(∫ x : Domain, source (scale n) x*f x)) :=
    funext fun n => integral_regularized_laplacian (scale_pos n) f hf hs
  rw [he] at hL
  have hi := tendsto_nhds_unique hL hR
  simp only [mul_neg,integral_neg]
  linarith

def normalizedPotential (x : Domain) : ℝ := potential x/(4*Real.pi^2)

theorem normalized_fundamental_solution (f : Domain → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    (∫ x : Domain, normalizedPotential x*(-laplacian f x)) = f 0 := by
  have he : (fun x : Domain => normalizedPotential x*(-laplacian f x)) =
      (fun x => (potential x*(-laplacian f x))/(4*Real.pi^2)) := by
    funext x
    unfold normalizedPotential
    ring
  rw [he,integral_div,fundamental_solution f hf hs]
  field_simp

theorem normalizedPotential_locallyIntegrable :
    LocallyIntegrable normalizedPotential (volume : Measure Domain) := by
  intro x
  obtain ⟨s,hs,hi⟩ := potential_locallyIntegrable x
  exact ⟨s,hs,hi.div_const _⟩

end
end YangMillsUniqueness.Spatial.NewtonFundamentalSolutionDistribution
