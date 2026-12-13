import YangMillsUniqueness.Spatial.NewtonFundamentalSolutionMass
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A normalized actual approximate point source

The nonnegative normalized negative Laplacian of the smooth Newton
regularization has integral one. Its genuine four-dimensional scaling
transports tests to a fixed integrable density, so dominated convergence
proves convergence against every bounded continuous test to its value
at zero. No concentration, mass or approximate-identity premise is used.
-/

namespace YangMillsUniqueness.Spatial.NewtonFundamentalSolutionApproximateIdentity
noncomputable section
open MeasureTheory Geometry Set Filter Metric
open WeakCoulombAlignment FourDimensionalNewtonKernel
open NewtonFundamentalSolutionRegularization NewtonFundamentalSolutionMass
open scoped Topology BigOperators BoundedContinuousFunction
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 2

def density (ε : ℝ) (x : Domain) : ℝ := source ε x / (4*Real.pi^2)

theorem density_nonneg (ε : ℝ) (x : Domain) : 0 ≤ density ε x :=
  div_nonneg (source_nonneg ε x) (by positivity)

theorem density_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (density ε) (volume : Measure Domain) :=
  (source_integrable hε).div_const _

theorem integral_density {ε : ℝ} (hε : 0 < ε) : (∫ x : Domain, density ε x) = 1 := by
  change (∫ x : Domain, source ε x/(4*Real.pi^2)) = 1
  rw [integral_div,integral_source hε]
  exact div_self (by positivity)

theorem regularized_scale {ε : ℝ} (hε : 0 < ε) (x : Domain) :
    regularized ε (ε • x) = (ε^2)⁻¹*regularized 1 x := by
  unfold regularized denominator squareNorm
  rw [norm_smul,Real.norm_of_nonneg hε.le]
  have hn : 1+‖x‖^2 ≠ 0 := by positivity
  field_simp

theorem density_scale {ε : ℝ} (hε : 0 < ε) (x : Domain) :
    density ε (ε • x) = (ε^4)⁻¹*density 1 x := by
  unfold density source
  rw [regularized_scale hε]
  have he := hε.ne'
  field_simp

theorem integral_density_test_scale {ε : ℝ} (hε : 0 < ε) (f : Domain → ℝ) :
    (∫ x : Domain, density ε x*f x) = ∫ y : Domain, density 1 y*f (ε • y) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure Domain)
    (fun x => density ε x*f x) ε (hR := hε.le)
  simp only [finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul] at h
  have heq : (fun x : Domain => density ε (ε • x)*f (ε • x)) =
      (fun x : Domain => (ε^4)⁻¹*(density 1 x*f (ε • x))) := by
    funext x
    rw [density_scale hε]
    ring
  rw [heq,integral_const_mul] at h
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 4 hε.ne')) h).symm

theorem integrable_density_scaled_test (ε : ℝ) (f : Domain →ᵇ ℝ) :
    Integrable (fun y : Domain => density 1 y*f (ε • y)) volume := by
  have hc : Continuous (fun y : Domain => f (ε • y)) := by
    simpa only [Function.comp_def, Pi.smul_apply', id_eq] using
      f.continuous.comp ((continuous_const (y := ε)).smul continuous_id)
  apply ((density_integrable (by norm_num : (0 : ℝ)<1)).mul_const ‖f‖).mono'
    (f := fun y : Domain => density 1 y * f (ε • y))
    ((density_integrable (by norm_num : (0 : ℝ)<1)).aestronglyMeasurable.mul hc.aestronglyMeasurable)
  exact Eventually.of_forall fun y => by
    change ‖density 1 y*f (ε • y)‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (density_nonneg 1 y)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (density_nonneg 1 y)

theorem integral_density_test_tendsto {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) (f : Domain →ᵇ ℝ) :
    Tendsto (fun n => ∫ x : Domain, density (ε n) x*f x) atTop (𝓝 (f 0)) := by
  have hs : Tendsto (fun n => ∫ y : Domain, density 1 y*f (ε n • y)) atTop
      (𝓝 (∫ y : Domain, density 1 y*f 0)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => density 1 y*‖f‖)
    · intro n
      have hc : Continuous (fun y : Domain => f (ε n • y)) := by
        simpa only [Function.comp_def, Pi.smul_apply', id_eq] using
          f.continuous.comp ((continuous_const (y := ε n)).smul continuous_id)
      exact (density_integrable (by norm_num : (0 : ℝ)<1)).aestronglyMeasurable.mul hc.aestronglyMeasurable
    · exact (density_integrable (by norm_num : (0 : ℝ)<1)).mul_const ‖f‖
    · intro n
      exact Eventually.of_forall fun y => by
        rw [norm_mul,Real.norm_of_nonneg (density_nonneg 1 y)]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (density_nonneg 1 y)
    · exact Eventually.of_forall fun y => tendsto_const_nhds.mul
        ((f.continuous.continuousAt.tendsto).comp (by simpa only [zero_smul] using hlim.smul_const y))
  rw [integral_mul_const,integral_density (by norm_num : (0 : ℝ)<1),one_mul] at hs
  exact hs.congr' (Eventually.of_forall fun n => (integral_density_test_scale (hε n) f).symm)

end
end YangMillsUniqueness.Spatial.NewtonFundamentalSolutionApproximateIdentity
