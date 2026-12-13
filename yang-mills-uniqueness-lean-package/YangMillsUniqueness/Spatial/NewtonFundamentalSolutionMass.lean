import YangMillsUniqueness.Spatial.NewtonFundamentalSolutionRegularization
import YangMillsUniqueness.Spatial.BallBoundedPotentialUnit

/-!
# Exact total mass of the positive regularized Newton source

The radial primitive is explicit. Its nonnegative derivative is integrable
on positive radii by the actual improper fundamental theorem of calculus.
The proved polar integration formula then gives the true four-dimensional
Lebesgue integral, equal to `4*pi^2` for every positive regularization scale.
-/

namespace YangMillsUniqueness.Spatial.NewtonFundamentalSolutionMass
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment FourDimensionalNewtonKernel
open NewtonFundamentalSolutionRegularization
open scoped Topology BigOperators
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 2

def radialSource (ε r : ℝ) : ℝ := r^3*(8*ε^2*((ε^2+r^2)⁻¹)^3)
def primitive (ε r : ℝ) : ℝ :=
  2-4*ε^2*(ε^2+r^2)⁻¹+2*ε^4*((ε^2+r^2)⁻¹)^2

theorem radialSource_nonneg {r : ℝ} (hr : 0 ≤ r) (ε : ℝ) : 0 ≤ radialSource ε r := by
  unfold radialSource
  positivity

theorem hasDerivAt_primitive {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (primitive ε) (radialSource ε r) r := by
  have hden : ε^2+r^2 ≠ 0 := by positivity
  have hi := (hasDerivAt_inv hden).comp r (((hasDerivAt_id r).pow 2).const_add (ε^2))
  have hd := ((hasDerivAt_const r (2 : ℝ)).sub (hi.const_mul (4*ε^2))).add
    ((hi.pow 2).const_mul (2*ε^4))
  change HasDerivAt (fun y => 2-4*ε^2*(ε^2+y^2)⁻¹+2*ε^4*((ε^2+y^2)⁻¹)^2) _ r at hd
  unfold primitive
  convert hd using 1
  dsimp [radialSource, Function.comp_def]
  field_simp
  ring

theorem primitive_tendsto (ε : ℝ) : Tendsto (primitive ε) atTop (𝓝 2) := by
  have hi : Tendsto (fun r : ℝ => (ε^2+r^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (ε^2)
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  have h := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (2 : ℝ)) atTop (𝓝 2)).sub
    (hi.const_mul (4*ε^2))).add ((hi.pow 2).const_mul (2*ε^4))
  unfold primitive
  simpa only [mul_zero,zero_pow (by norm_num : 2 ≠ 0),sub_zero,add_zero] using h

theorem primitive_zero {ε : ℝ} (hε : 0 < ε) : primitive ε 0 = 0 := by
  unfold primitive
  simp only [zero_pow (by norm_num : 2 ≠ 0),add_zero]
  field_simp
  ring

theorem radialSource_integrable {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (radialSource ε) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun r _ => hasDerivAt_primitive hε r)
    (fun _ hr => radialSource_nonneg hr.le ε) (primitive_tendsto ε)

theorem integral_radialSource {ε : ℝ} (hε : 0 < ε) :
    (∫ r in Ioi (0 : ℝ), radialSource ε r) = 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hasDerivAt_primitive hε r)
    (radialSource_integrable hε) (primitive_tendsto ε)
  simpa only [primitive_zero hε,sub_zero] using h

theorem source_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (source ε) (volume : Measure Domain) := by
  change Integrable (fun x : Domain => (fun r : ℝ => 8*ε^2*((ε^2+r^2)⁻¹)^3) ‖x‖) volume
  apply (integrable_fun_norm_addHaar (volume : Measure Domain)
    (f := fun r : ℝ => 8*ε^2*((ε^2+r^2)⁻¹)^3)).2
  have h := radialSource_integrable hε
  unfold radialSource at h
  simpa only [finrank_euclideanSpace,Fintype.card_fin,Nat.reduceSub,smul_eq_mul] using h

theorem unit_ball_volume : (volume : Measure Domain).real (Metric.ball 0 1) = Real.pi^2/2 := by
  have h := BallBoundedPotentialUnit.ball_volume_eq (0 : Domain) (r := 1) (by norm_num)
  simpa only [domainMeasure,Measure.real,Measure.restrict_apply_univ,
    BallBoundedPotentialUnit.unitVolume,one_pow,mul_one] using h

theorem integral_source {ε : ℝ} (hε : 0 < ε) :
    (∫ x : Domain, source ε x) = 4*Real.pi^2 := by
  change (∫ x : Domain, (fun r : ℝ => 8*ε^2*((ε^2+r^2)⁻¹)^3) ‖x‖) = _
  rw [integral_fun_norm_addHaar (volume : Measure Domain) (fun r : ℝ => 8*ε^2*((ε^2+r^2)⁻¹)^3)]
  simp only [finrank_euclideanSpace,Fintype.card_fin,Nat.reduceSub,smul_eq_mul,nsmul_eq_mul]
  change (4 : ℝ)*(volume.real (Metric.ball (0 : Domain) 1)*(∫ r in Ioi (0 : ℝ), radialSource ε r)) = _
  rw [unit_ball_volume,integral_radialSource hε]
  ring

end
end YangMillsUniqueness.Spatial.NewtonFundamentalSolutionMass
