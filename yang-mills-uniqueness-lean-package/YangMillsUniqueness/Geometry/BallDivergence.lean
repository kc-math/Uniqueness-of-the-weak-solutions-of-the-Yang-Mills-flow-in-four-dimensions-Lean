import YangMillsUniqueness.Geometry.BallFluxSign
import YangMillsUniqueness.Geometry.BallTraceEstimate

/-!
# Exact boundary flux on Euclidean four-balls

The sphere measure is the actual Haar-to-sphere measure on unit directions.
The formula uses the unnormalised radial flux, so its scaling is `r ^ 2`.
-/

namespace YangMillsUniqueness.Geometry.BallDivergence

noncomputable section
open MeasureTheory Set Metric Filter
open BallFluxSign BallTraceEstimate Spatial.RadialCollarMaps
open scoped Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

private def weight (r s : ℝ) : ℝ := Real.smoothTransition (2 * s / r ^ 2 - 1)

private theorem weight_contDiff (r : ℝ) : ContDiff ℝ 1 (weight r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).div_const _ |>.sub
    contDiff_const)

private theorem weight_zero {r : ℝ} (hr : 0 < r) {x : EuclideanFour}
    (hx : ‖x‖ < r / 2) : weight r (‖x‖ ^ 2) = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  rw [sub_nonpos, div_le_iff₀ hr2]
  nlinarith [norm_nonneg x]

private theorem weight_boundary {r : ℝ} (hr : 0 < r) : weight r (r ^ 2) = 1 := by
  dsimp only [weight]
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hr.ne')]
  norm_num

private def angular (r : ℝ) (g : EuclideanFour → ℝ) (x : EuclideanFour) : ℝ :=
  g (radialMap 0 r 0 x)

private theorem angular_contDiffAt (r : ℝ) {g : EuclideanFour → ℝ}
    (hg : ContDiff ℝ 1 g) {x : EuclideanFour} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (angular r g) x :=
  hg.contDiffAt.comp x (contDiffAt_radialMap 0 r 0 hx)

private theorem radialDerivative_self (r : ℝ) {x : EuclideanFour} (hx : x ≠ 0) :
    radialDerivative 0 r 0 x x = 0 := by
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  simp only [radialDerivative, zero_add, one_mul, sub_zero,
    sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, radialProjection_apply, real_inner_self_eq_norm_sq,
    inv_mul_cancel₀ hn, one_smul, sub_self]

private theorem angular_derivative_self (r : ℝ) {g : EuclideanFour → ℝ}
    (hg : ContDiff ℝ 1 g) {x : EuclideanFour} (hx : x ≠ 0) :
    fderiv ℝ (angular r g) x x = 0 := by
  have hd := (hg.differentiable (by simp) (radialMap 0 r 0 x)).hasFDerivAt.comp x
    (hasFDerivAt_radialMap 0 r 0 hx)
  rw [show angular r g = g ∘ radialMap 0 r 0 from rfl, hd.fderiv,
    ContinuousLinearMap.comp_apply, radialDerivative_self r hx, map_zero]

private theorem angular_ray (r : ℝ) (g : EuclideanFour → ℝ) (θ : UnitSphere)
    {s : ℝ} (hs : 0 < s) : angular r g (s • θ.1) = g (r • θ.1) := by
  have hn : ‖(θ : EuclideanFour)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.prop
  simp only [angular, radialMap, sub_zero, zero_add, one_mul, norm_smul,
    Real.norm_eq_abs, abs_of_pos hs, hn, mul_one, smul_smul]
  rw [div_mul_cancel₀ _ hs.ne']

private def liftScalar (r : ℝ) (g : EuclideanFour → ℝ) (x : EuclideanFour) : ℝ :=
  weight r (‖x‖ ^ 2) * angular r g x

private theorem liftScalar_contDiff {r : ℝ} (hr : 0 < r) {g : EuclideanFour → ℝ}
    (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (liftScalar r g) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanFour) (half_pos hr)] with y hy
    rw [liftScalar, weight_zero hr (by simpa only [mem_ball_zero_iff] using hy), zero_mul]
  · exact ((weight_contDiff r).contDiffAt.comp x (contDiffAt_id.norm_sq ℝ)).mul
      (angular_contDiffAt r hg hx)

private def lift (r : ℝ) (g : EuclideanFour → ℝ) (x : EuclideanFour) (i : Fin 4) : ℝ :=
  liftScalar r g x * x i

private theorem lift_contDiff {r : ℝ} (hr : 0 < r) {g : EuclideanFour → ℝ}
    (hg : ContDiff ℝ 1 g) (i : Fin 4) : ContDiff ℝ 1 (fun x => lift r g x i) :=
  (liftScalar_contDiff hr hg).mul (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).contDiff

private theorem divergence_lift {r : ℝ} {g : EuclideanFour → ℝ}
    (hg : ContDiff ℝ 1 g) {x : EuclideanFour} (hx : x ≠ 0) :
    divergence (lift r g) x =
      (4 * weight r (‖x‖ ^ 2) + 2 * ‖x‖ ^ 2 * deriv (weight r) (‖x‖ ^ 2)) *
        angular r g x := by
  have hw := (weight_contDiff r).differentiable (by simp) (‖x‖ ^ 2)
  have hsq : HasFDerivAt (fun y : EuclideanFour => ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    simpa only [id_eq, two_smul, ContinuousLinearMap.comp_id] using (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
  have hweight := hw.hasDerivAt.comp_hasFDerivAt x hsq
  have ha := (angular_contDiffAt r hg hx).differentiableAt (by simp)
  have hscalar := hweight.mul ha.hasFDerivAt
  change HasFDerivAt (liftScalar r g) _ x at hscalar
  have he : (∑ i, x i • e i) = x := by
    exact (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x
  have hd (i : Fin 4) : directional (fun y => lift r g y i) i x =
      fderiv ℝ (liftScalar r g) x (e i) * x i + liftScalar r g x := by
    have hcoord : HasFDerivAt (fun y : EuclideanFour => y i)
        (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i) x :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).hasFDerivAt
    change fderiv ℝ (fun y => liftScalar r g y * y i) x (e i) = _
    rw [fderiv_fun_mul hscalar.differentiableAt hcoord.differentiableAt, hcoord.fderiv]
    simp [e, PiLp.single_apply, mul_comm, add_comm]
  have hs : (∑ i, fderiv ℝ (liftScalar r g) x (e i) * x i) =
      fderiv ℝ (liftScalar r g) x x := by
    calc
      _ = ∑ i, fderiv ℝ (liftScalar r g) x (x i • e i) := by
        simp only [map_smul, smul_eq_mul, mul_comm]
      _ = fderiv ℝ (liftScalar r g) x (∑ i, x i • e i) := (map_sum _ _ _).symm
      _ = _ := congrArg (fderiv ℝ (liftScalar r g) x) he
  simp only [divergence, hd, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hs, hscalar.fderiv]
  simp only [add_apply, smul_apply,
    smul_eq_mul,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, angular_derivative_self r hg hx,
    mul_zero, liftScalar]
  ring

private theorem radialFlux_lift {r : ℝ} (hr : 0 < r) (g : EuclideanFour → ℝ)
    {x : EuclideanFour} (hx : x ∈ sphere (0 : EuclideanFour) r) :
    radialFlux 0 (lift r g) x = r ^ 2 * g x := by
  have hn : ‖x‖ = r := mem_sphere_zero_iff_norm.1 hx
  have hp : radialMap 0 r 0 x = x := radialMap_eq_self_of_norm_eq 0 hr (by simpa using hn)
  have hs : (∑ i, x i * x i) = ‖x‖ ^ 2 := by
    calc
      _ = ∑ i, (x i) ^ 2 := by simp only [pow_two]
      _ = _ := by simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq x).symm
  calc
    radialFlux 0 (lift r g) x = liftScalar r g x * ∑ i, x i * x i := by
      simp only [radialFlux, lift, sub_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hs, liftScalar, hn, weight_boundary hr, angular, hp]; ring

private theorem integral_divergence_lift {r : ℝ} (hr : 0 < r)
    {g : EuclideanFour → ℝ} (hg : ContDiff ℝ 1 g) :
    (∫ x in ball (0 : EuclideanFour) r, divergence (lift r g) x) =
      r ^ 4 * ∫ θ : UnitSphere, g (r • θ.1) ∂sphereMeasure := by
  have hi : IntegrableOn (divergence (lift r g)) (ball (0 : EuclideanFour) r) :=
    ((continuous_divergence (lift_contDiff hr hg)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  rw [integral_ball_polar _ r hi]
  have he (θ : UnitSphere) :
      (∫ s in Ioo (0 : ℝ) r, s ^ 3 • divergence (lift r g) (s • θ.1)) =
        r ^ 4 * g (r • θ.1) := by
    let k : ℝ → ℝ := fun s =>
      4 * s ^ 3 * weight r (s ^ 2) + 2 * s ^ 5 * deriv (weight r) (s ^ 2)
    have hd (s : ℝ) : HasDerivAt (fun u => u ^ 4 * weight r (u ^ 2)) (k s) s := by
      have hc := ((weight_contDiff r).differentiable (by simp) (s ^ 2)).hasDerivAt.comp s
        ((hasDerivAt_id s).pow 2)
      convert ((hasDerivAt_id s).pow 4).mul hc using 1 <;>
        simp [k, Function.comp_def, Pi.mul_def, Pi.pow_apply]; ring
    have hk : Continuous k := by
      have hw := (weight_contDiff r).continuous
      have hdw := (weight_contDiff r).continuous_deriv le_rfl
      dsimp only [k]
      fun_prop
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hk.intervalIntegrable (a := 0) (b := r))
    have hv : (∫ s in Ioo (0 : ℝ) r, k s) = r ^ 4 := by
      simpa only [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo,
        weight_boundary hr, mul_one, zero_pow (by norm_num : 4 ≠ 0), zero_mul, sub_zero] using hFTC
    calc
      _ = ∫ s in Ioo (0 : ℝ) r, k s * g (r • θ.1) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
        have hn : ‖(θ : EuclideanFour)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.prop
        have hne : s • (θ : EuclideanFour) ≠ 0 :=
          smul_ne_zero (ne_of_gt hs.1) (by intro h; simp [h] at hn)
        rw [divergence_lift hg hne, angular_ray r g θ hs.1]
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1, hn, mul_one, smul_eq_mul, k]
        ring
      _ = _ := by rw [integral_mul_const, hv]
  simp_rw [he]
  exact integral_const_mul _ _

/-- Integrated divergence depends only on the actual radial boundary flux. -/
theorem integral_divergence_eq_of_flux_eq {F G : EuclideanFour → Fin 4 → ℝ}
    (hF : ∀ i, ContDiff ℝ 1 (fun x => F x i))
    (hG : ∀ i, ContDiff ℝ 1 (fun x => G x i)) (c : EuclideanFour)
    {r : ℝ} (hr : 0 < r)
    (he : ∀ x ∈ sphere c r, radialFlux c F x = radialFlux c G x) :
    (∫ x in ball c r, divergence F x) = ∫ x in ball c r, divergence G x := by
  let H : EuclideanFour → Fin 4 → ℝ := fun x i => F x i - G x i
  have hH (i : Fin 4) : ContDiff ℝ 1 (fun x => H x i) := (hF i).sub (hG i)
  have hflux (x : EuclideanFour) (hx : x ∈ sphere c r) : radialFlux c H x = 0 := by
    simp only [radialFlux, H, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (he x hx)
  have hd (x : EuclideanFour) : divergence H x = divergence F x - divergence G x := by
    simp only [divergence, directional, H,
      fderiv_fun_sub ((hF _).differentiable (by simp) x) ((hG _).differentiable (by simp) x),
      sub_apply, Finset.sum_sub_distrib]
  have hi {J : EuclideanFour → Fin 4 → ℝ} (hJ : ∀ i, ContDiff ℝ 1 (fun x => J x i)) :
      IntegrableOn (divergence J) (ball c r) :=
    ((continuous_divergence hJ).continuousOn.integrableOn_compact
      (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hz := integral_divergence_eq_zero hH c hr hflux
  simp_rw [hd] at hz
  rw [integral_sub (hi hF) (hi hG)] at hz
  exact sub_eq_zero.mp hz

/-- The exact divergence theorem on a ball centered at zero. -/
theorem integral_divergence_zero {F : EuclideanFour → Fin 4 → ℝ}
    (hF : ∀ i, ContDiff ℝ 1 (fun x => F x i)) {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0 : EuclideanFour) r, divergence F x) =
      r ^ 2 * ∫ θ : UnitSphere, radialFlux 0 F (r • θ.1) ∂sphereMeasure := by
  let g : EuclideanFour → ℝ := fun x => radialFlux 0 F x / r ^ 2
  have hg : ContDiff ℝ 1 g := by
    apply ContDiff.div_const
    apply ContDiff.sum
    intro i _
    simpa only [sub_zero, PiLp.proj_apply] using
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).contDiff.mul (hF i)
  have he : (∫ x in ball (0 : EuclideanFour) r, divergence F x) =
      ∫ x in ball (0 : EuclideanFour) r, divergence (lift r g) x :=
    integral_divergence_eq_of_flux_eq hF (lift_contDiff hr hg) 0 hr (fun x hx => by
      rw [radialFlux_lift hr g hx]
      dsimp only [g]
      exact (mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')).symm)
  rw [he, integral_divergence_lift hr hg]
  simp only [g, div_eq_mul_inv, integral_mul_const]
  field_simp

/-- The exact flux formula with arbitrary center and physical surface
scaling. Unit directions are the outward unit normal. -/
theorem integral_divergence {F : EuclideanFour → Fin 4 → ℝ}
    (hF : ∀ i, ContDiff ℝ 1 (fun x => F x i)) (c : EuclideanFour)
    {r : ℝ} (hr : 0 < r) :
    (∫ x in ball c r, divergence F x) =
      r ^ 3 * ∫ θ : UnitSphere, (∑ i, θ.1 i * F (c + r • θ.1) i) ∂sphereMeasure := by
  let G : EuclideanFour → Fin 4 → ℝ := fun x i => F (c + x) i
  have hG (i : Fin 4) : ContDiff ℝ 1 (fun x => G x i) :=
    (hF i).comp (contDiff_const.add contDiff_id)
  have hd (x : EuclideanFour) : divergence G x = divergence F (c + x) := by
    apply Finset.sum_congr rfl
    intro i _
    have h := ((hF i).differentiable (by simp) (c + x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_add c)
    change HasFDerivAt (fun y => F (c + y) i) _ x at h
    change fderiv ℝ (fun y => F (c + y) i) x (e i) = _
    rw [h.fderiv]
    rfl
  have h := integral_divergence_zero hG hr
  simp_rw [hd] at h
  rw [integral_ball_translate (divergence F) c r] at h
  rw [h]
  have he (θ : UnitSphere) : radialFlux 0 G (r • θ.1) =
      r * ∑ i, θ.1 i * F (c + r • θ.1) i := by
    simp only [radialFlux, sub_zero, G, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [he]
  rw [integral_const_mul]
  ring

end
end YangMillsUniqueness.Geometry.BallDivergence
