import YangMillsUniqueness.Geometry.CoordinateCurvature
import YangMillsUniqueness.Spatial.BallPoincare
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polar integration and smooth traces on Euclidean four-balls

The sphere measure in this file is the actual measure `volume.toSphere` on
unit vectors. A radius-r boundary integral is parametrized by `x₀ + r • θ`;
its surface-area scaling is `r ^ 3`.
-/

namespace YangMillsUniqueness.Geometry.BallTraceEstimate

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal ContDiff

abbrev UnitSphere := sphere (0 : EuclideanFour) 1
abbrev sphereMeasure : Measure UnitSphere := (volume : Measure EuclideanFour).toSphere
abbrev radialMeasure : Measure (Ioi (0 : ℝ)) := Measure.volumeIoiPow 3

private theorem polar_reconstruct (x : ({0}ᶜ : Set EuclideanFour)) :
    ((homeomorphUnitSphereProd EuclideanFour x).2 : ℝ) •
      ((homeomorphUnitSphereProd EuclideanFour x).1 : EuclideanFour) = x := by
  exact congrArg Subtype.val ((homeomorphUnitSphereProd EuclideanFour).symm_apply_apply x)

/-- Genuine nonradial polar-coordinate integrability in dimension four. -/
theorem integrable_polar_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanFour → F) :
    Integrable (fun p : UnitSphere × Ioi (0 : ℝ) => f (p.2.1 • p.1.1))
      (sphereMeasure.prod radialMeasure) ↔ Integrable f volume := by
  have hp := (volume : Measure EuclideanFour).measurePreserving_homeomorphUnitSphereProd
  have hi := hp.integrable_comp_emb (Homeomorph.measurableEmbedding _)
    (g := fun p => f (p.2.1 • p.1.1))
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hi
  simp only [Function.comp_def, polar_reconstruct] at hi
  rw [← hi]
  change Integrable (f ∘ Subtype.val) _ ↔ _
  rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton 0).compl]
  simp only [IntegrableOn, restrict_compl_singleton]

/-- Nonradial polar integration with the actual Haar-to-sphere measure. -/
theorem integral_polar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanFour → F) :
    ∫ x, f x = ∫ p : UnitSphere × Ioi (0 : ℝ), f (p.2.1 • p.1.1)
      ∂(sphereMeasure.prod radialMeasure) := by
  calc
    ∫ x, f x = ∫ x : ({0}ᶜ : Set EuclideanFour), f x
        ∂((volume : Measure EuclideanFour).comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton 0).compl, restrict_compl_singleton]
    _ = _ := by
      have h := (volume : Measure EuclideanFour).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) (fun p => f (p.2.1 • p.1.1))
      simpa only [finrank_euclideanSpace, Fintype.card_fin, polar_reconstruct] using h

/-- Fubini form of polar integration. -/
theorem integral_polar_iterated {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanFour → F) (hf : Integrable f volume) :
    ∫ x, f x = ∫ θ : UnitSphere, ∫ s : Ioi (0 : ℝ), f (s.1 • θ.1)
      ∂radialMeasure ∂sphereMeasure := by
  rw [integral_polar f, integral_prod _ ((integrable_polar_iff f).2 hf)]

/-- The radial measure is precisely `s³ ds` on positive radii. -/
theorem integral_radialMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) :
    ∫ s : Ioi (0 : ℝ), g s ∂radialMeasure = ∫ s in Ioi (0 : ℝ), s ^ 3 • g s := by
  unfold radialMeasure Measure.volumeIoiPow
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_subtype_coe.pow_const 3).ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  calc
    _ = ∫ s : Ioi (0 : ℝ), s.1 ^ 3 • g s.1 ∂(volume.comap Subtype.val) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun s => by simp only [ENNReal.toReal_ofReal (pow_nonneg s.prop.le 3)])
    _ = _ := integral_subtype_comap measurableSet_Ioi (fun s => s ^ 3 • g s)

/-- Ball polar integration, valid for any genuinely integrable field. -/
theorem integral_ball_polar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanFour → F) (r : ℝ) (hf : IntegrableOn f (ball 0 r)) :
    ∫ x in ball (0 : EuclideanFour) r, f x =
      ∫ θ : UnitSphere, ∫ s in Ioo (0 : ℝ) r, s ^ 3 • f (s • θ.1) ∂volume
        ∂sphereMeasure := by
  rw [← integral_indicator measurableSet_ball]
  rw [integral_polar_iterated _ ((integrable_indicator_iff measurableSet_ball).2 hf)]
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [integral_radialMeasure (fun s => (ball (0 : EuclideanFour) r).indicator f (s • θ.1))]
  have hn : ‖(θ : EuclideanFour)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.prop
  have heq : (fun s : ℝ => s ^ 3 • (ball (0 : EuclideanFour) r).indicator f (s • θ.1))
      =ᵐ[volume.restrict (Ioi 0)] (Iio r).indicator (fun s => s ^ 3 • f (s • θ.1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hn' : s • θ.1 ∈ ball (0 : EuclideanFour) r ↔ s < r := by
      simp only [mem_ball_zero_iff, norm_smul, hn, mul_one, Real.norm_eq_abs,
        abs_of_pos (mem_Ioi.1 hs)]
    by_cases hsr : s < r <;> simp [hn', hsr]
  rw [integral_congr_ae heq, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  congr 2
  exact Iio_inter_Ioi

/-- Continuous data have a continuous radial integral, including at zero. -/
theorem continuous_ray_integral (g : EuclideanFour → ℝ) (hg : Continuous g) (r : ℝ) :
    Continuous (fun θ : UnitSphere => ∫ s in Ioo (0 : ℝ) r, s ^ 3 * g (s • θ.1)) := by
  have hc : Continuous (fun θ : UnitSphere => ∫ s in Icc (0 : ℝ) r,
      s ^ 3 * g (s • θ.1)) :=
    continuous_parametric_integral_of_continuous (by fun_prop) isCompact_Icc
  simpa only [integral_Icc_eq_integral_Ioo] using hc

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The weighted one-dimensional energy calculation behind the trace bound.
The derivative is the genuine Frechet derivative of the smooth field. -/
theorem ray_trace_bound (f : EuclideanFour → F) (hf : ContDiff ℝ 1 f)
    {r : ℝ} (hr : 0 < r) (θ : UnitSphere) :
    r ^ 4 * ‖f (r • θ.1)‖ ^ 2 ≤
      5 * (∫ s in Ioo (0 : ℝ) r, s ^ 3 * ‖f (s • θ.1)‖ ^ 2) +
      r ^ 2 * (∫ s in Ioo (0 : ℝ) r, s ^ 3 * ‖fderiv ℝ f (s • θ.1)‖ ^ 2) := by
  have hn : ‖(θ : EuclideanFour)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.prop
  let g : ℝ → ℝ := fun s => 4 * s ^ 3 * ‖f (s • θ.1)‖ ^ 2 +
    s ^ 4 * (2 * inner ℝ (f (s • θ.1)) (fderiv ℝ f (s • θ.1) θ.1))
  have hd (s : ℝ) : HasDerivAt (fun u => u ^ 4 * ‖f (u • θ.1)‖ ^ 2) (g s) s := by
    have hline := (hasDerivAt_id s).smul_const θ.1
    have hcomp := (hf.differentiable (by simp) (s • θ.1)).hasFDerivAt.comp_hasDerivAt s hline
    convert ((hasDerivAt_id s).pow 4).mul hcomp.norm_sq using 1
    <;> simp [g, Pi.mul_def, Pi.pow_def]
  have hgc : Continuous g := by
    dsimp [g]
    exact (((continuous_const.mul (continuous_id.pow 3)).mul
      ((hf.continuous.comp (continuous_id.smul continuous_const)).norm.pow 2))).add
      ((continuous_id.pow 4).mul (continuous_const.mul
        ((hf.continuous.comp (continuous_id.smul continuous_const)).inner
          (((hf.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply
            continuous_const))))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hgc.intervalIntegrable (a := 0) (b := r))
  have hupper : Continuous (fun s : ℝ => 5 * (s ^ 3 * ‖f (s • θ.1)‖ ^ 2) +
      r ^ 2 * (s ^ 3 * ‖fderiv ℝ f (s • θ.1)‖ ^ 2)) := by
    have hfc := hf.continuous
    have hDc := hf.continuous_fderiv (by simp)
    fun_prop
  have hbound := intervalIntegral.integral_mono_on (μ := volume) hr.le
    (hgc.intervalIntegrable (a := 0) (b := r)) (hupper.intervalIntegrable (a := 0) (b := r))
    (fun s (hs : s ∈ Icc 0 r) => show g s ≤ _ from by
      have hnD : ‖fderiv ℝ f (s • θ.1) θ.1‖ ≤ ‖fderiv ℝ f (s • θ.1)‖ := by
        simpa only [hn, mul_one] using (fderiv ℝ f (s • θ.1)).le_opNorm θ.1
      have hi : inner ℝ (f (s • θ.1)) (fderiv ℝ f (s • θ.1) θ.1) ≤
          ‖f (s • θ.1)‖ * ‖fderiv ℝ f (s • θ.1)‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnD (norm_nonneg _))
      have hcross : 2 * s * inner ℝ (f (s • θ.1)) (fderiv ℝ f (s • θ.1) θ.1) ≤
          ‖f (s • θ.1)‖ ^ 2 + r ^ 2 * ‖fderiv ℝ f (s • θ.1)‖ ^ 2 := by
        have hi' := mul_le_mul_of_nonneg_left hi (show (0 : ℝ) ≤ 2 * s from mul_nonneg (by norm_num) hs.1)
        have hsqr : s ^ 2 ≤ r ^ 2 := sq_le_sq₀ hs.1 hr.le |>.2 hs.2
        have hsqD := mul_le_mul_of_nonneg_right hsqr (sq_nonneg ‖fderiv ℝ f (s • θ.1)‖)
        nlinarith [sq_nonneg (‖f (s • θ.1)‖ - s * ‖fderiv ℝ f (s • θ.1)‖)]
      have hmul := mul_le_mul_of_nonneg_left hcross (pow_nonneg hs.1 3)
      dsimp [g]
      nlinarith)
  have hfint : IntervalIntegrable (fun s : ℝ => s ^ 3 * ‖f (s • θ.1)‖ ^ 2) volume 0 r :=
    ((continuous_id.pow 3).mul ((hf.continuous.comp (continuous_id.smul continuous_const)).norm.pow 2)).intervalIntegrable 0 r
  have hDint : IntervalIntegrable (fun s : ℝ => s ^ 3 * ‖fderiv ℝ f (s • θ.1)‖ ^ 2) volume 0 r :=
    ((continuous_id.pow 3).mul (((hf.continuous_fderiv (by simp)).comp
      (continuous_id.smul continuous_const)).norm.pow 2)).intervalIntegrable 0 r
  rw [hFTC, intervalIntegral.integral_add (hfint.const_mul 5) (hDint.const_mul (r ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hbound
  simpa only [zero_pow (by norm_num : 4 ≠ 0), zero_mul, sub_zero,
    intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo] using hbound

/-- Genuine smooth L² trace estimate on the radius-r sphere.  The integral
on unit vectors is multiplied by its actual surface scaling `r³`. -/
theorem smooth_trace_bound (f : EuclideanFour → F) (hf : ContDiff ℝ 1 f)
    {r : ℝ} (hr : 0 < r) :
    r ^ 3 * (∫ θ : UnitSphere, ‖f (r • θ.1)‖ ^ 2 ∂sphereMeasure) ≤
      (5 / r) * (∫ x in ball (0 : EuclideanFour) r, ‖f x‖ ^ 2) +
      r * (∫ x in ball (0 : EuclideanFour) r, ‖fderiv ℝ f x‖ ^ 2) := by
  have hfc := hf.continuous
  have hDc := hf.continuous_fderiv (by simp)
  have htrace : Integrable (fun θ : UnitSphere => ‖f (r • θ.1)‖ ^ 2) sphereMeasure := by
    have hc : Continuous (fun θ : UnitSphere => ‖f (r • θ.1)‖ ^ 2) := by fun_prop
    simpa only [integrableOn_univ] using hc.continuousOn.integrableOn_compact isCompact_univ
  have hF : Integrable (fun θ : UnitSphere => ∫ s in Ioo (0 : ℝ) r,
      s ^ 3 * ‖f (s • θ.1)‖ ^ 2) sphereMeasure := by
    simpa only [integrableOn_univ, Pi.pow_apply] using
      (continuous_ray_integral _ (hfc.norm.pow 2) r).continuousOn.integrableOn_compact isCompact_univ
  have hD : Integrable (fun θ : UnitSphere => ∫ s in Ioo (0 : ℝ) r,
      s ^ 3 * ‖fderiv ℝ f (s • θ.1)‖ ^ 2) sphereMeasure := by
    simpa only [integrableOn_univ, Pi.pow_apply] using
      (continuous_ray_integral _ (hDc.norm.pow 2) r).continuousOn.integrableOn_compact isCompact_univ
  have hbound := integral_mono (htrace.const_mul (r ^ 4))
    ((hF.const_mul 5).add (hD.const_mul (r ^ 2))) (ray_trace_bound f hf hr)
  simp only [Pi.add_apply] at hbound
  rw [integral_const_mul, integral_add (hF.const_mul 5) (hD.const_mul (r ^ 2)),
    integral_const_mul, integral_const_mul] at hbound
  have hFi : IntegrableOn (fun x => ‖f x‖ ^ 2) (ball (0 : EuclideanFour) r) :=
    ((hfc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hDi : IntegrableOn (fun x => ‖fderiv ℝ f x‖ ^ 2) (ball (0 : EuclideanFour) r) :=
    ((hDc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hpF := integral_ball_polar (fun x => ‖f x‖ ^ 2) r hFi
  have hpD := integral_ball_polar (fun x => ‖fderiv ℝ f x‖ ^ 2) r hDi
  simp only [smul_eq_mul] at hpF hpD
  rw [← hpF, ← hpD] at hbound
  have hdiv := (div_le_div_iff_of_pos_right hr).2 hbound
  convert hdiv using 1 <;> field_simp

/-- Matrix-valued version with the actual Hilbert norm of the four
coordinate derivatives, suitable for the weak Sobolev graph. -/
theorem smooth_trace_bound_coordinateGradient {rank : ℕ}
    (f : EuclideanFour → MatrixFiber rank) (hf : ContDiff ℝ 1 f)
    {r : ℝ} (hr : 0 < r) :
    r ^ 3 * (∫ θ : UnitSphere, ‖f (r • θ.1)‖ ^ 2 ∂sphereMeasure) ≤
      (5 / r) * (∫ x in ball (0 : EuclideanFour) r, ‖f x‖ ^ 2) +
      r * (∫ x in ball (0 : EuclideanFour) r,
        ‖Spatial.BallPoincare.coordinateGradient f x‖ ^ 2) := by
  apply (smooth_trace_bound f hf hr).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hr.le
  apply integral_mono
  · exact (((hf.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  · exact (((Spatial.BallPoincare.continuous_coordinateGradient hf).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  · exact Spatial.BallPoincare.fderiv_norm_sq_le_coordinateGradient f

/-- Translation of ball integrals uses Haar measure, not a new volume input. -/
theorem integral_ball_translate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : EuclideanFour → V) (x₀ : EuclideanFour) (r : ℝ) :
    ∫ x in ball (0 : EuclideanFour) r, g (x₀ + x) = ∫ x in ball x₀ r, g x := by
  have h := (measurePreserving_add_left (volume : Measure EuclideanFour) x₀).setIntegral_preimage_emb
    (Homeomorph.addLeft x₀).measurableEmbedding g (ball x₀ r)
  have heq : (fun x : EuclideanFour => x₀ + x) ⁻¹' ball x₀ r = ball 0 r := by
    ext x
    simp [mem_ball, dist_eq_norm]
  rw [heq] at h
  exact h

/-- Smooth matrix trace inequality on a ball with arbitrary center. -/
theorem smooth_trace_bound_ball {rank : ℕ} (x₀ : EuclideanFour)
    (f : EuclideanFour → MatrixFiber rank) (hf : ContDiff ℝ 1 f)
    {r : ℝ} (hr : 0 < r) :
    r ^ 3 * (∫ θ : UnitSphere, ‖f (x₀ + r • θ.1)‖ ^ 2 ∂sphereMeasure) ≤
      (5 / r) * (∫ x in ball x₀ r, ‖f x‖ ^ 2) +
      r * (∫ x in ball x₀ r, ‖Spatial.BallPoincare.coordinateGradient f x‖ ^ 2) := by
  have ht : ContDiff ℝ 1 (fun x : EuclideanFour => f (x₀ + x)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have hgrad (x : EuclideanFour) :
      Spatial.BallPoincare.coordinateGradient (fun y => f (x₀ + y)) x =
        Spatial.BallPoincare.coordinateGradient f (x₀ + x) := by
    have hd := (hf.differentiable (by simp) (x₀ + x)).hasFDerivAt.comp x
      ((hasFDerivAt_const x₀ x).add (hasFDerivAt_id x))
    have hfd : fderiv ℝ (fun y => f (x₀ + y)) x = fderiv ℝ f (x₀ + x) := by
      simpa only [Function.comp_def, zero_add, ContinuousLinearMap.comp_id] using hd.fderiv
    simp only [Spatial.BallPoincare.coordinateGradient, hfd]
  have h := smooth_trace_bound_coordinateGradient (fun x => f (x₀ + x)) ht hr
  simp only [hgrad] at h
  rw [integral_ball_translate (fun x => ‖f x‖ ^ 2) x₀ r,
    integral_ball_translate (fun x => ‖Spatial.BallPoincare.coordinateGradient f x‖ ^ 2) x₀ r] at h
  exact h

/-- Smooth boundary values belong to the actual L² space of the unit sphere. -/
theorem smoothTrace_memLp {rank : ℕ} (x₀ : EuclideanFour) (r : ℝ)
    (f : EuclideanFour → MatrixFiber rank) (hf : ContDiff ℝ 1 f) :
    MemLp (fun θ : UnitSphere => f (x₀ + r • θ.1)) 2 sphereMeasure := by
  have hc : Continuous (fun θ : UnitSphere => f (x₀ + r • θ.1)) := by
    have hfc := hf.continuous
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact (memLp_top_of_bound hc.aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun θ => hC θ (mem_univ _)))).mono_exponent le_top

/-- Actual smooth trace, parametrized by unit vectors.  The boundary surface
measure of the radius-r sphere is `r³` times this fixed sphere measure. -/
def smoothTrace {rank : ℕ} (x₀ : EuclideanFour) (r : ℝ)
    (f : EuclideanFour → MatrixFiber rank) (hf : ContDiff ℝ 1 f) :
    Lp (MatrixFiber rank) 2 sphereMeasure :=
  (smoothTrace_memLp x₀ r f hf).toLp (fun θ => f (x₀ + r • θ.1))

theorem smoothTrace_coe_ae {rank : ℕ} (x₀ : EuclideanFour) (r : ℝ)
    (f : EuclideanFour → MatrixFiber rank) (hf : ContDiff ℝ 1 f) :
    smoothTrace x₀ r f hf =ᵐ[sphereMeasure] fun θ => f (x₀ + r • θ.1) :=
  (smoothTrace_memLp x₀ r f hf).coeFn_toLp

private theorem norm_sq_eq_integral {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ν : Measure Ω}
    (q : Lp V 2 ν) : ‖q‖ ^ 2 = ∫ x, ‖q x‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- Quantitative trace bound in the exact value/gradient L² spaces. The two
AE equalities identify actual smooth representatives; no trace estimate is
assumed. The fixed unit-sphere parametrization accounts for the powers of r. -/
theorem smoothTrace_norm_sq_le {rank : ℕ} (x₀ : EuclideanFour) {r : ℝ} (hr : 0 < r)
    (f : EuclideanFour → MatrixFiber rank) (hf : ContDiff ℝ 1 f)
    (q : Lp (MatrixFiber rank) 2 (volume.restrict (ball x₀ r)))
    (D : Lp (Spatial.CoefficientFiber rank) 2
      (volume.restrict (ball x₀ r)))
    (hq : q =ᵐ[volume.restrict (ball x₀ r)] f)
    (hD : D =ᵐ[volume.restrict (ball x₀ r)] Spatial.BallPoincare.coordinateGradient f) :
    ‖smoothTrace x₀ r f hf‖ ^ 2 ≤ (5 / r ^ 4) * ‖q‖ ^ 2 + (1 / r ^ 2) * ‖D‖ ^ 2 := by
  have h := smooth_trace_bound_ball x₀ f hf hr
  have ht : (∫ θ : UnitSphere, ‖f (x₀ + r • θ.1)‖ ^ 2 ∂sphereMeasure) =
      ‖smoothTrace x₀ r f hf‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    exact integral_congr_ae ((smoothTrace_coe_ae x₀ r f hf).symm.mono (fun _ hx => congrArg (fun z => ‖z‖ ^ 2) hx))
  have hq' : (∫ x in ball x₀ r, ‖f x‖ ^ 2) = ‖q‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    exact integral_congr_ae (hq.symm.mono (fun _ hx => congrArg (fun z => ‖z‖ ^ 2) hx))
  have hD' : (∫ x in ball x₀ r, ‖Spatial.BallPoincare.coordinateGradient f x‖ ^ 2) = ‖D‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    exact integral_congr_ae (hD.symm.mono (fun _ hx => congrArg (fun z => ‖z‖ ^ 2) hx))
  rw [ht, hq', hD'] at h
  apply (mul_le_mul_iff_right₀ (pow_pos hr 3)).mp
  calc
    _ ≤ _ := h
    _ = _ := by field_simp

/-- Coordinate derivatives commute with subtraction of C¹ fields. -/
theorem coordinateGradient_sub {rank : ℕ} (f g : EuclideanFour → MatrixFiber rank)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x : EuclideanFour) :
    Spatial.BallPoincare.coordinateGradient (f - g) x =
      Spatial.BallPoincare.coordinateGradient f x - Spatial.BallPoincare.coordinateGradient g x := by
  ext i
  change fderiv ℝ (f - g) x (EuclideanSpace.basisFun (Fin 4) ℝ i) =
    fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
      fderiv ℝ g x (EuclideanSpace.basisFun (Fin 4) ℝ i)
  rw [fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    sub_apply]

/-- Linearity is proved for actual quotient-valued traces. -/
theorem smoothTrace_sub {rank : ℕ} (x₀ : EuclideanFour) (r : ℝ)
    (f g : EuclideanFour → MatrixFiber rank) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    smoothTrace x₀ r (f - g) (hf.sub hg) = smoothTrace x₀ r f hf - smoothTrace x₀ r g hg := by
  apply Lp.ext
  filter_upwards [smoothTrace_coe_ae x₀ r (f - g) (hf.sub hg),
    smoothTrace_coe_ae x₀ r f hf, smoothTrace_coe_ae x₀ r g hg,
    Lp.coeFn_sub (smoothTrace x₀ r f hf) (smoothTrace x₀ r g hg)] with θ hfg hf' hg' hs
  rw [hfg, hs]
  simp only [Pi.sub_apply, hf', hg']

/-- Explicit constant for the unit-sphere-parametrized L² trace. -/
def traceConstant (r : ℝ) : ℝ := Real.sqrt (5 / r ^ 4 + 1 / r ^ 2)

/-- A coarse linear graph-norm estimate, usable to extend smooth traces
along strong value-and-gradient approximations. -/
theorem smoothTrace_norm_le {rank : ℕ} (x₀ : EuclideanFour) {r : ℝ} (hr : 0 < r)
    (f : EuclideanFour → MatrixFiber rank) (hf : ContDiff ℝ 1 f)
    (q : Lp (MatrixFiber rank) 2 (volume.restrict (ball x₀ r)))
    (D : Lp (Spatial.CoefficientFiber rank) 2 (volume.restrict (ball x₀ r)))
    (hq : q =ᵐ[volume.restrict (ball x₀ r)] f)
    (hD : D =ᵐ[volume.restrict (ball x₀ r)] Spatial.BallPoincare.coordinateGradient f) :
    ‖smoothTrace x₀ r f hf‖ ≤ traceConstant r * (‖q‖ + ‖D‖) := by
  have ha : 0 ≤ 5 / r ^ 4 := by positivity
  have hb : 0 ≤ 1 / r ^ 2 := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)))).mp
  rw [mul_pow, Real.sq_sqrt (add_nonneg ha hb)]
  apply (smoothTrace_norm_sq_le x₀ hr f hf q D hq hD).trans
  have hqle : ‖q‖ ^ 2 ≤ (‖q‖ + ‖D‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) 2
  have hDle : ‖D‖ ^ 2 ≤ (‖q‖ + ‖D‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left (norm_nonneg _)) 2
  calc
    _ ≤ (5 / r ^ 4) * (‖q‖ + ‖D‖) ^ 2 + (1 / r ^ 2) * (‖q‖ + ‖D‖) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hqle ha) (mul_le_mul_of_nonneg_left hDle hb)
    _ = _ := (add_mul _ _ _).symm

end

end YangMillsUniqueness.Geometry.BallTraceEstimate
