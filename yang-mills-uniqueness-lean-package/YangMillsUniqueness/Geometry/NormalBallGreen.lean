import YangMillsUniqueness.Geometry.BallFluxSign
import YangMillsUniqueness.Geometry.NormalBallHodge
import YangMillsUniqueness.Spatial.BallPoincare

/-!
# Smooth normal Green identity on a Euclidean four-ball

The scalar current obtained by pairing a matrix one-form with a matrix
test function has zero flux when the one-form is tangential to the sphere.
Applying the actual zero-flux divergence identity gives the Green formula
with no boundary remainder.
-/

namespace YangMillsUniqueness.Geometry.NormalBallGreen
noncomputable section
open MeasureTheory Metric Set
open CoordinateCurvature
open scoped ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2

variable {rank : ℕ}

/-- Normal-boundary integration by parts for actual smooth matrix fields. -/
theorem integral_inner_divergence (x₀ : EuclideanFour) {r : ℝ} (hr : 0 < r)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (hν : ∀ x ∈ sphere x₀ r, (∑ i, (x - x₀) i • A x i) = 0)
    (φ : EuclideanFour → MatrixFiber rank) (hφ : ContDiff ℝ 1 φ) :
    (∫ x in ball x₀ r, inner ℝ (φ x) (CompactSupportHodge.divergence A x)) =
      -(∫ x in ball x₀ r, ∑ i, inner ℝ (BallFluxSign.directional φ i x) (A x i)) := by
  let F : EuclideanFour → Fin 4 → ℝ := fun x i => inner ℝ (φ x) (A x i)
  have hF (i : Fin 4) : ContDiff ℝ 1 (fun x => F x i) := hφ.inner ℝ (hA i)
  have hflux (x : EuclideanFour) (hx : x ∈ sphere x₀ r) :
      BallFluxSign.radialFlux x₀ F x = 0 := by
    have h : BallFluxSign.radialFlux x₀ F x = inner ℝ (φ x) (∑ i, (x - x₀) i • A x i) := by
      simp only [BallFluxSign.radialFlux, F, inner_sum, real_inner_smul_right]
    rw [h, hν x hx, inner_zero_right]
  have hz := BallFluxSign.integral_divergence_eq_zero hF x₀ hr hflux
  have hd (x : EuclideanFour) : BallFluxSign.divergence F x =
      inner ℝ (φ x) (CompactSupportHodge.divergence A x) +
        ∑ i, inner ℝ (BallFluxSign.directional φ i x) (A x i) := by
    have h (i : Fin 4) :
        BallFluxSign.directional (fun y => F y i) i x =
          inner ℝ (φ x) (derivativeArray A x i i) +
            inner ℝ (BallFluxSign.directional φ i x) (A x i) := by
      exact fderiv_inner_apply ℝ (hφ.differentiable (by simp) x)
        ((hA i).differentiable (by simp) x) (BallFluxSign.e i)
    simp only [BallFluxSign.divergence, h, Finset.sum_add_distrib,
      CompactSupportHodge.divergence, inner_sum]
  have hcD : Continuous (fun x => CompactSupportHodge.divergence A x) := by
    apply continuous_finsetSum
    intro i _
    exact ((hA i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hc₁ : Continuous (fun x => inner ℝ (φ x) (CompactSupportHodge.divergence A x)) :=
    hφ.continuous.inner hcD
  have hc₂ : Continuous (fun x => ∑ i, inner ℝ (BallFluxSign.directional φ i x) (A x i)) := by
    apply continuous_finsetSum
    intro i _
    exact ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).inner (hA i).continuous
  have hlocal {f : EuclideanFour → ℝ} (hf : Continuous f) :
      IntegrableOn f (ball x₀ r) volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
      ball_subset_closedBall
  simp_rw [hd] at hz
  rw [integral_add (hlocal hc₁) (hlocal hc₂)] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- A smooth divergence-free normal field has zero mean in every
coordinate. The Green test is the coordinate function times the mean. -/
theorem integral_coefficient_eq_zero (x₀ : EuclideanFour) {r : ℝ} (hr : 0 < r)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (hν : ∀ x ∈ sphere x₀ r, (∑ i, (x - x₀) i • A x i) = 0)
    (hdiv : ∀ x ∈ ball x₀ r, CompactSupportHodge.divergence A x = 0) (i : Fin 4) :
    (∫ x in ball x₀ r, A x i) = 0 := by
  let m := ∫ x in ball x₀ r, A x i
  let φ : EuclideanFour → MatrixFiber rank := fun x => (x - x₀) i • m
  let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i
  have hp : ContDiff ℝ 1 (fun x : EuclideanFour => (x - x₀) i) :=
    P.contDiff.comp (contDiff_id.sub contDiff_const)
  have hφ : ContDiff ℝ 1 φ := hp.smul contDiff_const
  have hφd (x : EuclideanFour) (j : Fin 4) :
      BallFluxSign.directional φ j x = if i = j then m else 0 := by
    have hpr : HasFDerivAt (fun y : EuclideanFour => (y - x₀) i) P x := by
      simpa only [P, ContinuousLinearMap.comp_id, Function.comp_def, id_eq, PiLp.proj_apply] using
        P.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀)
    rw [BallFluxSign.directional, (hpr.smul_const m).fderiv, ContinuousLinearMap.smulRight_apply]
    change (BallFluxSign.e j) i • m = _
    simp [BallFluxSign.e, PiLp.single_apply]
  have hgre := integral_inner_divergence x₀ hr A hA hν φ hφ
  have hleft : (∫ x in ball x₀ r, inner ℝ (φ x) (CompactSupportHodge.divergence A x)) = 0 := by
    rw [← integral_zero]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure EuclideanFour)) measurableSet_ball]
      with x hx
    rw [hdiv x hx, inner_zero_right]
  have hright (x : EuclideanFour) :
      (∑ j, inner ℝ (BallFluxSign.directional φ j x) (A x j)) = inner ℝ m (A x i) := by
    have he (j : Fin 4) : inner ℝ (BallFluxSign.directional φ j x) (A x j) =
        if i = j then inner ℝ m (A x j) else 0 := by
      by_cases h : i = j <;> simp [hφd, h]
    simp [he]
  simp_rw [hleft, hright] at hgre
  have hi : IntegrableOn (fun x => A x i) (ball x₀ r) volume :=
    ((hA i).continuous.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
      ball_subset_closedBall
  have hinner := (innerSL ℝ m).integral_comp_comm hi
  change (∫ x in ball x₀ r, inner ℝ m (A x i)) = inner ℝ m m at hinner
  rw [hinner] at hgre
  have hm : inner ℝ m m = 0 := neg_eq_zero.mp hgre.symm
  exact inner_self_eq_zero.mp hm

/-- The ordinary ball Poincare bound applies to each normal, divergence-free
coefficient, with its actual mean proved to be zero by the Green identity. -/
theorem integral_coefficient_norm_sq_le (x₀ : EuclideanFour) {r : ℝ} (hr : 0 < r)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (hν : ∀ x ∈ sphere x₀ r, (∑ i, (x - x₀) i • A x i) = 0)
    (hdiv : ∀ x ∈ ball x₀ r, CompactSupportHodge.divergence A x = 0) (i : Fin 4) :
    (∫ x in ball x₀ r, ‖A x i‖ ^ 2) ≤ 64 * r ^ 2 *
      ∫ x in ball x₀ r, ∑ j, ‖derivativeArray A x j i‖ ^ 2 := by
  have hm := integral_coefficient_eq_zero x₀ hr A hA hν hdiv i
  have hp := Spatial.BallPoincare.matrix_ball_poincare x₀ hr (hA i)
  simpa only [Spatial.BallPoincare.mean, hm, smul_zero, sub_zero,
    Spatial.BallPoincare.coordinateGradient, PiLp.norm_sq_eq_of_L2, WithLp.toLp_ofLp,
    derivativeArray] using hp

/-- Scaled L2 control of the whole normal divergence-free one-form by
its genuine Euclidean gradient energy. -/
theorem integral_oneForm_normSq_le (x₀ : EuclideanFour) {r : ℝ} (hr : 0 < r)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (hν : ∀ x ∈ sphere x₀ r, (∑ i, (x - x₀) i • A x i) = 0)
    (hdiv : ∀ x ∈ ball x₀ r, CompactSupportHodge.divergence A x = 0) :
    (∫ x in ball x₀ r, ∑ i, ‖A x i‖ ^ 2) ≤
      64 * r ^ 2 * ∫ x in ball x₀ r, CompactSupportHodge.gradientNormSq A x := by
  have hlocal {f : EuclideanFour → ℝ} (hf : Continuous f) :
      IntegrableOn f (ball x₀ r) volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
      ball_subset_closedBall
  have hder (j i : Fin 4) : Continuous (fun x => ‖derivativeArray A x j i‖ ^ 2) :=
    (((hA i).continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2
  have hi (i : Fin 4) :
      IntegrableOn (fun x => ∑ j, ‖derivativeArray A x j i‖ ^ 2) (ball x₀ r) volume :=
    hlocal (continuous_finsetSum _ (fun j _ => hder j i))
  have he (x : EuclideanFour) : CompactSupportHodge.gradientNormSq A x =
      ∑ i, ∑ j, ‖derivativeArray A x j i‖ ^ 2 := by
    exact Finset.sum_comm
  simp_rw [he]
  rw [show (∫ x in ball x₀ r, ∑ i, ‖A x i‖ ^ 2) =
      ∑ i, ∫ x in ball x₀ r, ‖A x i‖ ^ 2 from
      integral_finsetSum _ (fun i _ => hlocal ((hA i).continuous.norm.pow 2)),
    integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => integral_coefficient_norm_sq_le x₀ hr A hA hν hdiv i)

/-- A normal Coulomb one-form has scaled L2 energy controlled by its
ordinary exterior derivative on a Euclidean ball. -/
theorem integral_oneForm_normSq_le_curl_of_coulomb (x₀ : EuclideanFour) {r : ℝ}
    (hr : 0 < r) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 2 (fun x => A x i))
    (hν : ∀ x ∈ sphere x₀ r, NormalBallCurrent.normalContraction x₀ A x = 0)
    (hdiv : ∀ x ∈ ball x₀ r, CompactSupportHodge.divergence A x = 0) :
    (∫ x in ball x₀ r, ∑ i, ‖A x i‖ ^ 2) ≤ 64 * r ^ 2 *
      ∫ x in ball x₀ r, twoFormNormSq (CompactSupportHodge.exteriorDerivative A x) :=
  (integral_oneForm_normSq_le x₀ hr A (fun i => (hA i).of_le (by norm_num)) hν hdiv).trans
    (mul_le_mul_of_nonneg_left
      (NormalBallHodge.integral_gradientNormSq_le_curl_of_coulomb x₀ hr A hA hν hdiv)
      (by positivity))

end
end YangMillsUniqueness.Geometry.NormalBallGreen
