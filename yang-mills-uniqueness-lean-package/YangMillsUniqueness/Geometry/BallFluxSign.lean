import YangMillsUniqueness.Geometry.CoordinateCurvature
import YangMillsUniqueness.Spatial.RadialCollarMaps
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The sign of the integrated divergence on a four-ball

An outward-pointing field has nonnegative integrated divergence. Smooth
cutoffs depending on the squared radius approximate the ball from within.
Ordinary integration by parts proves the sign from the radial flux.
-/

namespace YangMillsUniqueness.Geometry.BallFluxSign

noncomputable section

open MeasureTheory Filter Set Metric
open Spatial.RadialCollarMaps
open scoped ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

/-- The coordinate vector in the Euclidean orthonormal frame. -/
abbrev e (i : Fin 4) : EuclideanFour := EuclideanSpace.basisFun (Fin 4) ℝ i

/-- The genuine derivative in the i-th Euclidean direction. -/
def directional {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : EuclideanFour → V) (i : Fin 4) (x : EuclideanFour) : V :=
  fderiv ℝ f x (e i)

/-- Divergence of a scalar coordinate vector field. -/
def divergence (F : EuclideanFour → Fin 4 → ℝ) (x : EuclideanFour) : ℝ :=
  ∑ i, directional (fun y => F y i) i x

/-- Flux paired with the unnormalised outward radius. -/
def radialFlux (x₀ : EuclideanFour) (F : EuclideanFour → Fin 4 → ℝ)
    (x : EuclideanFour) : ℝ :=
  ∑ i, (x - x₀) i * F x i

theorem continuous_divergence {F : EuclideanFour → Fin 4 → ℝ}
    (hF : ∀ i, ContDiff ℝ 1 (fun x => F x i)) : Continuous (divergence F) := by
  apply continuous_finsetSum
  intro i _
  exact ((hF i).continuous_fderiv (by simp)).clm_apply continuous_const

theorem continuous_radialFlux (x₀ : EuclideanFour) {F : EuclideanFour → Fin 4 → ℝ}
    (hF : ∀ i, Continuous (fun x => F x i)) : Continuous (radialFlux x₀ F) := by
  apply continuous_finsetSum
  intro i _
  exact (((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp
    (continuous_id.sub continuous_const))).mul (hF i)

private def cutoffArg (x₀ : EuclideanFour) (s r : ℝ) (x : EuclideanFour) : ℝ :=
  (r ^ 2 - s ^ 2)⁻¹ * (r ^ 2 - ‖x - x₀‖ ^ 2)

private def cutoff (x₀ : EuclideanFour) (s r : ℝ) (x : EuclideanFour) : ℝ :=
  Real.smoothTransition (cutoffArg x₀ s r x)

private theorem cutoff_contDiff (x₀ : EuclideanFour) (s r : ℝ) :
    ContDiff ℝ 1 (cutoff x₀ s r) := by
  have hsub : ContDiff ℝ 1 (fun y : EuclideanFour => y - x₀) :=
    contDiff_id.sub contDiff_const
  have harg : ContDiff ℝ 1 (cutoffArg x₀ s r) :=
    contDiff_const.mul (contDiff_const.sub (hsub.norm_sq ℝ))
  exact Real.smoothTransition.contDiff.comp harg

private theorem cutoff_eq_one (x₀ x : EuclideanFour) {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) (hx : ‖x - x₀‖ ≤ s) : cutoff x₀ s r x = 1 := by
  have hpos : 0 < r ^ 2 - s ^ 2 := sub_pos.mpr (sq_lt_sq₀ hs (hs.trans hsr.le) |>.mpr hsr)
  apply Real.smoothTransition.one_of_one_le
  rw [cutoffArg, ← div_eq_inv_mul, le_div_iff₀ hpos, one_mul]
  exact sub_le_sub_left ((sq_le_sq₀ (norm_nonneg _) hs).mpr hx) _

private theorem cutoff_eq_zero (x₀ x : EuclideanFour) {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) (hx : r ≤ ‖x - x₀‖) : cutoff x₀ s r x = 0 := by
  have hr : 0 ≤ r := hs.trans hsr.le
  have hpos : 0 < r ^ 2 - s ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hs hr).mpr hsr)
  apply Real.smoothTransition.zero_of_nonpos
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le)
    (sub_nonpos.mpr ((sq_le_sq₀ hr (norm_nonneg _)).mpr hx))

private theorem cutoff_hasCompactSupport (x₀ : EuclideanFour) {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) : HasCompactSupport (cutoff x₀ s r) := by
  apply (isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall, dist_eq_norm]
  exact le_of_not_gt (fun hn => hx (cutoff_eq_zero x₀ x hs hsr hn.le))

private def cutoffSlope (x₀ : EuclideanFour) (s r : ℝ) (x : EuclideanFour) : ℝ :=
  - (2 * (r ^ 2 - s ^ 2)⁻¹) * deriv Real.smoothTransition (cutoffArg x₀ s r x)

private theorem hasFDerivAt_cutoff (x₀ x : EuclideanFour) (s r : ℝ) :
    HasFDerivAt (cutoff x₀ s r) (cutoffSlope x₀ s r x • innerSL ℝ (x - x₀)) x := by
  have hsq : HasFDerivAt (fun y : EuclideanFour => ‖y - x₀‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
    simpa only [id_eq, ContinuousLinearMap.comp_id, two_smul] using
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀).norm_sq
  have ha : HasFDerivAt (cutoffArg x₀ s r)
      ((r ^ 2 - s ^ 2)⁻¹ • -((2 : ℝ) • innerSL ℝ (x - x₀))) x :=
    (hsq.const_sub (r ^ 2)).const_smul ((r ^ 2 - s ^ 2)⁻¹ : ℝ)
  have hc := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (cutoffArg x₀ s r x)).hasDerivAt.comp_hasFDerivAt x ha
  apply hc.congr_fderiv
  simp only [cutoffSlope, smul_neg, smul_smul]
  rw [mul_comm (deriv Real.smoothTransition _), mul_comm ((r ^ 2 - s ^ 2)⁻¹), neg_mul, neg_smul]

private theorem cutoffSlope_nonpos (x₀ x : EuclideanFour) {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) : cutoffSlope x₀ s r x ≤ 0 := by
  have hpos : 0 ≤ r ^ 2 - s ^ 2 := sub_nonneg.mpr ((sq_le_sq₀ hs (hs.trans hsr.le)).mpr hsr.le)
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (by norm_num) (inv_nonneg.mpr hpos)))
    Real.smoothTransition.monotone.deriv_nonneg

private theorem fderiv_cutoff_eq_zero (x₀ x : EuclideanFour) {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) (h : ‖x - x₀‖ < s ∨ r < ‖x - x₀‖) :
    fderiv ℝ (cutoff x₀ s r) x = 0 := by
  have hc : Continuous (fun y : EuclideanFour => ‖y - x₀‖) :=
    (continuous_id.sub continuous_const).norm
  rcases h with h | h
  · have he : cutoff x₀ s r =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      ((isOpen_lt hc continuous_const).eventually_mem h).mono
        (fun y hy => cutoff_eq_one x₀ y hs hsr (le_of_lt hy))
    rw [he.fderiv_eq, fderiv_fun_const]
    rfl
  · have he : cutoff x₀ s r =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      ((isOpen_lt continuous_const hc).eventually_mem h).mono
        (fun y hy => cutoff_eq_zero x₀ y hs hsr (le_of_lt hy))
    rw [he.fderiv_eq, fderiv_fun_const]
    rfl

/-- The radial projection to the sphere and its distance from the point. -/
theorem sphere_projection (x₀ : EuclideanFour) {r : ℝ} (hr : 0 < r)
    {x : EuclideanFour} (hx : x ≠ x₀) :
    radialMap x₀ r 0 x ∈ sphere x₀ r ∧
      dist x (radialMap x₀ r 0 x) = |‖x - x₀‖ - r| := by
  have hn : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  constructor
  · rw [mem_sphere, dist_eq_norm, norm_radialMap_sub x₀ hx (k := 0) (by simpa using hr.le)]
    simp
  · have hdiff : x - radialMap x₀ r 0 x = (1 - r / ‖x - x₀‖) • (x - x₀) := by
      simp only [radialMap, zero_add, one_mul, sub_zero, sub_smul, one_smul]
      abel
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
      show 1 - r / ‖x - x₀‖ = (‖x - x₀‖ - r) / ‖x - x₀‖ by field_simp,
      abs_div, abs_of_pos hn, div_mul_cancel₀ _ hn.ne']

private theorem integral_cutoff_divergence_nonneg {F : EuclideanFour → Fin 4 → ℝ}
    (hF : ∀ i, ContDiff ℝ 1 (fun x => F x i)) (x₀ : EuclideanFour)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    (hflux : ∀ x, s ≤ ‖x - x₀‖ → ‖x - x₀‖ ≤ r → 0 ≤ radialFlux x₀ F x) :
    0 ≤ ∫ x, cutoff x₀ s r x * divergence F x := by
  let χ := cutoff x₀ s r
  have hχ := cutoff_contDiff x₀ s r
  have hsχ := cutoff_hasCompactSupport x₀ hs hsr
  have hleft (i : Fin 4) : Integrable (fun x => χ x * directional (fun y => F y i) i x) volume := by
    have hi : Continuous (directional (fun y => F y i) i) :=
      ((hF i).continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hχ.continuous.mul hi).integrable_of_hasCompactSupport hsχ.mul_right
  have hright (i : Fin 4) : Integrable (fun x => directional χ i x * F x i) volume := by
    have hi : Continuous (directional χ i) :=
      (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hi.mul (hF i).continuous).integrable_of_hasCompactSupport
      (hsχ.fderiv_apply ℝ (e i)).mul_right
  have hparts (i : Fin 4) :
      (∫ x, χ x * directional (fun y => F y i) i x) = -(∫ x, directional χ i x * F x i) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hright i) (hleft i)
      ((hχ.continuous.mul (hF i).continuous).integrable_of_hasCompactSupport hsχ.mul_right)
      (fun x _ => hχ.differentiable (by simp) x) (fun x _ => (hF i).differentiable (by simp) x)
  have he : (∫ x, χ x * divergence F x) = -(∫ x, ∑ i, directional χ i x * F x i) := by
    simp only [divergence, Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => hleft i), integral_finsetSum _ (fun i _ => hright i),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => hparts i)
  rw [he]
  apply neg_nonneg.mpr
  apply integral_nonpos
  intro x
  by_cases hx : s ≤ ‖x - x₀‖ ∧ ‖x - x₀‖ ≤ r
  · have hder (i : Fin 4) :
        directional χ i x = cutoffSlope x₀ s r x * (x - x₀) i := by
      rw [directional, (hasFDerivAt_cutoff x₀ x s r).fderiv]
      simp only [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_basisFun_real,
        smul_eq_mul]
    simp_rw [hder, mul_assoc, ← Finset.mul_sum]
    exact mul_nonpos_of_nonpos_of_nonneg (cutoffSlope_nonpos x₀ x hs hsr) (hflux x hx.1 hx.2)
  · have hdist : ‖x - x₀‖ < s ∨ r < ‖x - x₀‖ := by simpa only [not_and_or, not_le] using hx
    simp [χ, directional, fderiv_cutoff_eq_zero x₀ x hs hsr hdist]

private theorem integral_divergence_nonneg_of_pos_flux {F : EuclideanFour → Fin 4 → ℝ}
    (hF : ∀ i, ContDiff ℝ 1 (fun x => F x i)) (x₀ : EuclideanFour) {r : ℝ} (hr : 0 < r)
    (hflux : ∀ x ∈ sphere x₀ r, 0 < radialFlux x₀ F x) :
    0 ≤ ∫ x in ball x₀ r, divergence F x := by
  have hopen : IsOpen {x | 0 < radialFlux x₀ F x} :=
    isOpen_lt continuous_const (continuous_radialFlux x₀ (fun i => (hF i).continuous))
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_sphere x₀ r).exists_thickening_subset_open hopen hflux
  let l := max (r / 2) (r - δ / 2)
  have hl : l < r := max_lt (half_lt_self hr) (by linarith)
  obtain ⟨s, _, hs, hslim⟩ := exists_seq_strictMono_tendsto' hl
  have hspos (n : ℕ) : 0 < s n :=
    (half_pos hr).trans_le ((le_max_left _ _).trans (hs n).1.le)
  have hsr (n : ℕ) : s n < r := (hs n).2
  have hcut_nonneg (n : ℕ) : 0 ≤ ∫ x in ball x₀ r, cutoff x₀ (s n) r x * divergence F x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply integral_cutoff_divergence_nonneg hF x₀ (hspos n).le (hsr n)
      intro x hx₁ hx₂
      apply le_of_lt
      apply hthick
      have hne : x ≠ x₀ := by
        intro he
        simp only [he, sub_self, norm_zero] at hx₁
        exact (hspos n).not_ge hx₁
      obtain ⟨hsp, hd⟩ := sphere_projection x₀ hr hne
      refine mem_thickening_iff.mpr ⟨radialMap x₀ r 0 x, hsp, ?_⟩
      rw [hd, abs_of_nonpos (sub_nonpos.mpr hx₂)]
      have hl' : r - δ / 2 ≤ s n := (le_max_right _ _).trans (hs n).1.le
      linarith
    · intro x hx
      have hx' : r ≤ ‖x - x₀‖ := by simpa only [mem_ball, dist_eq_norm, not_lt] using hx
      rw [cutoff_eq_zero x₀ x (hspos n).le (hsr n) hx', zero_mul]
  have hdClosed : IntegrableOn (divergence F) (closedBall x₀ r) volume :=
    (continuous_divergence hF).continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)
  have hdi : IntegrableOn (divergence F) (ball x₀ r) := hdClosed.mono_set ball_subset_closedBall
  have hlim : Tendsto (fun n => ∫ x in ball x₀ r, cutoff x₀ (s n) r x * divergence F x)
      atTop (𝓝 (∫ x in ball x₀ r, divergence F x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖divergence F x‖)
    · intro n
      exact ((cutoff_contDiff x₀ (s n) r).continuous.mul
        (continuous_divergence hF)).aestronglyMeasurable
    · exact hdi.norm
    · intro n
      apply Eventually.of_forall
      intro x
      rw [norm_mul, cutoff, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one (cutoffArg x₀ (s n) r x))
          (norm_nonneg (divergence F x))
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure EuclideanFour)) measurableSet_ball]
        with x hx
      have hx' : ‖x - x₀‖ < r := by simpa only [mem_ball, dist_eq_norm] using hx
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_order.mp hslim).1 _ hx'] with n hn
      rw [cutoff_eq_one x₀ x (hspos n).le (hsr n) hn.le, one_mul]
  exact ge_of_tendsto hlim (Eventually.of_forall hcut_nonneg)

private def addRadial (x₀ : EuclideanFour) (ε : ℝ)
    (F : EuclideanFour → Fin 4 → ℝ) (x : EuclideanFour) (i : Fin 4) : ℝ :=
  F x i + ε * (x - x₀) i

private theorem contDiff_addRadial {F : EuclideanFour → Fin 4 → ℝ}
    (hF : ∀ i, ContDiff ℝ 1 (fun x => F x i)) (x₀ : EuclideanFour) (ε : ℝ) (i : Fin 4) :
    ContDiff ℝ 1 (fun x => addRadial x₀ ε F x i) := by
  have hcoord : ContDiff ℝ 1 (fun x : EuclideanFour => (x - x₀) i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).contDiff.comp
      (contDiff_id.sub contDiff_const)
  exact (hF i).add (contDiff_const.mul hcoord)

private theorem divergence_addRadial {F : EuclideanFour → Fin 4 → ℝ}
    (hF : ∀ i, ContDiff ℝ 1 (fun x => F x i)) (x₀ : EuclideanFour) (ε : ℝ)
    (x : EuclideanFour) :
    divergence (addRadial x₀ ε F) x = divergence F x + ε * 4 := by
  have h (i : Fin 4) : directional (fun y => addRadial x₀ ε F y i) i x =
      directional (fun y => F y i) i x + ε := by
    let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i
    have hp : HasFDerivAt (fun y : EuclideanFour => (y - x₀) i) P x := by
      simpa only [P, Function.comp_def, id_eq, PiLp.proj_apply, ContinuousLinearMap.comp_id] using P.hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀)
    have hd : HasFDerivAt (fun y => addRadial x₀ ε F y i)
        (fderiv ℝ (fun y => F y i) x + ε • P) x :=
      (((hF i).differentiable (by simp) x).hasFDerivAt).add (hp.const_smul ε)
    rw [directional, hd.fderiv, add_apply, smul_apply]
    have hi : P (e i) = 1 := by
      change (e i) i = 1
      simp [e]
    rw [hi, smul_eq_mul, mul_one]
    rfl
  simp only [divergence, h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private theorem radialFlux_addRadial (x₀ : EuclideanFour) (ε : ℝ)
    (F : EuclideanFour → Fin 4 → ℝ) (x : EuclideanFour) :
    radialFlux x₀ (addRadial x₀ ε F) x = radialFlux x₀ F x + ε * ‖x - x₀‖ ^ 2 := by
  simp only [radialFlux, addRadial, mul_add, Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs, sq_abs]
  ring

/-- Nonnegative outward radial flux on the sphere gives nonnegative
integrated divergence on the ball. A small radial perturbation reduces
the weak sign to strict positivity on a collar. -/
theorem integral_divergence_nonneg {F : EuclideanFour → Fin 4 → ℝ}
    (hF : ∀ i, ContDiff ℝ 1 (fun x => F x i)) (x₀ : EuclideanFour) {r : ℝ} (hr : 0 < r)
    (hflux : ∀ x ∈ sphere x₀ r, 0 ≤ radialFlux x₀ F x) :
    0 ≤ ∫ x in ball x₀ r, divergence F x := by
  apply le_of_forall_pos_le_add
  intro η hη
  let C := ∫ _ : EuclideanFour in ball x₀ r, (4 : ℝ)
  have hC : 0 ≤ C := integral_nonneg (fun _ => by norm_num)
  let ε := η / (C + 1)
  have hε : 0 < ε := div_pos hη (by linarith)
  have hG := integral_divergence_nonneg_of_pos_flux (contDiff_addRadial hF x₀ ε) x₀ hr
    (fun x hx => by
      rw [radialFlux_addRadial]
      have hn : ‖x - x₀‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hx
      rw [hn]
      exact add_pos_of_nonneg_of_pos (hflux x hx) (mul_pos hε (pow_pos hr _)))
  have hdClosed : IntegrableOn (divergence F) (closedBall x₀ r) volume :=
    (continuous_divergence hF).continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)
  have hdi : IntegrableOn (divergence F) (ball x₀ r) := hdClosed.mono_set ball_subset_closedBall
  simp_rw [divergence_addRadial hF x₀ ε] at hG
  rw [integral_add hdi (integrableOn_const measure_ball_lt_top.ne), integral_const_mul] at hG
  change 0 ≤ (∫ x in ball x₀ r, divergence F x) + ε * C at hG
  have hη' : ε * C ≤ η := by
    calc
      ε * C ≤ ε * (C + 1) := by gcongr; linarith
      _ = η := div_mul_cancel₀ _ (by linarith)
  exact hG.trans (add_le_add_right hη' _)

/-- A field with zero radial flux has zero integrated divergence. -/
theorem integral_divergence_eq_zero {F : EuclideanFour → Fin 4 → ℝ}
    (hF : ∀ i, ContDiff ℝ 1 (fun x => F x i)) (x₀ : EuclideanFour) {r : ℝ} (hr : 0 < r)
    (hflux : ∀ x ∈ sphere x₀ r, radialFlux x₀ F x = 0) :
    (∫ x in ball x₀ r, divergence F x) = 0 := by
  have hplus := integral_divergence_nonneg hF x₀ hr (fun x hx => (hflux x hx).ge)
  let G : EuclideanFour → Fin 4 → ℝ := fun x i => -F x i
  have hg (x : EuclideanFour) : radialFlux x₀ G x = -radialFlux x₀ F x := by
    simp only [radialFlux, G, mul_neg, Finset.sum_neg_distrib]
  have hd (x : EuclideanFour) : divergence G x = -divergence F x := by
    simp only [divergence, directional, G, fderiv_fun_neg,
      neg_apply, Finset.sum_neg_distrib]
  have hminus := integral_divergence_nonneg (F := G) (fun i => (hF i).neg) x₀ hr
    (fun x hx => by rw [hg, hflux x hx, neg_zero])
  simp_rw [hd] at hminus
  rw [integral_neg] at hminus
  exact le_antisymm (neg_nonneg.mp hminus) hplus

end
end YangMillsUniqueness.Geometry.BallFluxSign
