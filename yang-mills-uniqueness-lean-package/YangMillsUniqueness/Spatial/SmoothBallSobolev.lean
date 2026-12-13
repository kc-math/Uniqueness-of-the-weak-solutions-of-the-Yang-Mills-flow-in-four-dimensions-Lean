import YangMillsUniqueness.Spatial.CutoffSobolev
import YangMillsUniqueness.Spatial.WeakBallSobolevTransfer
import YangMillsUniqueness.Spatial.SmoothBallExtension
import YangMillsUniqueness.Spatial.RadialCollarVolume
import YangMillsUniqueness.Spatial.CriticalPoincareBridge
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The critical Sobolev estimate on a Euclidean four-ball

A fixed smooth cutoff is rescaled about the centre of the ball. Its
derivative costs exactly one inverse power of the radius. The collar
extension supplies the value and derivative estimates up to the support of
this cutoff.
-/

namespace YangMillsUniqueness.Spatial.SmoothBallSobolev

noncomputable section

open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare RadialCollarVolume
open scoped ENNReal NNReal Topology
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 2

private instance finite_ball (x₀ : Domain) (r : ℝ) :
    IsFiniteMeasure (domainMeasure (ball x₀ r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

private def unitCutoff : ContDiffBump (0 : Domain) where
  rIn := 1
  rOut := 6 / 5
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def cutoff (x₀ : Domain) (r : ℝ) (x : Domain) : ℝ :=
  unitCutoff (r⁻¹ • (x - x₀))

private theorem cutoff_contDiff (x₀ : Domain) (r : ℝ) : ContDiff ℝ 1 (cutoff x₀ r) :=
  unitCutoff.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)

private theorem norm_rescale (x₀ x : Domain) {r : ℝ} (hr : 0 < r) :
    ‖r⁻¹ • (x - x₀)‖ = dist x x₀ / r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), dist_eq_norm, div_eq_inv_mul]

private theorem cutoff_eq_one (x₀ x : Domain) {r : ℝ} (hr : 0 < r)
    (hx : x ∈ ball x₀ r) : cutoff x₀ r x = 1 := by
  apply unitCutoff.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, norm_rescale x₀ x hr]
  exact (div_le_iff₀ hr).mpr (by simpa [unitCutoff] using (mem_ball.mp hx).le)

private theorem cutoff_norm_le (x₀ x : Domain) (r : ℝ) : ‖cutoff x₀ r x‖ ≤ 1 :=
  (Real.norm_of_nonneg unitCutoff.nonneg).trans_le unitCutoff.le_one

private theorem cutoff_tsupport_subset (x₀ : Domain) {r : ℝ} (hr : 0 < r) :
    tsupport (cutoff x₀ r) ⊆ closedBall x₀ (6 * r / 5) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have hx' : r⁻¹ • (x - x₀) ∈ Function.support unitCutoff := hx
  rw [unitCutoff.support_eq, mem_ball, dist_zero_right, norm_rescale x₀ x hr] at hx'
  rw [mem_closedBall]
  exact ((div_lt_iff₀ hr).mp (show dist x x₀ / r < 6 / 5 from hx')).le.trans_eq (by ring)

private theorem cutoff_hasCompactSupport (x₀ : Domain) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (cutoff x₀ r) :=
  (isCompact_closedBall x₀ (6 * r / 5)).of_isClosed_subset isClosed_closure
    (cutoff_tsupport_subset x₀ hr)

private theorem exists_cutoff_derivative_bound :
    ∃ L : ℝ≥0, ∀ (x₀ x : Domain) (r : ℝ), 0 < r →
      ‖fderiv ℝ (cutoff x₀ r) x‖ ≤ L * r⁻¹ := by
  have hs : HasCompactSupport (fderiv ℝ (unitCutoff : Domain → ℝ)) :=
    unitCutoff.hasCompactSupport.fderiv ℝ
  have hc : Continuous (fderiv ℝ (unitCutoff : Domain → ℝ)) :=
    (unitCutoff.contDiff (n := 1)).continuous_fderiv (by simp)
  obtain ⟨L, hL⟩ := hs.exists_bound_of_continuous hc
  refine ⟨Real.toNNReal L, ?_⟩
  intro x₀ x r hr
  have hx : HasFDerivAt (fun y : Domain => r⁻¹ • (y - x₀))
      (r⁻¹ • ContinuousLinearMap.id ℝ Domain) x :=
    ((hasFDerivAt_id x).sub_const x₀).const_smul (r⁻¹ : ℝ)
  have hb := (unitCutoff.contDiff (n := 1)).differentiable (by simp)
  have he := (hb (r⁻¹ • (x - x₀))).hasFDerivAt.comp x hx
  change ‖fderiv ℝ ((unitCutoff : Domain → ℝ) ∘ (fun y => r⁻¹ • (y - x₀))) x‖ ≤ _
  rw [he.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  have hi : ‖(ContinuousLinearMap.id ℝ Domain)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  calc
    ‖fderiv ℝ (unitCutoff : Domain → ℝ) (r⁻¹ • (x - x₀))‖ *
        (r⁻¹ * ‖ContinuousLinearMap.id ℝ Domain‖) ≤
        ‖fderiv ℝ (unitCutoff : Domain → ℝ) (r⁻¹ • (x - x₀))‖ * r⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hr.le)
    _ ≤ (Real.toNNReal L : ℝ) * r⁻¹ :=
      mul_le_mul_of_nonneg_right ((hL _).trans (Real.le_coe_toNNReal _)) (inv_nonneg.mpr hr.le)

private theorem eLpNorm_two_add_measure_le {E V : Type*} [MeasurableSpace E]
    [NormedAddCommGroup V] (g : E → V) (μ ν : Measure E) :
    eLpNorm g 2 (μ + ν) ≤ eLpNorm g 2 μ + eLpNorm g 2 ν := by
  by_cases hμ : AEStronglyMeasurable g μ
  · by_cases hν : AEStronglyMeasurable g ν
    · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (hμ.add_measure hν),
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hμ,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hν]
      simp only [ENNReal.toReal_ofNat, lintegral_add_measure]
      exact ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
    · simp [eLpNorm_of_not_aestronglyMeasurable hν]
  · simp [eLpNorm_of_not_aestronglyMeasurable hμ]

private theorem ball_and_collar_measure (x₀ : Domain) {r : ℝ} (hr : 0 < r) :
    volume.restrict (ball x₀ (5 * r / 4)) =
      volume.restrict (ball x₀ r) +
        volume.restrict (collar x₀ r) := by
  let U := ball x₀ r ∪ collar x₀ r
  have hnull := Measure.addHaar_sphere (volume : Measure Domain) x₀ r
  have hmem : ∀ᵐ x ∂(volume : Measure Domain), x ∉ sphere x₀ r := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnull
  have he : ball x₀ (5 * r / 4) =ᵐ[(volume : Measure Domain)] U := by
    filter_upwards [hmem] with x hx
    apply propext
    simp only [mem_sphere] at hx
    simp only [U, mem_union, mem_ball, collar, mem_ofPred_eq, ← dist_eq_norm]
    constructor
    · intro h
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr ⟨hgt, h⟩
    · rintro (h | ⟨_, h⟩)
      · linarith
      · exact h
  rw [Measure.restrict_congr_set he]
  apply Measure.restrict_union
  · exact disjoint_left.mpr (fun x hx hy =>
      (not_lt_of_ge (mem_ball.mp hx).le) (by simpa only [dist_eq_norm] using hy.1))
  · exact measurableSet_collar x₀ r

private theorem fderiv_eLpNorm_le_coordinateGradient {rank : ℕ}
    (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) (μ : Measure Domain) :
    eLpNorm (fderiv ℝ f) 2 μ ≤ eLpNorm (coordinateGradient f) 2 μ := by
  exact eLpNorm_mono (f := fderiv ℝ f) (g := coordinateGradient f) (μ := μ) (p := 2)
    (hf.continuous_fderiv (by simp)).aestronglyMeasurable (fun x => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (fderiv_norm_sq_le_coordinateGradient f x))

private theorem cutoff_ball_estimate {rank : ℕ} (x₀ : Domain) {r : ℝ} (hr : 0 < r)
    {f g : Domain → MatrixFiber rank} (hg : ContDiff ℝ 1 g)
    (hfg : EqOn g f (ball x₀ r)) (L : ℝ≥0)
    (hL : ∀ x, ‖fderiv ℝ (cutoff x₀ r) x‖ ≤ L * r⁻¹) :
    eLpNorm f 4 (domainMeasure (ball x₀ r)) ≤
      (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Domain) 2 : ℝ≥0∞) *
        (eLpNorm (fderiv ℝ g) 2 (domainMeasure (ball x₀ (5 * r / 4))) +
          ENNReal.ofReal ((L : ℝ) * r⁻¹) *
            eLpNorm g 2 (domainMeasure (ball x₀ (5 * r / 4)))) := by
  let E : Domain → MatrixFiber rank := fun x => cutoff x₀ r x • g x
  let μ := domainMeasure (ball x₀ (5 * r / 4))
  have hcut := cutoff_contDiff x₀ r
  have hE : ContDiff ℝ 1 E := hcut.smul hg
  have hEc : HasCompactSupport E := (cutoff_hasCompactSupport x₀ hr).smul_right
  have hdim : Module.finrank ℝ Domain = 4 := by simp [Domain]
  have h4 := critical_sobolev_four (volume : Measure Domain) hdim hE hEc
  have hEq : f =ᵐ[domainMeasure (ball x₀ r)] E := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Domain)) measurableSet_ball] with x hx
    simp only [E, cutoff_eq_one x₀ x hr hx, one_smul, hfg hx]
  rw [eLpNorm_congr_ae hEq]
  refine (eLpNorm_restrict_le E 4 _ _).trans (h4.trans (mul_le_mul_right ?_ _))
  have hsupport : Function.support (fderiv ℝ E) ⊆ ball x₀ (5 * r / 4) := by
    apply (support_fderiv_subset ℝ).trans
    apply (tsupport_smul_subset_left (cutoff x₀ r) g).trans
    apply (cutoff_tsupport_subset x₀ hr).trans
    intro x hx
    rw [mem_closedBall] at hx
    exact mem_ball.mpr (by linarith)
  rw [← eLpNorm_restrict_eq_of_support_subset
    (hE.continuous_fderiv (by simp)).aestronglyMeasurable hsupport]
  let c : ℝ := (L : ℝ) * r⁻¹
  have hc : 0 ≤ c := mul_nonneg L.coe_nonneg (inv_nonneg.mpr hr.le)
  have hpoint (x : Domain) :
      ‖fderiv ℝ E x‖ ≤ ‖fderiv ℝ g x‖ + c * ‖g x‖ := by
    apply (norm_fderiv_cutoff_le (hcut.differentiable (by simp) x)
      (hg.differentiable (by simp) x)).trans
    calc
      ‖cutoff x₀ r x‖ * ‖fderiv ℝ g x‖ + ‖fderiv ℝ (cutoff x₀ r) x‖ * ‖g x‖ ≤
          1 * ‖fderiv ℝ g x‖ + c * ‖g x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (cutoff_norm_le x₀ x r) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _))
      _ = _ := by rw [one_mul]
  calc
    eLpNorm (fderiv ℝ E) 2 μ ≤
        eLpNorm ((fun x => ‖fderiv ℝ g x‖) + c • (fun x => ‖g x‖)) 2 μ :=
      eLpNorm_mono_real (hE.continuous_fderiv (by simp)).aestronglyMeasurable hpoint
    _ ≤ eLpNorm (fun x => ‖fderiv ℝ g x‖) 2 μ + eLpNorm (c • (fun x => ‖g x‖)) 2 μ :=
      eLpNorm_add_le (by norm_num)
    _ = _ := by
      rw [eLpNorm_const_smul,
        eLpNorm_norm _ hg.continuous.aestronglyMeasurable,
        eLpNorm_norm _ (hg.continuous_fderiv (by simp)).aestronglyMeasurable, ← ofReal_norm,
        Real.norm_of_nonneg hc]

private theorem eLpNorm_two_pullback_le {V : Type*} [NormedAddCommGroup V]
    {T : Domain → Domain} (hT : Measurable T) {μ ν : Measure Domain} (D : ℝ≥0)
    (hmap : Measure.map T μ ≤ (D : ℝ≥0∞) • ν)
    {f : Domain → V} (hf : Continuous f) :
    eLpNorm (f ∘ T) 2 μ ≤ ((D ^ (1 / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) * eLpNorm f 2 ν := by
  rw [← eLpNorm_map_measure hf.aestronglyMeasurable hT.aemeasurable]
  refine (eLpNorm_mono_measure f hmap).trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞) f D hf.aestronglyMeasurable, smul_eq_mul,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private theorem eLpNorm_two_of_two_pullbacks {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    {T₁ T₂ : Domain → Domain} (hT₁ : Measurable T₁) (hT₂ : Measurable T₂)
    {μ ν : Measure Domain} (D a b : ℝ≥0)
    (hmap₁ : Measure.map T₁ μ ≤ (D : ℝ≥0∞) • ν)
    (hmap₂ : Measure.map T₂ μ ≤ (D : ℝ≥0∞) • ν)
    {f : Domain → V} (hf : Continuous f) (g : Domain → W) (hg : AEStronglyMeasurable g μ)
    (hpoint : ∀ᵐ x ∂μ,
      ‖g x‖ ≤ (a : ℝ) * ‖f (T₁ x)‖ + (b : ℝ) * ‖f (T₂ x)‖) :
    eLpNorm g 2 μ ≤ (↑((a + b) * D ^ (1 / 2 : ℝ)) : ℝ≥0∞) * eLpNorm f 2 ν := by
  let u : Domain → ℝ := fun x => ‖f (T₁ x)‖
  let v : Domain → ℝ := fun x => ‖f (T₂ x)‖
  have hfu : AEStronglyMeasurable (f ∘ T₁) μ :=
    (hf.aestronglyMeasurable (μ := Measure.map T₁ μ)).comp_aemeasurable hT₁.aemeasurable
  have hfv : AEStronglyMeasurable (f ∘ T₂) μ :=
    (hf.aestronglyMeasurable (μ := Measure.map T₂ μ)).comp_aemeasurable hT₂.aemeasurable
  have hscaled (c : ℝ≥0) (w : Domain → ℝ) :
      eLpNorm ((c : ℝ) • w) 2 μ = (c : ℝ≥0∞) * eLpNorm w 2 μ := by
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg c.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
  calc
    eLpNorm g 2 μ ≤ eLpNorm ((a : ℝ) • u + (b : ℝ) • v) 2 μ :=
      eLpNorm_mono_ae_real hg hpoint
    _ ≤ eLpNorm ((a : ℝ) • u) 2 μ + eLpNorm ((b : ℝ) • v) 2 μ :=
      eLpNorm_add_le (by norm_num)
    _ ≤ (a : ℝ≥0∞) * (↑(D ^ (1 / 2 : ℝ) : ℝ≥0) * eLpNorm f 2 ν) +
        (b : ℝ≥0∞) * (↑(D ^ (1 / 2 : ℝ) : ℝ≥0) * eLpNorm f 2 ν) := by
      rw [hscaled, hscaled]
      change (a : ℝ≥0∞) * eLpNorm (fun x => ‖(f ∘ T₁) x‖) 2 μ +
        (b : ℝ≥0∞) * eLpNorm (fun x => ‖(f ∘ T₂) x‖) 2 μ ≤ _
      rw [eLpNorm_norm _ hfu, eLpNorm_norm _ hfv]
      exact add_le_add (mul_le_mul_right (eLpNorm_two_pullback_le hT₁ D hmap₁ hf) _)
        (mul_le_mul_right (eLpNorm_two_pullback_le hT₂ D hmap₂ hf) _)
    _ = _ := by push_cast; rw [← add_mul, mul_assoc]

private theorem eLpNorm_two_ball_extension_le {V : Type*} [NormedAddCommGroup V]
    (x₀ : Domain) {r : ℝ} (hr : 0 < r) {g f : Domain → V}
    (hEq : EqOn g f (ball x₀ r)) (C : ℝ≥0)
    (hcol : eLpNorm g 2 (volume.restrict (collar x₀ r)) ≤
      (C : ℝ≥0∞) * eLpNorm f 2 (volume.restrict (ball x₀ r))) :
    eLpNorm g 2 (volume.restrict (ball x₀ (5 * r / 4))) ≤
      ((1 + C : ℝ≥0) : ℝ≥0∞) * eLpNorm f 2 (volume.restrict (ball x₀ r)) := by
  have hae : g =ᵐ[volume.restrict (ball x₀ r)] f := (ae_restrict_mem measurableSet_ball).mono hEq
  rw [ball_and_collar_measure x₀ hr]
  refine (eLpNorm_two_add_measure_le g _ _).trans ?_
  rw [eLpNorm_congr_ae hae, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
  exact add_le_add_right hcol _

open RadialCollarMaps SmoothBallExtension

private def collarL2Factor : ℝ≥0 := (6561 : ℝ≥0) ^ (1 / 2 : ℝ)

private def valueFactor : ℝ≥0 := 1 + (3 + 2) * collarL2Factor

private def derivativeFactor : ℝ≥0 := 1 + (24 + 16) * collarL2Factor

private def cutoffDerivativeConstant : ℝ≥0 := Classical.choose exists_cutoff_derivative_bound

private theorem cutoff_derivative_bound (x₀ x : Domain) (r : ℝ) (hr : 0 < r) :
    ‖fderiv ℝ (cutoff x₀ r) x‖ ≤ cutoffDerivativeConstant * r⁻¹ :=
  Classical.choose_spec exists_cutoff_derivative_bound x₀ x r hr

private theorem raw_value_and_derivative_bounds {rank : ℕ} (x₀ : Domain) {r : ℝ}
    (hr : 0 < r) {f : Domain → MatrixFiber rank} (hf : ContDiff ℝ 1 f) :
    eLpNorm (raw x₀ r f) 2 (domainMeasure (ball x₀ (5 * r / 4))) ≤
        (valueFactor : ℝ≥0∞) * eLpNorm f 2 (domainMeasure (ball x₀ r)) ∧
      eLpNorm (fderiv ℝ (raw x₀ r f)) 2 (domainMeasure (ball x₀ (5 * r / 4))) ≤
        (derivativeFactor : ℝ≥0∞) * eLpNorm (fderiv ℝ f) 2 (domainMeasure (ball x₀ r)) := by
  have hT₁ := RadialCollarMaps.measurable_radialMap x₀ r 1
  have hT₂ := RadialCollarMaps.measurable_radialMap x₀ r 2
  have hmap₁ := map_radialMap_collar_le x₀ hr (k := 1) (by norm_num) (by norm_num)
  have hmap₂ := map_radialMap_collar_le x₀ hr (k := 2) (by norm_num) (by norm_num)
  have hcollar := measurableSet_collar x₀ r
  have houtside (x : Domain) (hx : x ∈ collar x₀ r) : x ∉ closedBall x₀ r :=
    fun h => hx.1.not_ge (by simpa only [mem_closedBall, dist_eq_norm] using h)
  have hEq : EqOn (raw x₀ r f) f (ball x₀ r) :=
    fun _ hx => raw_eq_of_mem x₀ r f (ball_subset_closedBall hx)
  have hEqD : EqOn (fderiv ℝ (raw x₀ r f)) (fderiv ℝ f) (ball x₀ r) := by
    intro x hx
    have hloc : raw x₀ r f =ᶠ[𝓝 x] f :=
      (isOpen_ball.eventually_mem hx).mono (fun _ hy => hEq hy)
    exact hloc.fderiv_eq
  have hval := eLpNorm_two_of_two_pullbacks hT₁ hT₂ 6561 3 2 hmap₁ hmap₂
    hf.continuous (raw x₀ r f) (contDiff_raw x₀ hr hf).continuous.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Domain)) hcollar] with x hx
      rw [raw_eq_of_notMem x₀ r f (houtside x hx), outer]
      simpa only [NNReal.coe_ofNat, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
        Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using
        (norm_sub_le ((3:ℝ) • f (radialMap x₀ r 1 x)) ((2:ℝ) • f (radialMap x₀ r 2 x))))
  have hder := eLpNorm_two_of_two_pullbacks hT₁ hT₂ 6561 24 16 hmap₁ hmap₂
    (hf.continuous_fderiv (by simp)) (fderiv ℝ (raw x₀ r f))
    ((contDiff_raw x₀ hr hf).continuous_fderiv (by simp)).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Domain)) hcollar] with x hx
      have hne : x ≠ x₀ := by
        intro he
        have hz : ‖x - x₀‖ = 0 := by simp [he]
        exact (hr.trans hx.1).ne' hz
      have hloc : raw x₀ r f =ᶠ[𝓝 x] outer x₀ r f :=
        (isClosed_closedBall.isOpen_compl.eventually_mem (houtside x hx)).mono
          (fun _ hy => raw_eq_of_notMem x₀ r f hy)
      rw [hloc.fderiv_eq, (hasFDerivAt_outer x₀ r hf hne).fderiv]
      have h₁ := norm_fderiv_radialMap_le x₀ hr (k := 1) (by norm_num) (by norm_num) hx.1.le
      have h₂ := norm_fderiv_radialMap_le x₀ hr (k := 2) (by norm_num) (by norm_num) hx.1.le
      let D₁ := fderiv ℝ f (radialMap x₀ r 1 x)
      let D₂ := fderiv ℝ f (radialMap x₀ r 2 x)
      let T₁ := fderiv ℝ (radialMap x₀ r 1) x
      let T₂ := fderiv ℝ (radialMap x₀ r 2) x
      change ‖(3 : ℝ) • D₁.comp T₁ - (2 : ℝ) • D₂.comp T₂‖ ≤
        (24 : ℝ) * ‖D₁‖ + 16 * ‖D₂‖
      calc
        _ ≤ ‖(3 : ℝ) • D₁.comp T₁‖ + ‖(2 : ℝ) • D₂.comp T₂‖ := norm_sub_le _ _
        _ ≤ 3 * (‖D₁‖ * 8) + 2 * (‖D₂‖ * 8) := by
          simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
            Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
          exact add_le_add
            (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left h₁ (norm_nonneg D₁))) (by norm_num))
            (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left h₂ (norm_nonneg D₂))) (by norm_num))
        _ = _ := by ring)
  constructor
  · apply eLpNorm_two_ball_extension_le x₀ hr hEq ((3 + 2) * collarL2Factor)
    exact hval
  · apply eLpNorm_two_ball_extension_le x₀ hr hEqD ((24 + 16) * collarL2Factor)
    exact hder

/-- A single finite Sobolev constant for all centres, radii, and matrix ranks. -/
def smoothConstant : ℝ≥0 :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Domain) 2 *
    (derivativeFactor + cutoffDerivativeConstant * valueFactor)

/-- The actual smooth critical inhomogeneous Sobolev inequality on a ball. -/
theorem smooth_ball_estimate {rank : ℕ} (x₀ : Domain) {r : ℝ} (hr : 0 < r)
    {f : Domain → MatrixFiber rank} (hf : ContDiff ℝ 1 f) :
    eLpNorm f 4 (domainMeasure (ball x₀ r)) ≤ (smoothConstant : ℝ≥0∞) *
      (eLpNorm (coordinateGradient f) 2 (domainMeasure (ball x₀ r)) +
        ENNReal.ofReal r⁻¹ * eLpNorm f 2 (domainMeasure (ball x₀ r))) := by
  let μ := domainMeasure (ball x₀ r)
  let K := (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Domain) 2 : ℝ≥0∞)
  let A := (derivativeFactor : ℝ≥0∞)
  let B := (valueFactor : ℝ≥0∞)
  let L := cutoffDerivativeConstant
  let P := eLpNorm (coordinateGradient f) 2 μ
  let Q := eLpNorm f 2 μ
  let ρ := ENNReal.ofReal r⁻¹
  have hEq : EqOn (raw x₀ r f) f (ball x₀ r) :=
    fun _ hx => raw_eq_of_mem x₀ r f (ball_subset_closedBall hx)
  have hE := cutoff_ball_estimate x₀ hr (contDiff_raw x₀ hr hf) hEq L
    (fun x => cutoff_derivative_bound x₀ x r hr)
  obtain ⟨hval, hder⟩ := raw_value_and_derivative_bounds x₀ hr hf
  have hgrad : eLpNorm (fderiv ℝ f) 2 μ ≤ P := fderiv_eLpNorm_le_coordinateGradient f hf μ
  calc
    _ ≤ K * (A * P + ENNReal.ofReal ((L : ℝ) * r⁻¹) * (B * Q)) :=
      hE.trans (mul_le_mul_right (add_le_add
        (hder.trans (mul_le_mul_right hgrad _)) (mul_le_mul_right hval _)) _)
    _ = K * (A * P + (L : ℝ≥0∞) * B * (ρ * Q)) := by
      rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      change K * (A * P + ((L : ℝ≥0∞) * ρ) * (B * Q)) = _
      ac_rfl
    _ ≤ K * ((A + (L : ℝ≥0∞) * B) * (P + ρ * Q)) := by
      rw [mul_add (A + _)]
      exact mul_le_mul_right (add_le_add
        (mul_le_mul_left (le_add_right le_rfl) _)
        (mul_le_mul_left (le_add_left le_rfl) _)) _
    _ = _ := by
      simp only [smoothConstant, ENNReal.coe_mul, ENNReal.coe_add, K, A, B, L, P, Q, ρ, μ,
        mul_assoc]

theorem smoothInhomogeneousEstimate (rank : ℕ) (x₀ : Domain) (R : ℝ) :
    WeakBallSobolevTransfer.SmoothInhomogeneousEstimate (rank := rank) x₀ R smoothConstant := by
  intro r hr _ f hf
  rw [ENNReal.ofReal_coe_nnreal]
  exact smooth_ball_estimate x₀ hr hf

/-- The proved critical mean-zero bound for genuine L² weak Sobolev pairs. -/
theorem strongCriticalBound_ball (rank : ℕ) (x₀ : Domain) {R : ℝ} (hR : 0 < R) :
    WeakSobolevNeumann.StrongCriticalBound (rank := rank) (ball x₀ R)
      (17 * (smoothConstant : ℝ)) :=
  WeakBallSobolevTransfer.strongCriticalBound_of_smooth x₀ hR smoothConstant.coe_nonneg
    (smoothInhomogeneousEstimate rank x₀ R)

/-- The centred critical bound in the form used by Coulomb alignment
and forced stability on Euclidean balls. -/
theorem criticalPoincareSobolev_ball (rank : ℕ) (x₀ : Domain) {R : ℝ} (hR : 0 < R) :
    CriticalPoincareSobolev (rank := rank) (ball x₀ R) (17 * (smoothConstant : ℝ)) :=
  CriticalPoincareBridge.criticalPoincareSobolev_of_strong (ball x₀ R)
    (strongCriticalBound_ball rank x₀ hR)

/-- The ball Neumann problem with both domain estimates supplied by proofs. -/
theorem exists_unique_graph_solution {rank : ℕ} (x₀ : Domain) {R : ℝ} (hR : 0 < R)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball x₀ R)))
    (hsmall : 34 * (smoothConstant : ℝ) * ‖a‖ < 1)
    (B : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R))) :
    ∃! z : WeakSobolevClosed.MeanZeroSpace (rank := rank) (ball x₀ R),
      ∀ w, WeakSobolevNeumann.form (ball x₀ R) (strongCriticalBound_ball rank x₀ hR)
        (by positivity) a z w = -inner ℝ B (WeakSobolevClosed.gradient (ball x₀ R) w) :=
  WeakBallSobolevTransfer.exists_unique_graph_solution_of_smooth x₀ hR smoothConstant.coe_nonneg
    (smoothInhomogeneousEstimate rank x₀ R) a hsmall B

end
end YangMillsUniqueness.Spatial.SmoothBallSobolev
