import YangMillsUniqueness.Spatial.WeakLinearCoulombAlignment
import YangMillsUniqueness.Analysis.BoundedMultiplierLimit
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Actual L2 classes for a bounded-derivative nonlinear composition

A C1 matrix map with globally bounded derivative acts continuously on
L2 values over finite measure. Its literal derivative action on spatial
coefficient arrays lies in L2 and passes strong graph limits. These are
analytic constructions used to prove the weak chain rule, not an assumed
Sobolev composition or gauge-tangency contract.
-/

namespace YangMillsUniqueness.Spatial.WeakChainData

noncomputable section
open MeasureTheory Geometry Filter WeakCoulombAlignment
open scoped ENNReal Topology NNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}
variable (F : MatrixFiber rank → MatrixFiber rank) (hF : ContDiff ℝ 1 F)
    (K : ℝ≥0) (hB : ∀ X, ‖fderiv ℝ F X‖ ≤ (K : ℝ))

include hF hB in
theorem lipschitz : LipschitzWith K F :=
  lipschitzWith_of_nnnorm_fderiv_le (hF.differentiable (by simp)) (fun X => NNReal.coe_le_coe.mp (hB X))

include hF hB in
theorem lipschitz_centered : LipschitzWith K (fun X => F X-F 0) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simpa only [dist_sub_right] using (lipschitz F hF K hB).dist_le_mul X Y

def differential (X : MatrixFiber rank) (D : CoefficientFiber rank) : CoefficientFiber rank :=
  mapCoefficients (fderiv ℝ F X) D

@[simp] theorem differential_apply (X : MatrixFiber rank) (D : CoefficientFiber rank) (i : Fin 4) :
    differential F X D i = fderiv ℝ F X (D i) := rfl

include hF in
theorem continuous_differential : Continuous (fun p : MatrixFiber rank × CoefficientFiber rank => differential F p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => MatrixFiber rank)).comp
  apply continuous_pi
  intro i
  exact ((hF.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 => MatrixFiber rank) i).comp continuous_snd)

include hB in
theorem norm_differential_le (X : MatrixFiber rank) (D : CoefficientFiber rank) :
    ‖differential F X D‖ ≤ (K : ℝ)*‖D‖ :=
  (norm_mapCoefficients_le _ _).trans (mul_le_mul_of_nonneg_right (hB X) (norm_nonneg D))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

include hF hB in
theorem memLp_differential (q : Lp (MatrixFiber rank) 2 μ) (D : Lp (CoefficientFiber rank) 2 μ) :
    MemLp (fun x => differential F (q x) (D x)) 2 μ := by
  have hm := (continuous_differential F hF).comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable q).prodMk (Lp.aestronglyMeasurable D))
  apply ((Lp.memLp D).norm.const_mul (K : ℝ)).mono' hm
  exact Eventually.of_forall (fun x => norm_differential_le F K hB (q x) (D x))

def gradient (q : Lp (MatrixFiber rank) 2 μ) (D : Lp (CoefficientFiber rank) 2 μ) :
    Lp (CoefficientFiber rank) 2 μ :=
  (memLp_differential F hF K hB q D).toLp (fun x => differential F (q x) (D x))

theorem gradient_ae (q : Lp (MatrixFiber rank) 2 μ) (D : Lp (CoefficientFiber rank) 2 μ) :
    gradient F hF K hB q D =ᵐ[μ] fun x => differential F (q x) (D x) := MemLp.coeFn_toLp _

theorem norm_gradient_le (q : Lp (MatrixFiber rank) 2 μ) (D : Lp (CoefficientFiber rank) 2 μ) :
    ‖gradient F hF K hB q D‖ ≤ (K : ℝ)*‖D‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [gradient_ae F hF K hB q D] with x hx
  rw [hx]
  exact norm_differential_le F K hB _ _

theorem gradient_sub (q : Lp (MatrixFiber rank) 2 μ) (D E : Lp (CoefficientFiber rank) 2 μ) :
    gradient F hF K hB q (D-E) = gradient F hF K hB q D-gradient F hF K hB q E := by
  apply Lp.ext
  filter_upwards [gradient_ae F hF K hB q (D-E), gradient_ae F hF K hB q D,
    gradient_ae F hF K hB q E, Lp.coeFn_sub D E,
    Lp.coeFn_sub (gradient F hF K hB q D) (gradient F hF K hB q E)] with x hx hd he hi ho
  rw [hx, ho]
  rw [hi]
  change differential F (q x) (D x-E x) = gradient F hF K hB q D x-gradient F hF K hB q E x
  rw [hd, he]
  ext i
  simp only [differential_apply, PiLp.sub_apply, map_sub]

include hF hB in
theorem tendsto_differential_fixed
    {q : ℕ → Lp (MatrixFiber rank) 2 μ} {q₀ : Lp (MatrixFiber rank) 2 μ}
    (D : Lp (CoefficientFiber rank) 2 μ) (hq : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun n => eLpNorm (fun x => differential F (q n x) (D x)-differential F (q₀ x) (D x)) 2 μ)
      atTop (𝓝 0) := by
  have him : TendstoInMeasure μ (fun n => q n) atTop q₀ :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hq)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ks, hks, hqa⟩ := (him.comp hns).exists_seq_tendsto_ae
  refine ⟨ks, ?_⟩
  apply BoundedMultiplierLimit.tendsto_l2_of_dominated_ae
    (b := fun x => (K : ℝ)*‖D x‖)
    (fun n => (memLp_differential F hF K hB (q (ns (ks n))) D).aestronglyMeasurable)
    (memLp_differential F hF K hB q₀ D) ((Lp.memLp D).norm.const_mul (K : ℝ))
  · intro n
    filter_upwards with x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _))] using
      norm_differential_le F K hB (q (ns (ks n)) x) (D x)
  · filter_upwards [hqa] with x hx
    have hc : Continuous (fun X : MatrixFiber rank => differential F X (D x)) :=
      (continuous_differential F hF).comp (continuous_id.prodMk continuous_const)
    exact hc.continuousAt.tendsto.comp hx

theorem tendsto_gradient
    {q : ℕ → Lp (MatrixFiber rank) 2 μ} {q₀ : Lp (MatrixFiber rank) 2 μ}
    {D : ℕ → Lp (CoefficientFiber rank) 2 μ} {D₀ : Lp (CoefficientFiber rank) 2 μ}
    (hq : Tendsto q atTop (𝓝 q₀)) (hD : Tendsto D atTop (𝓝 D₀)) :
    Tendsto (fun n => gradient F hF K hB (q n) (D n)) atTop (𝓝 (gradient F hF K hB q₀ D₀)) := by
  have hf : Tendsto (fun n => gradient F hF K hB (q n) D₀) atTop (𝓝 (gradient F hF K hB q₀ D₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n x => differential F (q n x) (D₀ x))
      (fun n => memLp_differential F hF K hB (q n) D₀)
      (fun x => differential F (q₀ x) (D₀ x)) (memLp_differential F hF K hB q₀ D₀)).mpr
        (tendsto_differential_fixed F hF K hB D₀ hq)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hdn := tendsto_iff_norm_sub_tendsto_zero.mp hD
  have hfn := tendsto_iff_norm_sub_tendsto_zero.mp hf
  have hbound : Tendsto (fun n => (K : ℝ)*‖D n-D₀‖+
      ‖gradient F hF K hB (q n) D₀-gradient F hF K hB q₀ D₀‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (hdn.const_mul (K : ℝ)).add hfn
  apply squeeze_zero (fun n => norm_nonneg _) _ hbound
  intro n
  have he := norm_gradient_le F hF K hB (q n) (D n-D₀)
  rw [gradient_sub] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ (gradient F hF K hB (q n) D₀) _).trans
    (add_le_add_left he _)

section FiniteMeasure
variable [IsFiniteMeasure μ]

def value (q : Lp (MatrixFiber rank) 2 μ) : Lp (MatrixFiber rank) 2 μ :=
  (lipschitz_centered F hF K hB).compLp (by simp) q + Lp.const 2 μ (F 0)

theorem value_ae (q : Lp (MatrixFiber rank) 2 μ) : value F hF K hB q =ᵐ[μ] fun x => F (q x) := by
  filter_upwards [Lp.coeFn_add ((lipschitz_centered F hF K hB).compLp (by simp) q)
    (Lp.const 2 μ (F 0)), (lipschitz_centered F hF K hB).coeFn_compLp (by simp) q,
    Lp.coeFn_const 2 μ (F 0)] with x hx hy hz
  change value F hF K hB q x = _ at hx
  rw [hx]
  change (lipschitz_centered F hF K hB).compLp (by simp) q x + Lp.const 2 μ (F 0) x = _
  rw [hy, hz]
  exact sub_add_cancel _ _

theorem continuous_value : Continuous (value (μ := μ) F hF K hB) :=
  ((lipschitz_centered F hF K hB).continuous_compLp (by simp)).add continuous_const

end FiniteMeasure
end
end YangMillsUniqueness.Spatial.WeakChainData
