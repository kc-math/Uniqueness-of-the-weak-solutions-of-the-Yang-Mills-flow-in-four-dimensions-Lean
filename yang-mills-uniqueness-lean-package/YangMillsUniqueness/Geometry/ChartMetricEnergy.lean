import YangMillsUniqueness.Geometry.ChartMetricGram
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Actual chart-density regularity and coordinate curvature energy bounds

The weighted measures are atomless and regular, so genuine small-ball
measure theorems apply. Energy comparisons use the same faithfully
transported L2 field. The tensor convention retains the factor two
between ordered coefficients and coordinate two-form energy.
-/

namespace YangMillsUniqueness.Geometry.ChartMetricEnergy
noncomputable section
open MeasureTheory Set Filter Spatial.WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem density_locallyFinite {j : Domain → ℝ} (hj : Continuous j) (U : Set Domain) :
    IsLocallyFiniteMeasure (ChartMetricDensity.measure j U) := by
  letI : IsLocallyFiniteMeasure (domainMeasure U) := Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  exact IsLocallyFiniteMeasure.withDensity_ofReal hj

theorem density_noAtoms (j : Domain → ℝ) (U : Set Domain) :
    NullSingletonClass (ChartMetricDensity.measure j U) := by
  letI : NullSingletonClass (volume : Measure Domain) := inferInstance
  letI : NullSingletonClass (domainMeasure U) := by
    change NullSingletonClass ((volume : Measure Domain).restrict U)
    infer_instance
  change NullSingletonClass ((domainMeasure U).withDensity (fun x => ENNReal.ofReal (j x)))
  infer_instance

theorem density_regular {j : Domain → ℝ} (hj : Continuous j) (U : Set Domain) :
    (ChartMetricDensity.measure j U).Regular := by
  letI := density_locallyFinite hj U
  infer_instance

theorem density_outerRegular {j : Domain → ℝ} (hj : Continuous j) (U : Set Domain) :
    (ChartMetricDensity.measure j U).OuterRegular := by
  letI := density_regular hj U
  infer_instance

theorem gram_noAtoms (g : ChartMetricGram.GramField) (U : Set Domain) : NullSingletonClass (ChartMetricGram.volume g U) :=
  density_noAtoms (ChartMetricGram.density g) U

theorem gram_outerRegular {g : ChartMetricGram.GramField} (hg : Continuous g) (U : Set Domain) :
    (ChartMetricGram.volume g U).OuterRegular := density_outerRegular (ChartMetricGram.continuous_density hg) U

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {g : ChartMetricGram.GramField} {K U : Set Domain}
variable (hK : IsCompact K) (hne : K.Nonempty) (hg : Continuous g)
variable (hpos : ∀ x∈K,(g x).PosDef) (hU : MeasurableSet U) (hUK : U⊆K)

theorem norm_sq_bounds (q : Lp V 2 (domainMeasure U)) :
    ChartMetricDensity.lower (ChartMetricGram.density g) K*‖q‖^2≤
        ‖ChartMetricGram.equivalence hK hne hg hpos hU hUK q‖^2 ∧
      ‖ChartMetricGram.equivalence hK hne hg hpos hU hUK q‖^2≤
        ChartMetricDensity.upper (ChartMetricGram.density g) K*‖q‖^2 := by
  have hm := ChartMetricGram.lower_pos hK hne hg hpos
  have hM := ChartMetricGram.upper_pos hK hne hg hpos
  have hlo := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg q)) (norm_nonneg _)).mpr
    (ChartMetricGram.norm_equivalence_ge hK hne hg hpos hU hUK q)
  have hhi := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg q))).mpr
    (ChartMetricGram.norm_equivalence_le hK hne hg hpos hU hUK q)
  rw [mul_pow,Real.sq_sqrt hm.le] at hlo
  rw [mul_pow,Real.sq_sqrt hM.le] at hhi
  exact ⟨hlo,hhi⟩

theorem energy_bounds (q : Lp V 2 (domainMeasure U)) :
    ChartMetricDensity.lower (ChartMetricGram.density g) K*(∫x,‖q x‖^2 ∂domainMeasure U)≤
        (∫x,‖ChartMetricGram.equivalence hK hne hg hpos hU hUK q x‖^2 ∂ChartMetricGram.volume g U) ∧
      (∫x,‖ChartMetricGram.equivalence hK hne hg hpos hU hUK q x‖^2 ∂ChartMetricGram.volume g U)≤
        ChartMetricDensity.upper (ChartMetricGram.density g) K*(∫x,‖q x‖^2 ∂domainMeasure U) := by
  simpa only [Spatial.HilbertArrayLp.norm_sq_eq_integral] using norm_sq_bounds hK hne hg hpos hU hUK q

variable {rank : ℕ}

theorem ordered_curvature_energy (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U))
    (f : Domain → Fin 4 → Fin 4 → MatrixFiber rank)
    (hF : F =ᵐ[domainMeasure U] fun x => WithLp.toLp 2 (fun i => WithLp.toLp 2 (f x i))) :
    ‖ChartMetricGram.equivalence hK hne hg hpos hU hUK F‖^2=
      2*(∫x,ChartMetricGram.density g x*CoordinateCurvature.twoFormNormSq (f x) ∂domainMeasure U) := by
  have hf : ChartMetricGram.equivalence hK hne hg hpos hU hUK F =ᵐ[ChartMetricGram.volume g U]
      fun x => WithLp.toLp 2 (fun i => WithLp.toLp 2 (f x i)) :=
    (ChartMetricGram.equivalence_ae hK hne hg hpos hU hUK F).trans
      ((ChartMetricDensity.measure_absolutelyContinuous (j := ChartMetricGram.density g) (U := U)).ae_eq hF)
  have he := HilbertCurvature.norm_tensor_sq_eq_twice_form_energy (ChartMetricGram.volume g U)
    (ChartMetricGram.equivalence hK hne hg hpos hU hUK F) f hf
  rw [ChartMetricGram.integral_volume hg hU (fun x => CoordinateCurvature.twoFormNormSq (f x))] at he
  simpa only [smul_eq_mul] using he

end
end YangMillsUniqueness.Geometry.ChartMetricEnergy
