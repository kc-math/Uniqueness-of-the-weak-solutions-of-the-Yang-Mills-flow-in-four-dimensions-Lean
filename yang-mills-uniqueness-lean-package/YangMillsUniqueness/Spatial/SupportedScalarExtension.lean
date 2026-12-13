import YangMillsUniqueness.Analysis.LpZeroExtensionLinear
import YangMillsUniqueness.Spatial.BoundedScalarLpOperator
import YangMillsUniqueness.Spatial.WeakCutoff

/-! A genuine bounded scalar multiplier on a restricted Lp space,
followed by the SAME isometric zero extension. It is a bounded linear
operator and has its literal global supported product representative. -/

namespace YangMillsUniqueness.Spatial.SupportedScalarExtension
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {U : Set Domain} (hU : MeasurableSet U) {f : Domain → ℝ} (hf : Continuous f)
  {B : ℝ} (hB : 0≤B) (hb : ∀ x∈U,‖f x‖≤B)

def data : BoundedScalarLpOperator.Data (domainMeasure U) where
  value := f
  measurable := hf.aestronglyMeasurable
  bound := B
  nonneg := hB
  bounded := by filter_upwards [ae_restrict_mem hU] with x hx; exact hb x hx

def operator (p : ℝ≥0∞) [Fact (1≤p)] : Lp H p (domainMeasure U) →L[ℝ] Lp H p (volume : Measure Domain) :=
  (LpZeroExtensionLinear.map volume U hU p).comp (BoundedScalarLpOperator.operator (data hU hf hB hb) p)

theorem operator_ae (p : ℝ≥0∞) [Fact (1≤p)] (q : Lp H p (domainMeasure U)) :
    operator hU hf hB hb p q =ᵐ[volume] U.indicator (fun x => f x • q x) := by
  have hs := (ae_restrict_iff' hU).mp (BoundedScalarLpOperator.operator_ae (data hU hf hB hb) p q)
  filter_upwards [LpZeroExtensionLinear.map_ae volume U hU p
    (BoundedScalarLpOperator.operator (data hU hf hB hb) p q),hs] with x he hs
  change operator hU hf hB hb p q x=_ at he
  rw [he]
  by_cases hx : x∈U
  · rw [indicator_of_mem hx _,indicator_of_mem hx _,hs hx]
    rfl
  · rw [indicator_of_notMem hx _,indicator_of_notMem hx _]

theorem product_ae (hz : ∀ x∉U,f x=0) (p : ℝ≥0∞) [Fact (1≤p)] (q : Lp H p (domainMeasure U)) :
    operator hU hf hB hb p q =ᵐ[volume] fun x => f x • q x := by
  filter_upwards [operator_ae hU hf hB hb p q] with x he
  rw [he]
  by_cases hx : x∈U
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx _,hz x hx,zero_smul]

theorem norm_apply_le (p : ℝ≥0∞) [Fact (1≤p)] (q : Lp H p (domainMeasure U)) :
    ‖operator hU hf hB hb p q‖≤B*‖q‖ := by
  change ‖LpZeroExtensionLinear.map volume U hU p (BoundedScalarLpOperator.operator (data hU hf hB hb) p q)‖≤_
  rw [LpZeroExtensionLinear.norm_map]
  exact BoundedScalarLpOperator.norm_multiply_le (data hU hf hB hb) p q

theorem norm_operator_le (p : ℝ≥0∞) [Fact (1≤p)] : ‖operator (H := H) hU hf hB hb p‖≤B :=
  ContinuousLinearMap.opNorm_le_bound _ hB (norm_apply_le hU hf hB hb p)

end
end YangMillsUniqueness.Spatial.SupportedScalarExtension
