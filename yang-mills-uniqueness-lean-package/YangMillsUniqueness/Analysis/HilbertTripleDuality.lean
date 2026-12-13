import YangMillsUniqueness.Analysis.TimeDifferenceQuotient
import YangMillsUniqueness.Spatial.BoundedScalarLpOperator

/-! Actual pivot duality and the convergent finite-difference energy
pairing. The derivative is V-dual-valued; no H-valued derivative is
substituted for it. This is not yet the interval energy chain rule. -/

namespace YangMillsUniqueness.HilbertTripleDuality
noncomputable section
open MeasureTheory Filter Set TimeTranslationAverage
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def pivot (i : V →L[ℝ] H) : H →L[ℝ] StrongDual ℝ V :=
  ((ContinuousLinearMap.compL ℝ V H ℝ).flip i).comp (innerSL ℝ)

theorem pivot_apply (i : V →L[ℝ] H) (x : H) (z : V) :
    pivot i x z = inner ℝ x (i z) := rfl

theorem norm_pivot_apply_le (i : V →L[ℝ] H) (x : H) :
    ‖pivot i x‖ ≤ ‖x‖ * ‖i‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro z
  rw [pivot_apply]
  exact (norm_inner_le_norm _ _).trans (by
    calc
      ‖x‖ * ‖i z‖ ≤ ‖x‖ * (‖i‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left (i.le_opNorm z) (norm_nonneg _)
      _ = ‖x‖ * ‖i‖ * ‖z‖ := (mul_assoc _ _ _).symm)

theorem energy_increment (i : V →L[ℝ] H) (a b : V) :
    ‖i a‖ ^ 2 - ‖i b‖ ^ 2 = (pivot i (i a) - pivot i (i b)) (a+b) := by
  rw [sub_apply, pivot_apply, pivot_apply, map_add,
    inner_add_right, inner_add_right, real_inner_comm (i b) (i a),
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

def evaluation : StrongDual ℝ V →L[ℝ] V →L[ℝ] ℝ :=
  ContinuousLinearMap.id ℝ (StrongDual ℝ V)

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def timePairing : Lp (StrongDual ℝ V) 2 (volume : Measure ℝ) →L[ℝ]
    Lp V 2 (volume : Measure ℝ) →L[ℝ] ℝ :=
  (evaluation (V := V)).lpPairing volume 2 2

theorem timePairing_eq_integral (f : Lp (StrongDual ℝ V) 2 (volume : Measure ℝ))
    (q : Lp V 2 (volume : Measure ℝ)) :
    timePairing f q = ∫ t, f t (q t) :=
  ContinuousLinearMap.lpPairing_eq_integral _ f q

theorem integrable_evaluation (f : Lp (StrongDual ℝ V) 2 (volume : Measure ℝ))
    (q : Lp V 2 (volume : Measure ℝ)) : Integrable (fun t => f t (q t)) volume := by
  exact memLp_one_iff_integrable.mp
    ((evaluation (V := V)).memLp_of_bilin 1 (Lp.memLp f) (Lp.memLp q))

theorem tendsto_average_pairing_sum
    (f : Lp (StrongDual ℝ V) 2 (volume : Measure ℝ))
    (q : Lp V 2 (volume : Measure ℝ))
    (A : Lp V 2 (volume : Measure ℝ) →L[ℝ] Lp V 2 (volume : Measure ℝ)) :
    Tendsto (fun h => timePairing (average f h) (A (q+translate q (-h))))
      (𝓝[>] (0 : ℝ)) (𝓝 (2*timePairing f (A q))) := by
  have ht : Tendsto (fun h : ℝ => translate q (-h)) (𝓝[>] (0 : ℝ)) (𝓝 q) := by
    simpa only [Function.comp_def, neg_zero, translate_zero] using
      (((continuous_translate q).comp continuous_neg).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hs : Tendsto (fun h => A (q+translate q (-h))) (𝓝[>] (0 : ℝ))
      (𝓝 (A (q+q))) :=
    (A.continuous.tendsto (q+q)).comp ((tendsto_const_nhds (x := q)).add ht)
  have hp := (timePairing (V := V)).continuous₂.tendsto
    ((f, A (q+q)))
  have hl := hp.comp ((tendsto_average f).prodMk_nhds hs)
  change Tendsto (fun h => timePairing (average f h) (A (q+translate q (-h))))
    (𝓝[>] (0 : ℝ)) (𝓝 (timePairing f (A (q+q)))) at hl
  simpa only [map_add, add_apply, two_mul] using hl

end
end YangMillsUniqueness.HilbertTripleDuality
