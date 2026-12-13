import YangMillsUniqueness.Analysis.TimeDifferenceQuotient

/-!
# Endpoint integrals of differences of an actual continuous path

A bounded weak limit of backward difference quotients is identified by
their interval integrals. The endpoint averages converge from continuity
alone; no time derivative or primitive of the target path is assumed.
-/

namespace YangMillsUniqueness.EndpointDifferenceIntegrals

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

def backwardAverage (F : ℝ → H) (h t : ℝ) : H := h⁻¹ • ∫ u in t-h..t, F u

theorem tendsto_backwardAverage {F : ℝ → H} (hF : Continuous F) (t : ℝ) :
    Tendsto (fun h => backwardAverage F h t) (𝓝[>] (0 : ℝ)) (𝓝 (F t)) := by
  have hd := (hF.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hneg₀ : Tendsto (fun h : ℝ => -h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun h : ℝ => -h) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hneg₀, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    change -h ≠ 0
    exact neg_ne_zero.mpr (ne_of_gt hh)
  have he (h : ℝ) : (-h)⁻¹ • ((∫ u in 0..t+(-h), F u)-(∫ u in 0..t, F u)) = backwardAverage F h t := by
    change (-h)⁻¹ • ((∫ u in 0..t-h, F u)-(∫ u in 0..t, F u)) = _
    rw [intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable 0 (t-h)) (hF.intervalIntegrable 0 t),
      intervalIntegral.integral_symm (t-h) t, inv_neg, neg_smul, smul_neg, neg_neg]
    rfl
  simpa only [Function.comp_def, he] using hd.tendsto_slope_zero.comp hneg

omit [CompleteSpace H] in
theorem integral_difference {F : ℝ → H} (hF : Continuous F) (h t : ℝ) :
    (∫ u in 0..t, h⁻¹ • (F u-F (u-h))) = backwardAverage F h t-backwardAverage F h 0 := by
  have hi : IntervalIntegrable (fun u : ℝ => F (u-h)) volume 0 t :=
    (hF.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub (hF.intervalIntegrable 0 t) hi,
    intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm' (hF.intervalIntegrable 0 t)
      (hF.intervalIntegrable (0-h) (t-h)) (hF.intervalIntegrable 0 (0-h)), smul_sub]
  rfl

theorem tendsto_integral_difference {F : ℝ → H} (hF : Continuous F) (t : ℝ) :
    Tendsto (fun h => ∫ u in 0..t, h⁻¹ • (F u-F (u-h))) (𝓝[>] (0 : ℝ)) (𝓝 (F t-F 0)) := by
  simpa only [integral_difference hF] using (tendsto_backwardAverage hF t).sub (tendsto_backwardAverage hF 0)

end
end YangMillsUniqueness.EndpointDifferenceIntegrals
