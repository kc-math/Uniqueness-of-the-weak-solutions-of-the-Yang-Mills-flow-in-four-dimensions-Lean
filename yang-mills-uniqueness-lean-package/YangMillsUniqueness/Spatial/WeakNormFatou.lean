import YangMillsUniqueness.Reuse.Carleson.ToMathlib.WeakType

/-!
# Fatou lower semicontinuity of the actual weak L1 norm

The strict norm superlevel indicators are lower semicontinuous under
almost-everywhere pointwise convergence. Fatou applied to their actual
weighted indicators proves lower semicontinuity of the weak L1 norm.
-/

namespace YangMillsUniqueness.Spatial.WeakNormFatou
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
variable {μ : Measure α} {F : ℕ → α → V} {G : α → V}

theorem weighted_distribution_le_liminf
    (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (G x))) (t : ℝ≥0) :
    (t : ℝ≥0∞) * distribution G t μ ≤
      atTop.liminf (fun n => (t : ℝ≥0∞) * distribution (F n) t μ) := by
  classical
  have hG := aestronglyMeasurable_of_tendsto_ae atTop hF hlim
  let I (f : α → V) : α → ℝ≥0∞ := {x | (t : ℝ≥0∞) < ‖f x‖ₑ}.indicator (fun _ => (t : ℝ≥0∞))
  have hm (n : ℕ) : AEMeasurable (I (F n)) μ :=
    aemeasurable_const.indicator₀ (nullMeasurableSet_lt aemeasurable_const (hF n).enorm)
  have hi (f : α → V) (hf : AEStronglyMeasurable f μ) :
      (∫⁻ x, I f x ∂μ) = (t : ℝ≥0∞)*distribution f t μ :=
    lintegral_indicator_const₀ (nullMeasurableSet_lt aemeasurable_const hf.enorm) _
  have hlower : ∀ᵐ x ∂μ, I G x ≤ atTop.liminf (fun n => I (F n) x) := by
    filter_upwards [hlim] with x hx
    by_cases ht : (t : ℝ≥0∞) < ‖G x‖ₑ
    · have he : ∀ᶠ n in atTop, (t : ℝ≥0∞) < ‖F n x‖ₑ :=
        (continuous_enorm.tendsto (G x) |>.comp hx).eventually (Ioi_mem_nhds ht)
      rw [show I G x = (t : ℝ≥0∞) from Set.indicator_of_mem
        (show x ∈ {z : α | (t : ℝ≥0∞) < ‖G z‖ₑ} from ht) _]
      apply le_liminf_of_le (by isBoundedDefault)
      exact he.mono fun n hn => by
        rw [show I (F n) x = (t : ℝ≥0∞) from Set.indicator_of_mem
          (show x ∈ {z : α | (t : ℝ≥0∞) < ‖F n z‖ₑ} from hn) _]
    · rw [show I G x = 0 from Set.indicator_of_notMem
        (show x ∉ {z : α | (t : ℝ≥0∞) < ‖G z‖ₑ} from ht) _]
      exact bot_le
  calc
    _ = ∫⁻ x, I G x ∂μ := (hi G hG).symm
    _ ≤ ∫⁻ x, atTop.liminf (fun n => I (F n) x) ∂μ := lintegral_mono_ae hlower
    _ ≤ atTop.liminf (fun n => ∫⁻ x, I (F n) x ∂μ) := lintegral_liminf_le' hm
    _ = _ := by simp only [hi _ (hF _)]

theorem wnorm_lim_le_liminf
    (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    wnorm G 1 μ ≤ atTop.liminf (fun n => wnorm (F n) 1 μ) := by
  simp only [wnorm,ENNReal.one_ne_top,ite_false,wnorm',ENNReal.toReal_one,inv_one,ENNReal.rpow_one]
  apply iSup_le
  intro t
  exact (weighted_distribution_le_liminf hF hlim t).trans
    (liminf_le_liminf (Eventually.of_forall fun n => le_iSup (fun s : ℝ≥0 => (s : ℝ≥0∞)*distribution (F n) s μ) t))

end
end YangMillsUniqueness.Spatial.WeakNormFatou
