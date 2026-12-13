import YangMillsUniqueness.Spatial.OrthogonalCoefficientAction

/-!
# Weak connection limits under strongly convergent orthogonal gauges

For a fixed coefficient test, orthogonal multiplication depends strongly
continuously on both gauge factors. The proved Hilbert adjoint identity
therefore transports a bounded weak coefficient limit through varying
gauges along its same filter. No strong coefficient convergence or
product-limit hypothesis is supplied.
-/

namespace YangMillsUniqueness.Spatial.OrthogonalCoefficientLimit

noncomputable section
open MeasureTheory Geometry Filter
open OrthogonalCoefficientAction
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {rank : ℕ}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem continuous_fixed (B : Lp (CoefficientFiber rank) 2 μ) :
    Continuous (fun z : Value (rank := rank) (μ := μ) × Value (rank := rank) (μ := μ) => action z.1 z.2 B) := by
  apply continuous_iff_seqContinuous.mpr
  intro z z₀ hz
  have hq : Tendsto (fun n => (z n).1.val) atTop (𝓝 z₀.1.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hz.fst_nhds
  have hr : Tendsto (fun n => (z n).2.val) atTop (𝓝 z₀.2.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hz.snd_nhds
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hqa⟩ := ((tendstoInMeasure_of_tendsto_Lp hq).comp hns).exists_seq_tendsto_ae
  obtain ⟨ks, hks, hra⟩ := ((tendstoInMeasure_of_tendsto_Lp hr).comp
    (hns.comp hms.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨ms ∘ ks, ?_⟩
  have hraw : Tendsto (fun n => eLpNorm
      ((fun x => GaugeForcing.action ((z (ns (ms (ks n)))).1.val x) ((z (ns (ms (ks n)))).2.val x) (B x))-
        fun x => GaugeForcing.action (z₀.1.val x) (z₀.2.val x) (B x)) 2 μ) atTop (𝓝 0) := by
    apply BoundedMultiplierLimit.tendsto_l2_of_dominated_ae (b := fun x => ‖B x‖)
      (fun n => (OrthogonalLpAction.memLp_action (Lp.aestronglyMeasurable (z (ns (ms (ks n)))).1.val)
        (Lp.aestronglyMeasurable (z (ns (ms (ks n)))).2.val) (z (ns (ms (ks n)))).1.property
          (z (ns (ms (ks n)))).2.property B).aestronglyMeasurable)
      (OrthogonalLpAction.memLp_action (Lp.aestronglyMeasurable z₀.1.val)
        (Lp.aestronglyMeasurable z₀.2.val) z₀.1.property z₀.2.property B) (Lp.memLp B).norm
    · intro n
      filter_upwards [(z (ns (ms (ks n)))).1.property, (z (ns (ms (ks n)))).2.property] with x hx hy
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        (GaugeForcing.norm_action _ _ (B x) hx hy).le
    · filter_upwards [hqa, hra] with x hx hy
      unfold GaugeForcing.action
      apply ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => MatrixFiber rank)).tendsto _).comp
      apply tendsto_pi_nhds.mpr
      intro i
      exact (((MatrixFiber.transposeL.continuous.tendsto (z₀.1.val x)).comp
        (hx.comp hks.tendsto_atTop)).mul_const (B x i)).mul hy
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  apply hraw.congr'
  apply Eventually.of_forall
  intro n
  apply eLpNorm_congr_ae
  filter_upwards [action_ae_field (z (ns (ms (ks n)))).1 (z (ns (ms (ks n)))).2 B,
    action_ae_field z₀.1 z₀.2 B] with x hx hy
  exact congrArg₂ (· - ·) hx.symm hy.symm

theorem tendsto_fixed {ι : Type*} {l : Filter ι}
    {Q R : ι → Value (rank := rank) (μ := μ)} {Q₀ R₀ : Value (rank := rank) (μ := μ)}
    (hQ : Tendsto Q l (𝓝 Q₀)) (hR : Tendsto R l (𝓝 R₀))
    (Z : Lp (CoefficientFiber rank) 2 μ) :
    Tendsto (fun i => action (Q i) (R i) Z) l (𝓝 (action Q₀ R₀ Z)) := by
  have hp : Tendsto (fun i => (Q i, R i)) l (𝓝 (Q₀, R₀)) := hQ.prodMk_nhds hR
  have hm := (continuous_fixed (rank := rank) (μ := μ) Z).tendsto (Q₀, R₀)
  simpa only [Function.comp_def] using hm.comp hp

theorem tendsto_action {ι : Type*} {l : Filter ι}
    {Q R : ι → Value (rank := rank) (μ := μ)} {Q₀ R₀ : Value (rank := rank) (μ := μ)}
    {B : ι → Lp (CoefficientFiber rank) 2 μ} {B₀ : Lp (CoefficientFiber rank) 2 μ}
    (hQ : Tendsto Q l (𝓝 Q₀)) (hR : Tendsto R l (𝓝 R₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun i => action (Q i) (R i) (B i)) l (𝓝 (action Q₀ R₀ B₀)) := by
  have he : Tendsto (fun i => action (Q i) (R i) (B i)-action (Q i) (R i) B₀) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have heq (i : ι) : ‖action (Q i) (R i) (B i)-action (Q i) (R i) B₀‖ = ‖B i-B₀‖ := by
      rw [← action_sub, norm_action]
    simpa only [heq, sub_self, norm_zero] using (hB.sub_const B₀).norm
  simpa only [sub_add_cancel, zero_add] using he.add (tendsto_fixed hQ hR B₀)

theorem continuous_action : Continuous
    (fun z : (Value (rank := rank) (μ := μ) × Value (rank := rank) (μ := μ)) × Lp (CoefficientFiber rank) 2 μ =>
      action z.1.1 z.1.2 z.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro z z₀ hz
  exact tendsto_action hz.fst_nhds.fst_nhds hz.fst_nhds.snd_nhds hz.snd_nhds

theorem weak_action {ι : Type*} {l : Filter ι}
    {Q R : ι → Value (rank := rank) (μ := μ)} {Q₀ R₀ : Value (rank := rank) (μ := μ)}
    {B : ι → Lp (CoefficientFiber rank) 2 μ} {B₀ : Lp (CoefficientFiber rank) 2 μ} {C : ℝ}
    (hQ : Tendsto Q l (𝓝 Q₀)) (hR : Tendsto R l (𝓝 R₀))
    (hb : ∀ᶠ i in l, ‖B i‖ ≤ C)
    (hw : ∀ Z : Lp (CoefficientFiber rank) 2 μ,
      Tendsto (fun i => inner ℝ (B i) Z) l (𝓝 (inner ℝ B₀ Z)))
    (Z : Lp (CoefficientFiber rank) 2 μ) :
    Tendsto (fun i => inner ℝ (action (Q i) (R i) (B i)) Z) l (𝓝 (inner ℝ (action Q₀ R₀ B₀) Z)) := by
  have hQT : Tendsto (fun i => transpose (Q i)) l (𝓝 (transpose Q₀)) :=
    ((continuous_transpose (rank := rank) (μ := μ)).tendsto Q₀).comp hQ
  have hRT : Tendsto (fun i => transpose (R i)) l (𝓝 (transpose R₀)) :=
    ((continuous_transpose (rank := rank) (μ := μ)).tendsto R₀).comp hR
  have htest : Tendsto (fun i => action (transpose (Q i)) (transpose (R i)) Z)
      l (𝓝 (action (transpose Q₀) (transpose R₀) Z)) := tendsto_fixed hQT hRT Z
  rw [inner_action Q₀ R₀ B₀ Z]
  have hlim : Tendsto (fun i : ι => inner ℝ (B i) (action (transpose (Q i)) (transpose (R i)) Z))
      l (𝓝 (inner ℝ B₀ (action (transpose Q₀) (transpose R₀) Z))) :=
    WeakStrongPairing.tendsto hb hw htest
  exact hlim.congr' (Eventually.of_forall (fun i : ι => (inner_action (Q i) (R i) (B i) Z).symm))

end
end YangMillsUniqueness.Spatial.OrthogonalCoefficientLimit
