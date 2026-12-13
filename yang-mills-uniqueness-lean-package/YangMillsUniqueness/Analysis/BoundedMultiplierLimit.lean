import Mathlib.MeasureTheory.Function.UnifTight
import Mathlib.Topology.UniformSpace.HeineCantor
import YangMillsUniqueness.Geometry.MatrixFiber

/-!
# Strong L2 limits under bounded matrix multiplication

The fields here are actual measurable functions and the convergence is that
of the actual L2 seminorm. No product convergence is assumed. Bounded gauge
factors converging in measure act strongly on a fixed L2 field; the field
may also vary strongly in L2. The last specialization uses genuine
Frobenius matrices and their transpose. The corresponding actual L2
multiplication map is continuous, so convergence uniform over a compact
time interval follows from uniform L2 convergence of the three factors
and continuity of the limiting paths.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace YangMillsUniqueness.BoundedMultiplierLimit

noncomputable section

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}

section Domination

variable [NormedAddCommGroup E]

/-- Domination by one L2 function supplies uniform integrability and tightness,
so almost-everywhere convergence is genuine strong L2 convergence. -/
theorem tendsto_l2_of_dominated_ae
    {f : ℕ → X → E} {g : X → E} {b : X → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : MemLp g 2 μ)
    (hb : MemLp b 2 μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ ‖b x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0) := by
  have hind (n : ℕ) (s : Set X) (hs : MeasurableSet s) :
      eLpNorm (s.indicator (f n)) 2 μ ≤ eLpNorm (s.indicator b) 2 μ := by
    apply eLpNorm_mono_ae ((hf n).indicator hs)
    filter_upwards [hbound n] with x hx
    by_cases hxs : x ∈ s
    · simpa only [Set.indicator_of_mem hxs] using hx
    · simp only [Set.indicator_of_notMem hxs, norm_zero, le_refl]
  have hui : UnifIntegrable f 2 μ := by
    apply unifIntegrable_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hδb⟩ :=
      (unifIntegrable_iff.mp (unifIntegrable_const (ι := ℕ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hb)) ε hε
    refine ⟨δ, hδ, fun n s hμs => ?_⟩
    exact (eLpNorm_mono_ae (hf n).restrict ((hbound n).filter_mono ae_restrict_le)).trans (hδb n s hμs)
  have hut : UnifTight f 2 μ := by
    intro ε hε
    obtain ⟨s, hs, hμs, hsb⟩ :=
      (unifTight_const (ι := ℕ) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hb).exists_measurableSet_indicator hε.ne'
    exact ⟨s, hμs.ne, fun n => (hind n sᶜ hs.compl).trans (hsb n)⟩
  exact tendsto_Lp_of_tendsto_ae (by norm_num) (by norm_num) hf hg hui hut hlim

end Domination

section Products

variable [NormedRing E]

theorem norm_sandwich_le {q r : E} (v : E) {K : ℝ}
    (hK : 0 ≤ K) (hq : ‖q‖ ≤ K) (hr : ‖r‖ ≤ K) :
    ‖q * v * r‖ ≤ K ^ 2 * ‖v‖ := by
  calc
    ‖q * v * r‖ ≤ (‖q‖ * ‖v‖) * ‖r‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (K * ‖v‖) * K := by gcongr
    _ = K ^ 2 * ‖v‖ := by ring

/-- Bounded measurable multipliers preserve actual L2 membership. -/
theorem memLp_sandwich {q r f : X → E} {K : ℝ} (hK : 0 ≤ K)
    (hq : AEStronglyMeasurable q μ) (hr : AEStronglyMeasurable r μ)
    (hf : MemLp f 2 μ) (hqb : ∀ᵐ x ∂μ, ‖q x‖ ≤ K)
    (hrb : ∀ᵐ x ∂μ, ‖r x‖ ≤ K) :
    MemLp (fun x => q x * f x * r x) 2 μ := by
  have hm := (hq.mul hf.aestronglyMeasurable).mul hr
  have hb : MemLp (fun x => K ^ 2 * ‖f x‖) 2 μ := hf.norm.const_mul _
  apply hb.mono' hm
  filter_upwards [hqb, hrb] with x hx hy
  exact norm_sandwich_le (f x) hK hx hy

/-- A fixed L2 field multiplied on both sides by bounded factors converging
in measure converges strongly in L2, with no finite-measure assumption. -/
theorem tendsto_l2_sandwich_fixed_of_inMeasure
    {q r : ℕ → X → E} {q₀ r₀ f : X → E} {K : ℝ} (hK : 0 ≤ K)
    (hq : ∀ n, AEStronglyMeasurable (q n) μ)
    (hr : ∀ n, AEStronglyMeasurable (r n) μ)
    (hq₀ : AEStronglyMeasurable q₀ μ) (hr₀ : AEStronglyMeasurable r₀ μ)
    (hf : MemLp f 2 μ)
    (hqb : ∀ n, ∀ᵐ x ∂μ, ‖q n x‖ ≤ K)
    (hrb : ∀ n, ∀ᵐ x ∂μ, ‖r n x‖ ≤ K)
    (hq₀b : ∀ᵐ x ∂μ, ‖q₀ x‖ ≤ K) (hr₀b : ∀ᵐ x ∂μ, ‖r₀ x‖ ≤ K)
    (hqlim : TendstoInMeasure μ q atTop q₀)
    (hrlim : TendstoInMeasure μ r atTop r₀) :
    Tendsto (fun n => eLpNorm
      (fun x => q n x * f x * r n x - q₀ x * f x * r₀ x) 2 μ) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hqa⟩ := (hqlim.comp hns).exists_seq_tendsto_ae
  obtain ⟨ks, hks, hra⟩ := (hrlim.comp (hns.comp hms.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨ms ∘ ks, ?_⟩
  apply tendsto_l2_of_dominated_ae
    (b := fun x => K ^ 2 * ‖f x‖)
    (fun n => ((hq _).mul hf.aestronglyMeasurable).mul (hr _))
    (memLp_sandwich hK hq₀ hr₀ hf hq₀b hr₀b) (hf.norm.const_mul _)
  · intro n
    filter_upwards [hqb (ns (ms (ks n))), hrb (ns (ms (ks n)))] with x hx hy
    simpa only [Pi.mul_apply,Function.comp_apply,Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg K) (norm_nonneg _))]
      using norm_sandwich_le (f x) hK hx hy
  · filter_upwards [hqa, hra] with x hqx hrx
    exact ((hqx.comp hks.tendsto_atTop).mul tendsto_const_nhds).mul hrx

/-- The middle field may also vary strongly in L2. The multiplier factors
need only converge in measure and have a common essential bound. -/
theorem tendsto_l2_sandwich_of_inMeasure
    {q r f : ℕ → X → E} {q₀ r₀ f₀ : X → E} {K : ℝ} (hK : 0 ≤ K)
    (hq : ∀ n, AEStronglyMeasurable (q n) μ)
    (hr : ∀ n, AEStronglyMeasurable (r n) μ)
    (hq₀ : AEStronglyMeasurable q₀ μ) (hr₀ : AEStronglyMeasurable r₀ μ)
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hqb : ∀ n, ∀ᵐ x ∂μ, ‖q n x‖ ≤ K)
    (hrb : ∀ n, ∀ᵐ x ∂μ, ‖r n x‖ ≤ K)
    (hq₀b : ∀ᵐ x ∂μ, ‖q₀ x‖ ≤ K) (hr₀b : ∀ᵐ x ∂μ, ‖r₀ x‖ ≤ K)
    (hqlim : TendstoInMeasure μ q atTop q₀)
    (hrlim : TendstoInMeasure μ r atTop r₀)
    (hflim : Tendsto (fun n => eLpNorm (f n - f₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => q n x * f n x * r n x - q₀ x * f₀ x * r₀ x) 2 μ)
      atTop (𝓝 0) := by
  have hfixed := tendsto_l2_sandwich_fixed_of_inMeasure hK hq hr hq₀ hr₀ hf₀
    hqb hrb hq₀b hr₀b hqlim hrlim
  have hfield : Tendsto (fun n => eLpNorm
      (fun x => q n x * f n x * r n x - q n x * f₀ x * r n x) 2 μ)
      atTop (𝓝 0) := by
    have hmajor : Tendsto (fun n => ENNReal.ofReal (K ^ 2) *
        eLpNorm (f n - f₀) 2 μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (ENNReal.Tendsto.const_mul hflim (Or.inr ENNReal.ofReal_ne_top))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
      (fun _ => zero_le)
    intro n
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((((hq n).mul (hf n).aestronglyMeasurable).mul (hr n)).sub
        (((hq n).mul hf₀.aestronglyMeasurable).mul (hr n))) (p := 2)
    filter_upwards [hqb n, hrb n] with x hx hy
    simpa only [mul_sub, sub_mul, Pi.sub_apply, Pi.mul_apply] using
      norm_sandwich_le (f n x - f₀ x) hK hx hy
  have hsum := hfield.add hfixed
  simp only [add_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le)
  intro n
  dsimp only
  have heq : (fun x => q n x * f n x * r n x - q₀ x * f₀ x * r₀ x) =
      (fun x => q n x * f n x * r n x - q n x * f₀ x * r n x) +
        (fun x => q n x * f₀ x * r n x - q₀ x * f₀ x * r₀ x) := by
    funext x
    simp only [Pi.add_apply,sub_add_sub_cancel]
  rw [heq]
  exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- In particular actual L2 convergence of the bounded factors suffices. -/
theorem tendsto_l2_sandwich
    {q r f : ℕ → X → E} {q₀ r₀ f₀ : X → E} {K : ℝ} (hK : 0 ≤ K)
    (hq : ∀ n, AEStronglyMeasurable (q n) μ)
    (hr : ∀ n, AEStronglyMeasurable (r n) μ)
    (hq₀ : AEStronglyMeasurable q₀ μ) (hr₀ : AEStronglyMeasurable r₀ μ)
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hqb : ∀ n, ∀ᵐ x ∂μ, ‖q n x‖ ≤ K)
    (hrb : ∀ n, ∀ᵐ x ∂μ, ‖r n x‖ ≤ K)
    (hq₀b : ∀ᵐ x ∂μ, ‖q₀ x‖ ≤ K) (hr₀b : ∀ᵐ x ∂μ, ‖r₀ x‖ ≤ K)
    (hqlim : Tendsto (fun n => eLpNorm (q n - q₀) 2 μ) atTop (𝓝 0))
    (hrlim : Tendsto (fun n => eLpNorm (r n - r₀) 2 μ) atTop (𝓝 0))
    (hflim : Tendsto (fun n => eLpNorm (f n - f₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => q n x * f n x * r n x - q₀ x * f₀ x * r₀ x) 2 μ)
      atTop (𝓝 0) :=
  tendsto_l2_sandwich_of_inMeasure hK hq hr hq₀ hr₀ hf hf₀ hqb hrb hq₀b hr₀b
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hqlim)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hrlim) hflim

end Products

section LpProducts

variable [NormedRing E]

/-- An actual L2 field with an essential pointwise matrix-norm bound. -/
abbrev BoundedL2 (K : ℝ) := {q : Lp E 2 μ // ∀ᵐ x ∂μ, ‖q x‖ ≤ K}

/-- Two bounded factors and the L2 field between them. -/
abbrev SandwichData (K : ℝ) :=
  BoundedL2 (μ := μ) (E := E) K × Lp E 2 μ × BoundedL2 (μ := μ) (E := E) K

/-- The actual L2 class of the pointwise product. -/
def sandwichL2 {K : ℝ} (hK : 0 ≤ K) (z : SandwichData (μ := μ) (E := E) K) :
    Lp E 2 μ :=
  (memLp_sandwich hK (Lp.aestronglyMeasurable z.1.val)
    (Lp.aestronglyMeasurable z.2.2.val) (Lp.memLp z.2.1) z.1.property z.2.2.property).toLp
      (fun x => z.1.val x * z.2.1 x * z.2.2.val x)

/-- The quotient-space multiplication is represented by the pointwise
matrix product almost everywhere. -/
theorem sandwichL2_coeFn {K : ℝ} (hK : 0 ≤ K)
    (z : SandwichData (μ := μ) (E := E) K) :
    sandwichL2 hK z =ᵐ[μ] (fun x => z.1.val x * z.2.1 x * z.2.2.val x) :=
  MemLp.coeFn_toLp _

/-- The bounded multiplication map is jointly continuous in the actual
L2 topologies, including in the unbounded middle field. -/
theorem continuous_sandwichL2 {K : ℝ} (hK : 0 ≤ K) :
    Continuous (sandwichL2 (μ := μ) (E := E) hK) := by
  apply continuous_iff_seqContinuous.mpr
  intro z z₀ hz
  have hq : Tendsto (fun n => (z n).1.val) atTop (𝓝 z₀.1.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hz.fst_nhds
  have hr : Tendsto (fun n => (z n).2.2.val) atTop (𝓝 z₀.2.2.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hz.snd_nhds.snd_nhds
  have hraw := tendsto_l2_sandwich hK
    (fun n => Lp.aestronglyMeasurable (z n).1.val)
    (fun n => Lp.aestronglyMeasurable (z n).2.2.val)
    (Lp.aestronglyMeasurable z₀.1.val) (Lp.aestronglyMeasurable z₀.2.2.val)
    (fun n => Lp.memLp (z n).2.1) (Lp.memLp z₀.2.1)
    (fun n => (z n).1.property) (fun n => (z n).2.2.property)
    z₀.1.property z₀.2.2.property
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hq)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hr)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hz.snd_nhds.fst_nhds)
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n x => (z n).1.val x * (z n).2.1 x * (z n).2.2.val x)
    (fun n => memLp_sandwich hK (Lp.aestronglyMeasurable (z n).1.val)
      (Lp.aestronglyMeasurable (z n).2.2.val) (Lp.memLp (z n).2.1)
      (z n).1.property (z n).2.2.property)
    (fun x => z₀.1.val x * z₀.2.1 x * z₀.2.2.val x)
    (memLp_sandwich hK (Lp.aestronglyMeasurable z₀.1.val)
      (Lp.aestronglyMeasurable z₀.2.2.val) (Lp.memLp z₀.2.1)
      z₀.1.property z₀.2.2.property)).mpr hraw

/-- Uniform strong L2 convergence passes through multiplication when the
limiting triples have compact range. Approximating paths need not be continuous. -/
theorem tendstoUniformly_sandwichL2_of_compact_range
    {T : Type*} {K : ℝ} (hK : 0 ≤ K)
    {z : ℕ → T → SandwichData (μ := μ) (E := E) K}
    {z₀ : T → SandwichData (μ := μ) (E := E) K}
    (hcompact : IsCompact (Set.range z₀)) (hz : TendstoUniformly z z₀ atTop) :
    TendstoUniformly (fun n t => sandwichL2 hK (z n t))
      (fun t => sandwichL2 hK (z₀ t)) atTop := by
  intro u hu
  have hv := hcompact.uniformContinuousAt_of_continuousAt (sandwichL2 hK)
    (fun _ _ => (continuous_sandwichL2 hK).continuousAt) hu
  filter_upwards [hz _ hv] with n hn
  exact fun t => hn t (Set.mem_range_self t)

/-- For a compact time interval (or any compact parameter space), continuous
limiting L2 fields have the required compact range automatically. -/
theorem tendstoUniformly_sandwichL2
    {T : Type*} [TopologicalSpace T] [CompactSpace T] {K : ℝ} (hK : 0 ≤ K)
    {q r : ℕ → T → BoundedL2 (μ := μ) (E := E) K} {f : ℕ → T → Lp E 2 μ}
    {q₀ r₀ : T → BoundedL2 (μ := μ) (E := E) K} {f₀ : T → Lp E 2 μ}
    (hq₀ : Continuous q₀) (hr₀ : Continuous r₀) (hf₀ : Continuous f₀)
    (hq : TendstoUniformly q q₀ atTop) (hr : TendstoUniformly r r₀ atTop)
    (hf : TendstoUniformly f f₀ atTop) :
    TendstoUniformly (fun n t => sandwichL2 hK (q n t, f n t, r n t))
      (fun t => sandwichL2 hK (q₀ t, f₀ t, r₀ t)) atTop := by
  apply tendstoUniformly_sandwichL2_of_compact_range hK
    (isCompact_range (hq₀.prodMk (hf₀.prodMk hr₀)))
  intro u hu
  have hdiag : Tendsto (fun n : ℕ => (n, n, n)) atTop (atTop ×ˢ atTop ×ˢ atTop) :=
    tendsto_id.prodMk (tendsto_id.prodMk tendsto_id)
  exact hdiag.eventually ((hq.prodMk (hf.prodMk hr)) u hu)

end LpProducts

section Matrices

open Geometry MatrixFiber

variable {rank : ℕ}

/-- Actual Frobenius-matrix products `Q_nᵀ F_n R_n` converge strongly in L2.
Orthogonal gauges are an application because they have a fixed Frobenius
bound. Group membership and spatial derivative identities are not assumed
or inferred by this multiplication theorem. -/
theorem tendsto_l2_transpose_sandwich
    {Q R F : ℕ → X → MatrixFiber rank} {Q₀ R₀ F₀ : X → MatrixFiber rank}
    {K : ℝ} (hK : 0 ≤ K)
    (hQ : ∀ n, AEStronglyMeasurable (Q n) μ)
    (hR : ∀ n, AEStronglyMeasurable (R n) μ)
    (hQ₀ : AEStronglyMeasurable Q₀ μ) (hR₀ : AEStronglyMeasurable R₀ μ)
    (hF : ∀ n, MemLp (F n) 2 μ) (hF₀ : MemLp F₀ 2 μ)
    (hQb : ∀ n, ∀ᵐ x ∂μ, ‖Q n x‖ ≤ K)
    (hRb : ∀ n, ∀ᵐ x ∂μ, ‖R n x‖ ≤ K)
    (hQ₀b : ∀ᵐ x ∂μ, ‖Q₀ x‖ ≤ K) (hR₀b : ∀ᵐ x ∂μ, ‖R₀ x‖ ≤ K)
    (hQlim : Tendsto (fun n => eLpNorm (Q n - Q₀) 2 μ) atTop (𝓝 0))
    (hRlim : Tendsto (fun n => eLpNorm (R n - R₀) 2 μ) atTop (𝓝 0))
    (hFlim : Tendsto (fun n => eLpNorm (F n - F₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => transpose (Q n x) * F n x * R n x - transpose (Q₀ x) * F₀ x * R₀ x)
      2 μ) atTop (𝓝 0) := by
  have htm (n : ℕ) : AEStronglyMeasurable (fun x => transpose (Q n x)) μ :=
    transposeL.continuous.comp_aestronglyMeasurable (hQ n)
  have htm₀ : AEStronglyMeasurable (fun x => transpose (Q₀ x)) μ :=
    transposeL.continuous.comp_aestronglyMeasurable hQ₀
  have heq (n : ℕ) : eLpNorm
      ((fun x => transpose (Q n x)) - (fun x => transpose (Q₀ x))) 2 μ =
      eLpNorm (Q n - Q₀) 2 μ := by
    apply eLpNorm_congr_norm_ae ((htm n).sub htm₀) ((hQ n).sub hQ₀)
    exact Filter.Eventually.of_forall (fun x => by
      change ‖transposeL (Q n x) - transposeL (Q₀ x)‖ = ‖Q n x - Q₀ x‖
      rw [← map_sub, transposeL_apply, norm_transpose])
  have htlim : Tendsto (fun n => eLpNorm
      ((fun x => transpose (Q n x)) - (fun x => transpose (Q₀ x))) 2 μ)
      atTop (𝓝 0) := by
    simpa only [heq] using hQlim
  exact tendsto_l2_sandwich hK htm hR htm₀ hR₀ hF hF₀
    (by simpa only [norm_transpose] using hQb) hRb
    (by simpa only [norm_transpose] using hQ₀b) hR₀b htlim hRlim hFlim

end Matrices

end

end YangMillsUniqueness.BoundedMultiplierLimit
