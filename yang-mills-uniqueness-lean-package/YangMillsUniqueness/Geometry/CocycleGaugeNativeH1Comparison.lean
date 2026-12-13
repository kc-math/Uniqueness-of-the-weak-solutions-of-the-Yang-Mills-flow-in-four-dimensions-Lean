import YangMillsUniqueness.Geometry.CocycleGaugeIntrinsicCompletion

/-! Finite native matrix H1 Cauchy control implies the literal intrinsic
zero-form/reference-derivative Cauchy condition. The original gauge atlas
transport is not a hypothesis disguised as an identification. -/
namespace YangMillsUniqueness.Geometry.CocycleGaugeNativeH1Comparison
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "J" => Index G c
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "datum" => CocycleCanonicalFrames.frameData G c
local notation "μ" => RiemannianVolume.volume (M := M)
local notation "orthogonal" => CompactPrincipalReference.orthogonal_changes G datum
local notation "localGauge" => CocycleProperH1Gauge.localGauge G c
local notation "covariant" => CocycleGaugeReferenceDerivative.intrinsic G c


omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)] in
theorem reference_difference_norm_le (S R : CocycleProperH1Gauge.Space G c) (i : J) :
    ‖CocycleGaugeReferenceDerivative.native G c S i-CocycleGaugeReferenceDerivative.native G c R i‖≤
      ‖(localGauge S i).derivative-(localGauge R i).derivative‖+
        CocycleGaugeReferenceMultiplier.bound G c i*
          ‖(localGauge S i).value.val-(localGauge R i).value.val‖ := by
  have he : CocycleGaugeReferenceDerivative.native G c S i-
      CocycleGaugeReferenceDerivative.native G c R i=
      ((localGauge S i).derivative-(localGauge R i).derivative)+
        CocycleGaugeReferenceMultiplier.operator G c i
          ((localGauge S i).value.val-(localGauge R i).value.val) := by
    rw [CocycleGaugeReferenceMultiplier.native_eq,CocycleGaugeReferenceMultiplier.native_eq,map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add_right
    (CocycleGaugeReferenceMultiplier.norm_operator_le G c i _) _)

theorem reference_difference_sq_le (S R : CocycleProperH1Gauge.Space G c) :
    ‖covariant S-covariant R‖^2≤(CompactBundleIntrinsicL2Space.data orthogonal).upper*
      ∑ i : J,(‖(localGauge S i).derivative-(localGauge R i).derivative‖+
        CocycleGaugeReferenceMultiplier.bound G c i*
          ‖(localGauge S i).value.val-(localGauge R i).value.val‖)^2 := by
  let z := CocycleGaugeReferenceDerivative.atlas G c S-CocycleGaugeReferenceDerivative.atlas G c R
  have h := CoerciveHilbertRenorming.norm_to_le (CompactBundleIntrinsicL2Space.data orthogonal) z
  change ‖CompactBundleIntrinsicL2Space.equivalence orthogonal z‖≤
    Real.sqrt (CompactBundleIntrinsicL2Space.data orthogonal).upper*‖z‖ at h
  have he : CompactBundleIntrinsicL2Space.equivalence orthogonal z=covariant S-covariant R := by
    exact map_sub (CompactBundleIntrinsicL2Space.equivalence orthogonal) _ _
  rw [he] at h
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z))).mpr h
  rw [mul_pow,Real.sq_sqrt (CompactBundleIntrinsicL2Space.data orthogonal).upper_pos.le] at hsq
  have hz : ‖z‖^2=∑ i : J,
      ‖CocycleGaugeReferenceDerivative.native G c S i-CocycleGaugeReferenceDerivative.native G c R i‖^2 := by
    rw [BundleAtlasL2Space.norm_sq]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  rw [hz] at hsq
  refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (CompactBundleIntrinsicL2Space.data orthogonal).upper_pos.le)
  apply Finset.sum_le_sum
  intro i _
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _)
    (mul_nonneg (CocycleGaugeReferenceMultiplier.bound_nonneg G c i) (norm_nonneg _)))).mpr
      (reference_difference_norm_le G c S R i)

theorem pairEnergy_le_sum (S R : CocycleProperH1Gauge.Space G c) :
    CocycleGaugeIntrinsicCompletion.pairEnergy G c S R≤
      (∑ i : J,(patches i).densityUpper*‖(localGauge S i).value.val-(localGauge R i).value.val‖^2)+
      (CompactBundleIntrinsicL2Space.data orthogonal).upper*
        ∑ i : J,(‖(localGauge S i).derivative-(localGauge R i).derivative‖+
          CocycleGaugeReferenceMultiplier.bound G c i*
            ‖(localGauge S i).value.val-(localGauge R i).value.val‖)^2 :=
  add_le_add (CocycleGaugeIntrinsicCompletion.zero_energy_le_sum G c S R)
    (reference_difference_sq_le G c S R)

omit [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)] in
private theorem value_sum_tendsto (S : ℕ→CocycleProperH1Gauge.Space G c)
    (hV : ∀ i : J,CauchySeq (fun n=>(localGauge (S n) i).value.val)) :
    Tendsto (fun n : ℕ×ℕ=>∑ i : J,(patches i).densityUpper*
      ‖(localGauge (S n.1) i).value.val-(localGauge (S n.2) i).value.val‖^2) atTop (𝓝 0) := by
  have hv (i : J) : Tendsto (fun n : ℕ×ℕ=>
      ‖(localGauge (S n.1) i).value.val-(localGauge (S n.2) i).value.val‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.mp (hV i)
  have hh := tendsto_finsetSum Finset.univ (fun i (_ : i∈Finset.univ)=>
    ((hv i).pow 2).const_mul (patches i).densityUpper)
  simpa only [zero_pow (by decide : 2≠0),mul_zero,Finset.sum_const_zero] using hh

private theorem reference_sum_tendsto (S : ℕ→CocycleProperH1Gauge.Space G c)
    (hV : ∀ i : J,CauchySeq (fun n=>(localGauge (S n) i).value.val))
    (hD : ∀ i : J,CauchySeq (fun n=>(localGauge (S n) i).derivative)) :
    Tendsto (fun n : ℕ×ℕ=>(CompactBundleIntrinsicL2Space.data orthogonal).upper*
      ∑ i : J,(‖(localGauge (S n.1) i).derivative-(localGauge (S n.2) i).derivative‖+
        CocycleGaugeReferenceMultiplier.bound G c i*
          ‖(localGauge (S n.1) i).value.val-(localGauge (S n.2) i).value.val‖)^2) atTop (𝓝 0) := by
  have hv (i : J) : Tendsto (fun n : ℕ×ℕ=>
      ‖(localGauge (S n.1) i).value.val-(localGauge (S n.2) i).value.val‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.mp (hV i)
  have hd (i : J) : Tendsto (fun n : ℕ×ℕ=>
      ‖(localGauge (S n.1) i).derivative-(localGauge (S n.2) i).derivative‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.mp (hD i)
  have hh := (tendsto_finsetSum Finset.univ (fun i (_ : i∈Finset.univ)=>
    ((hd i).add ((hv i).const_mul (CocycleGaugeReferenceMultiplier.bound G c i))).pow 2)).const_mul
      (CompactBundleIntrinsicL2Space.data orthogonal).upper
  simpa only [mul_zero,add_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero] using hh

private theorem pairEnergy_nonneg (S R : CocycleProperH1Gauge.Space G c) :
    0≤CocycleGaugeIntrinsicCompletion.pairEnergy G c S R :=
  add_nonneg (CocycleGaugeIntrinsicCompletion.zero_energy_nonneg G c S R) (sq_nonneg _)

theorem pairEnergy_diagonal_tendsto (S : ℕ→CocycleProperH1Gauge.Space G c)
    (hV : ∀ i : J,CauchySeq (fun n=>(localGauge (S n) i).value.val))
    (hD : ∀ i : J,CauchySeq (fun n=>(localGauge (S n) i).derivative)) :
    Tendsto (fun n : ℕ×ℕ=>CocycleGaugeIntrinsicCompletion.pairEnergy G c (S n.1) (S n.2))
      atTop (𝓝 0) := by
  apply squeeze_zero (fun (n : ℕ×ℕ)=>pairEnergy_nonneg G c (S n.1) (S n.2))
    (fun (n : ℕ×ℕ)=>pairEnergy_le_sum G c (S n.1) (S n.2))
  simpa only [add_zero] using (value_sum_tendsto G c S hV).add (reference_sum_tendsto G c S hV hD)

theorem of_native_cauchy (S : ℕ→CocycleProperH1Gauge.Space G c)
    (hV : ∀ i : J,CauchySeq (fun n=>(localGauge (S n) i).value.val))
    (hD : ∀ i : J,CauchySeq (fun n=>(localGauge (S n) i).derivative)) :
    CocycleGaugeIntrinsicCompletion.IntrinsicCauchy G c S := by
  have hp := pairEnergy_diagonal_tendsto G c S hV hD
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.eventually (gt_mem_nhds hε))
  refine ⟨max N.1 N.2,fun m hm n hn=>hN (m,n) ?_⟩
  exact ⟨(le_max_left _ _).trans hm,(le_max_right _ _).trans hn⟩

theorem iff_native_cauchy (S : ℕ→CocycleProperH1Gauge.Space G c) :
    CocycleGaugeIntrinsicCompletion.IntrinsicCauchy G c S ↔
      (∀ i : J,CauchySeq (fun n=>(localGauge (S n) i).value.val)) ∧
      (∀ i : J,CauchySeq (fun n=>(localGauge (S n) i).derivative)) :=
  ⟨fun h=>⟨CocycleGaugeIntrinsicCompletion.native_values_cauchy G c S h,
    CocycleGaugeIntrinsicCompletion.native_gradients_cauchy G c S h⟩,
    fun h=>of_native_cauchy G c S h.1 h.2⟩

end
end YangMillsUniqueness.Geometry.CocycleGaugeNativeH1Comparison
