import YangMillsUniqueness.Geometry.CocycleZeroFormL2Localization
import YangMillsUniqueness.Geometry.CocycleGaugeIntrinsicCompletion

/-! Identification of the constructed intrinsic H1 gauge limit with a
GIVEN measurable intrinsic-L2 section. The target has no assumed H1 or
proper-group class. Its native convergence is derived from the literal
global L2 difference energy. -/
namespace YangMillsUniqueness.Geometry.CocycleGaugeIntrinsicLimitIdentification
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
local notation "μ" => RiemannianVolume.volume (M := M)
local notation "orthogonal" => CompactPrincipalReference.orthogonal_changes G (CocycleCanonicalFrames.frameData G c)
local notation "Total" => TotalSpace (MatrixFiber rank) AmbientFiber
local notation "localGauge" => CocycleProperH1Gauge.localGauge G c

variable [MeasurableSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c))]
  [BorelSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c))]
  (B : ∀ x : M,CocycleCanonicalFrames.Ambient G c x)
  (hm : AEMeasurable (fun x=>(⟨x,B x⟩ : TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c)))
    (RiemannianVolume.volume (M := M)))
  (hi : Integrable (CocycleZeroFormL2Localization.density G c B) (RiemannianVolume.volume (M := M)))
local notation "bNative" => CocycleZeroFormL2Localization.native G c B hm hi

def relativeNative (S : CocycleProperH1Gauge.Space G c) (i : J) :
    Lp (MatrixFiber rank) 2 (domainMeasure (patches i).U) := (localGauge S i).value.val-bNative i

def relativeDensity (S : CocycleProperH1Gauge.Space G c) (x : M) : ℝ :=
  CompactReferenceMetric.form (rank := rank) x
    (CocycleProperH1Gauge.representative G c S x-B x) (CocycleProperH1Gauge.representative G c S x-B x)

def relativeEnergy (S : CocycleProperH1Gauge.Space G c) : ℝ := ∫ x,relativeDensity G c B S x ∂μ

omit [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [MeasurableSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c))]
  [BorelSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c))] in
theorem relativeDensity_nonneg (S : CocycleProperH1Gauge.Space G c) (x : M) :
    0≤relativeDensity G c B S x := BundleFrameMetric.nonneg _ _ _ _

omit [T2Space M] in
theorem relativeDensity_native_ae (S : CocycleProperH1Gauge.Space G c) (i : J) :
    ∀ᵐ y ∂domainMeasure (patches i).U,
      relativeDensity G c B S ((chartAt Domain (centers i)).symm y)=‖relativeNative G c B hm hi S i y‖^2 := by
  filter_upwards [CocycleProperH1Gauge.localGauge_value_ae G c S i,
    CocycleZeroFormL2Localization.native_ae G c B hm hi i,
    Lp.coeFn_sub (localGauge S i).value.val (bNative i),
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hS hB hd hy
  unfold relativeDensity
  rw [CompactReferenceMetric.form_in_frame orthogonal i (CompactBundleCover.frame_domain i hy),
    map_sub,real_inner_self_eq_norm_sq]
  change (localGauge S i).value.val y=(frames i).continuousLinearMapAt ℝ
    ((chartAt Domain (centers i)).symm y) (CocycleProperH1Gauge.representative G c S _) at hS
  change bNative i y=(frames i).continuousLinearMapAt ℝ
    ((chartAt Domain (centers i)).symm y) (B _) at hB
  change relativeNative G c B hm hi S i y=(localGauge S i).value.val y-bNative i y at hd
  rw [←hS,←hB,hd]

omit [T2Space M] in
theorem coordinate_integrable (S : CocycleProperH1Gauge.Space G c) (i : J) :
    Integrable (fun y=>‖relativeNative G c B hm hi S i y‖^2)
      (RiemannianChartVolume.coordinateMeasure (centers i) (patches i).U) := by
  rw [RiemannianChartVolume.coordinateMeasure]
  apply (integrable_withDensity_iff_integrable_smul'
    (RiemannianChartVolume.density_measurable (centers i)).ennreal_ofReal
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mpr
  simpa only [ENNReal.toReal_ofReal (RiemannianChartVolume.density_nonneg (centers i) _),smul_eq_mul] using
    (CocycleZeroFormL2Localization.weighted_bounds G c i (relativeNative G c B hm hi S i)).1

omit [T2Space M] in
theorem patch_integral (S : CocycleProperH1Gauge.Space G c) (i : J) :
    IntegrableOn (relativeDensity G c B S) (patches i).region μ ∧
      (∫ x in (patches i).region,relativeDensity G c B S x ∂μ)=
        ∫ y,RiemannianChartVolume.density (centers i) y*‖relativeNative G c B hm hi S i y‖^2
          ∂domainMeasure (patches i).U := by
  have h := RiemannianPatchIntegral.realization (patches i) (relativeDensity G c B S)
    (fun y=>‖relativeNative G c B hm hi S i y‖^2) (coordinate_integrable G c B hm hi S i)
    (relativeDensity_native_ae G c B hm hi S i)
  exact ⟨h.1,h.2.trans (RiemannianChartVolume.coordinate_integral (centers i) (patches i).U _)⟩

include hm hi in
omit [T2Space M] in
theorem relative_integrable (S : CocycleProperH1Gauge.Space G c) : Integrable (relativeDensity G c B S) μ :=
  FiniteCoverIntegral.integrable μ (fun i : J=>(patches i).region) CompactBundleCover.covers
    (relativeDensity G c B S) (fun i=>(patch_integral G c B hm hi S i).1)

omit [T2Space M] in
theorem relative_norm_sq_le (S : CocycleProperH1Gauge.Space G c) (i : J) :
    ‖relativeNative G c B hm hi S i‖^2≤((patches i).densityLower)⁻¹*relativeEnergy G c B S := by
  have h := (CocycleZeroFormL2Localization.weighted_bounds G c i (relativeNative G c B hm hi S i)).2.1
  rw [←(patch_integral G c B hm hi S i).2] at h
  exact (le_inv_mul_iff₀ (patches i).densityLower_pos).mpr (h.trans
    (setIntegral_le_integral (relative_integrable G c B hm hi S)
      (Eventually.of_forall (relativeDensity_nonneg G c B S))))

omit [T2Space M] in
theorem native_tendsto (S : ℕ→CocycleProperH1Gauge.Space G c)
    (hL2 : Tendsto (fun n=>relativeEnergy G c B (S n)) atTop (𝓝 0)) (i : J) :
    Tendsto (fun n=>(localGauge (S n) i).value.val) atTop (𝓝 (bNative i)) := by
  have hs : Tendsto (fun n=>‖relativeNative G c B hm hi (S n) i‖^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>sq_nonneg _) (fun n=>relative_norm_sq_le G c B hm hi (S n) i)
    simpa only [mul_zero] using hL2.const_mul ((patches i).densityLower)⁻¹
  have hn : Tendsto (fun n=>‖relativeNative G c B hm hi (S n) i‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

omit [T2Space M] in
theorem representative_eq_of_native (R : CocycleProperH1Gauge.Space G c)
    (hR : ∀ i : J,(localGauge R i).value.val=bNative i) :
    ∀ᵐ x ∂μ,CocycleProperH1Gauge.representative G c R x=B x := by
  have hp (i : J) : ∀ᵐ x ∂(μ).restrict (patches i).region,
      CocycleProperH1Gauge.representative G c R x=B x := by
    apply (RiemannianPatchAE.ae_iff (patches i)).mpr
    filter_upwards [CocycleProperH1Gauge.localGauge_value_ae G c R i,
      CocycleZeroFormL2Localization.native_ae G c B hm hi i,
      ae_restrict_mem (patches i).open_patch.measurableSet] with y hR' hB hy
    have hv := congrArg (fun q : Lp (MatrixFiber rank) 2 (domainMeasure (patches i).U)=>q y) (hR i)
    change (localGauge R i).value.val y=(frames i).continuousLinearMapAt ℝ
      ((chartAt Domain (centers i)).symm y) (CocycleProperH1Gauge.representative G c R _) at hR'
    change bNative i y=(frames i).continuousLinearMapAt ℝ ((chartAt Domain (centers i)).symm y) (B _) at hB
    have he := congrArg ((frames i).symmL ℝ ((chartAt Domain (centers i)).symm y))
      (hR'.symm.trans (hv.trans hB))
    simpa only [(frames i).symmL_continuousLinearMapAt (CompactBundleCover.frame_domain i hy)] using he
  have hp' (i : J) : ∀ᵐ x ∂μ,x∈(patches i).region→CocycleProperH1Gauge.representative G c R x=B x :=
    (ae_restrict_iff' (patches i).region_open.measurableSet).mp (hp i)
  filter_upwards [ae_all_iff.mpr hp'] with x hx
  obtain ⟨i,hi'⟩ := CompactBundleCover.covers (rank := rank) (E := AmbientFiber) x
  exact hx i hi'

include hm hi in
/-- A genuine intrinsic-L2 target section is identified with the H1
completion limit, without presupposing target H1 or properness. -/
theorem exists_representing_limit (S : ℕ→CocycleProperH1Gauge.Space G c)
    (hC : CocycleGaugeIntrinsicCompletion.IntrinsicCauchy G c S)
    (hL2 : Tendsto (fun n=>relativeEnergy G c B (S n)) atTop (𝓝 0)) :
    ∃ R : CocycleProperH1Gauge.Space G c,
      (∀ᵐ x ∂μ,CocycleProperH1Gauge.representative G c R x=B x) ∧
      Tendsto (fun n=>CocycleGaugeIntrinsicCompletion.pairEnergy G c (S n) R) atTop (𝓝 0) := by
  obtain ⟨R,hE,hR⟩ := CocycleGaugeIntrinsicCompletion.complete G c S hC
  exact ⟨R,representative_eq_of_native G c B hm hi R (fun i=>
    tendsto_nhds_unique (hR i).1 (native_tendsto G c B hm hi S hL2 i)),hE⟩

include hm hi in
theorem target_hasLocalH1 (S : ℕ→CocycleProperH1Gauge.Space G c)
    (hC : CocycleGaugeIntrinsicCompletion.IntrinsicCauchy G c S)
    (hL2 : Tendsto (fun n=>relativeEnergy G c B (S n)) atTop (𝓝 0)) :
    CocycleProperH1Gauge.HasLocalH1 G c B := by
  obtain ⟨R,hR,_⟩ := exists_representing_limit G c B hm hi S hC hL2
  exact CocycleProperH1Gauge.hasLocalH1_congr G c hR R.property

end
end YangMillsUniqueness.Geometry.CocycleGaugeIntrinsicLimitIdentification
