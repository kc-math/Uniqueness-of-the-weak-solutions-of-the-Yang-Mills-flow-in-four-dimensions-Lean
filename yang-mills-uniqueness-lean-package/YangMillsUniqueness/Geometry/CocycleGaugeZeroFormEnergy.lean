import YangMillsUniqueness.Geometry.CocycleGaugeReferenceDerivative
import YangMillsUniqueness.Geometry.RiemannianPatchIntegral
import YangMillsUniqueness.Geometry.FiniteCoverIntegral

/-! The genuine intrinsic scalar L2 energy of differences of the SAME
global proper gauge zero-forms controls their actual canonical native
values. No measurability of an arbitrary default frame selector is used. -/
namespace YangMillsUniqueness.Geometry.CocycleGaugeZeroFormEnergy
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
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "J" => Index G c
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "μ" => RiemannianVolume.volume (M := M)
local notation "orthogonal" => CompactPrincipalReference.orthogonal_changes G (CocycleCanonicalFrames.frameData G c)
local notation "localGauge" => CocycleProperH1Gauge.localGauge G c

def native (S R : CocycleProperH1Gauge.Space G c) (i : J) :
    Lp (MatrixFiber rank) 2 (domainMeasure (patches i).U) :=
  (localGauge S i).value.val-(localGauge R i).value.val

def density (S R : CocycleProperH1Gauge.Space G c) (x : M) : ℝ :=
  CompactReferenceMetric.form (rank := rank) x
    (CocycleProperH1Gauge.representative G c S x-CocycleProperH1Gauge.representative G c R x)
    (CocycleProperH1Gauge.representative G c S x-CocycleProperH1Gauge.representative G c R x)

def energy (S R : CocycleProperH1Gauge.Space G c) : ℝ := ∫ x,density G c S R x ∂μ

omit [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)] in
theorem density_nonneg (S R : CocycleProperH1Gauge.Space G c) (x : M) :
    0≤density G c S R x := BundleFrameMetric.nonneg _ _ _ _

omit [T2Space M] in
theorem density_native_ae (S R : CocycleProperH1Gauge.Space G c) (i : J) :
    ∀ᵐ y ∂domainMeasure (patches i).U,
      density G c S R ((chartAt Domain (centers i)).symm y)=‖native G c S R i y‖^2 := by
  filter_upwards [CocycleProperH1Gauge.localGauge_value_ae G c S i,
    CocycleProperH1Gauge.localGauge_value_ae G c R i,
    Lp.coeFn_sub (localGauge S i).value.val (localGauge R i).value.val,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hS hR hd hy
  unfold density
  rw [CompactReferenceMetric.form_in_frame orthogonal i (CompactBundleCover.frame_domain i hy),
    map_sub,real_inner_self_eq_norm_sq]
  change (localGauge S i).value.val y=(frames i).continuousLinearMapAt ℝ
    ((chartAt Domain (centers i)).symm y) (CocycleProperH1Gauge.representative G c S _) at hS
  change (localGauge R i).value.val y=(frames i).continuousLinearMapAt ℝ
    ((chartAt Domain (centers i)).symm y) (CocycleProperH1Gauge.representative G c R _) at hR
  change native G c S R i y=(localGauge S i).value.val y-(localGauge R i).value.val y at hd
  rw [←hS,←hR,hd]

def localIntegrand (S R : CocycleProperH1Gauge.Space G c) (i : J) (y : Domain) : ℝ :=
  RiemannianChartVolume.density (centers i) y*‖native G c S R i y‖^2

def localEnergy (S R : CocycleProperH1Gauge.Space G c) (i : J) : ℝ :=
  ∫ y,localIntegrand G c S R i y ∂domainMeasure (patches i).U

omit [BorelSpace M] [T2Space M] in
theorem local_bounds (S R : CocycleProperH1Gauge.Space G c) (i : J) :
    Integrable (localIntegrand G c S R i) (domainMeasure (patches i).U) ∧
      (patches i).densityLower*‖native G c S R i‖^2≤localEnergy G c S R i ∧
      localEnergy G c S R i≤(patches i).densityUpper*‖native G c S R i‖^2 := by
  apply WeightedQuadraticEnergy.integral_bounds (domainMeasure (patches i).U)
    (native G c S R i) (localIntegrand G c S R i)
    ((RiemannianChartVolume.density_measurable (centers i)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (native G c S R i)).norm.pow 2)) (patches i).densityLower_pos.le
  filter_upwards [ae_restrict_mem (patches i).open_patch.measurableSet] with y hy
  exact ⟨mul_le_mul_of_nonneg_right ((patches i).densityLower_le ((patches i).patch_compact hy)) (sq_nonneg _),
    mul_le_mul_of_nonneg_right ((patches i).density_le_upper ((patches i).patch_compact hy)) (sq_nonneg _)⟩

omit [BorelSpace M] [T2Space M] in
theorem coordinate_integrable (S R : CocycleProperH1Gauge.Space G c) (i : J) :
    Integrable (fun y=>‖native G c S R i y‖^2)
      (RiemannianChartVolume.coordinateMeasure (centers i) (patches i).U) := by
  rw [RiemannianChartVolume.coordinateMeasure]
  apply (integrable_withDensity_iff_integrable_smul'
    (RiemannianChartVolume.density_measurable (centers i)).ennreal_ofReal
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mpr
  have h := (local_bounds G c S R i).1
  change Integrable (fun y : Domain => RiemannianChartVolume.density (centers i) y*
    ‖native G c S R i y‖^2) (domainMeasure (patches i).U) at h
  simpa only [ENNReal.toReal_ofReal (RiemannianChartVolume.density_nonneg (centers i) _),
    smul_eq_mul] using h

omit [T2Space M] in
theorem patch_integral (S R : CocycleProperH1Gauge.Space G c) (i : J) :
    IntegrableOn (density G c S R) (patches i).region μ ∧
      (∫ x in (patches i).region,density G c S R x ∂μ)=localEnergy G c S R i := by
  have h := RiemannianPatchIntegral.realization (patches i) (density G c S R)
    (fun y=>‖native G c S R i y‖^2) (coordinate_integrable G c S R i) (density_native_ae G c S R i)
  refine ⟨h.1,h.2.trans ?_⟩
  exact RiemannianChartVolume.coordinate_integral (centers i) (patches i).U _

omit [T2Space M] in
theorem integrable (S R : CocycleProperH1Gauge.Space G c) : Integrable (density G c S R) μ :=
  FiniteCoverIntegral.integrable μ (fun i : J=>(patches i).region) CompactBundleCover.covers
    (density G c S R) (fun i=>(patch_integral G c S R i).1)

omit [T2Space M] in
theorem native_norm_sq_le (S R : CocycleProperH1Gauge.Space G c) (i : J) :
    ‖native G c S R i‖^2≤((patches i).densityLower)⁻¹*energy G c S R := by
  have hlocal : localEnergy G c S R i≤energy G c S R := by
    rw [←(patch_integral G c S R i).2]
    exact setIntegral_le_integral (integrable G c S R) (Eventually.of_forall (density_nonneg G c S R))
  have h := (local_bounds G c S R i).2.1.trans hlocal
  exact (le_inv_mul_iff₀ (patches i).densityLower_pos).mpr h

end
end YangMillsUniqueness.Geometry.CocycleGaugeZeroFormEnergy
