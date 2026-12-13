import YangMillsUniqueness.Geometry.CocycleGaugeZeroFormEnergy
import YangMillsUniqueness.Geometry.MetricPatchGlobalIntegral

/-! A genuine measurable associated-bundle zero-form with integrable
intrinsic metric norm has actual native L2 coefficients. No weak H1
class, proper-group value, or measurable default frame is assumed. -/
namespace YangMillsUniqueness.Geometry.CocycleZeroFormL2Localization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

section Patch
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

theorem weighted_patch_bounds (q : Lp (MatrixFiber rank) 2 (domainMeasure s.U)) :
    Integrable (fun y=>RiemannianChartVolume.density p y*‖q y‖^2) (domainMeasure s.U) ∧
      s.densityLower*‖q‖^2≤∫ y,RiemannianChartVolume.density p y*‖q y‖^2 ∂domainMeasure s.U ∧
      (∫ y,RiemannianChartVolume.density p y*‖q y‖^2 ∂domainMeasure s.U)≤s.densityUpper*‖q‖^2 := by
  have hd : AEStronglyMeasurable (RiemannianChartVolume.density p) (domainMeasure s.U) :=
    (RiemannianChartVolume.density_measurable p).aestronglyMeasurable
  have hq : AEStronglyMeasurable (fun y=>‖q y‖^2) (domainMeasure s.U) :=
    (Lp.aestronglyMeasurable q).norm.pow 2
  apply WeightedQuadraticEnergy.integral_bounds (domainMeasure s.U) q _ (hd.mul hq) s.densityLower_pos.le
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
  exact ⟨mul_le_mul_of_nonneg_right (s.densityLower_le (s.patch_compact hy)) (sq_nonneg _),
    mul_le_mul_of_nonneg_right (s.density_le_upper (s.patch_compact hy)) (sq_nonneg _)⟩
end Patch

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

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem weighted_bounds (i : J) (q : Lp (MatrixFiber rank) 2 (domainMeasure (patches i).U)) :
    Integrable (fun y=>RiemannianChartVolume.density (centers i) y*‖q y‖^2) (domainMeasure (patches i).U) ∧
      (patches i).densityLower*‖q‖^2≤
        ∫ y,RiemannianChartVolume.density (centers i) y*‖q y‖^2 ∂domainMeasure (patches i).U ∧
      (∫ y,RiemannianChartVolume.density (centers i) y*‖q y‖^2 ∂domainMeasure (patches i).U)≤
        (patches i).densityUpper*‖q‖^2 := weighted_patch_bounds (patches i) q

variable [MeasurableSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c))]
  [BorelSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c))]

def coordinateMap (i : J) (z : Total) : MatrixFiber rank := by
  classical
  exact if z∈(frames i).source then ((frames i) z).2 else 0

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem coordinateMap_measurable (i : J) : Measurable (coordinateMap G c i) := by
  classical
  exact (frames i).continuousOn.snd.measurable_piecewise continuous_const.continuousOn
    (frames i).open_source.measurableSet

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [MeasurableSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c))]
  [BorelSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c))] in
theorem coordinateMap_apply (i : J) {x : M} (hx : x∈(frames i).baseSet) (v : AmbientFiber x) :
    coordinateMap G c i (⟨x,v⟩ : Total)=(frames i).continuousLinearMapAt ℝ x v := by
  classical
  rw [coordinateMap,ite_eq_left ((frames i).mem_source.mpr hx)]
  simp only [Trivialization.continuousLinearMapAt_apply,Trivialization.linearMapAt_apply,ite_eq_left hx]

def coordinates (A : ∀ x : M,AmbientFiber x) (i : J) (y : Domain) : MatrixFiber rank :=
  (frames i).continuousLinearMapAt ℝ ((chartAt Domain (centers i)).symm y)
    (A ((chartAt Domain (centers i)).symm y))

def density (A : ∀ x : M,AmbientFiber x) (x : M) : ℝ := CompactReferenceMetric.form (rank := rank) x (A x) (A x)

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [MeasurableSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c))]
  [BorelSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c))] in
theorem density_nonneg (A : ∀ x : M,AmbientFiber x) (x : M) : 0≤density G c A x :=
  BundleFrameMetric.nonneg _ _ _ _

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [MeasurableSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c))]
  [BorelSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c))] in
theorem density_coordinates (A : ∀ x : M,AmbientFiber x) (i : J) {y : Domain}
    (hy : y∈(patches i).U) :
    density G c A ((chartAt Domain (centers i)).symm y)=‖coordinates G c A i y‖^2 := by
  rw [density,CompactReferenceMetric.form_in_frame orthogonal i (CompactBundleCover.frame_domain i hy),
    real_inner_self_eq_norm_sq]
  rfl

omit [T2Space M] in
theorem coordinates_measurable (A : ∀ x : M,AmbientFiber x)
    (hA : AEMeasurable (fun x=>(⟨x,A x⟩ : Total)) μ) (i : J) :
    AEStronglyMeasurable (coordinates G c A i) (domainMeasure (patches i).U) := by
  have hm := ((coordinateMap_measurable G c i).comp_aemeasurable hA).restrict.comp_quasiMeasurePreserving
    (RiemannianPatchAE.inverse_quasi (patches i))
  apply (hm.congr ?_).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (patches i).open_patch.measurableSet] with y hy
  rw [Function.comp_apply,RiemannianChartVolume.inverse_eq (centers i) ((patches i).patch_target hy)]
  change coordinateMap G c i (⟨_,A _⟩ : Total)=_
  rw [coordinateMap_apply G c i (CompactBundleCover.frame_domain i hy)]
  rfl

omit [T2Space M]
  [MeasurableSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c))]
  [BorelSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c))] in
theorem weighted_coordinates_integrable (A : ∀ x : M,AmbientFiber x)
    (hA : Integrable (density G c A) μ) (i : J) :
    Integrable (fun y=>RiemannianChartVolume.density (centers i) y*‖coordinates G c A i y‖^2)
      (domainMeasure (patches i).U) := by
  apply (MetricPatchGlobalIntegral.integrable_on_patch (patches i) hA.restrict).congr
  filter_upwards [ae_restrict_mem (patches i).open_patch.measurableSet] with y hy
  rw [density_coordinates G c A i hy]

omit [T2Space M] in
theorem coordinates_memLp (A : ∀ x : M,AmbientFiber x)
    (hm : AEMeasurable (fun x=>(⟨x,A x⟩ : Total)) μ)
    (hi : Integrable (density G c A) μ) (i : J) :
    MemLp (coordinates G c A i) 2 (domainMeasure (patches i).U) := by
  apply (memLp_two_iff_integrable_sq_norm (coordinates_measurable G c A hm i)).mpr
  apply ((weighted_coordinates_integrable G c A hi i).const_mul ((patches i).densityLower)⁻¹).mono'
    ((coordinates_measurable G c A hm i).norm.pow 2)
  filter_upwards [ae_restrict_mem (patches i).open_patch.measurableSet] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply (le_inv_mul_iff₀ (patches i).densityLower_pos).mpr
  exact mul_le_mul_of_nonneg_right ((patches i).densityLower_le ((patches i).patch_compact hy)) (sq_nonneg _)

def native (A : ∀ x : M,AmbientFiber x)
    (hm : AEMeasurable (fun x=>(⟨x,A x⟩ : Total)) μ)
    (hi : Integrable (density G c A) μ) (i : J) : Lp (MatrixFiber rank) 2 (domainMeasure (patches i).U) :=
  (coordinates_memLp G c A hm hi i).toLp (coordinates G c A i)

omit [T2Space M] in
theorem native_ae (A : ∀ x : M,AmbientFiber x)
    (hm : AEMeasurable (fun x=>(⟨x,A x⟩ : Total)) μ)
    (hi : Integrable (density G c A) μ) (i : J) :
    native G c A hm hi i=ᵐ[domainMeasure (patches i).U] coordinates G c A i :=
  (coordinates_memLp G c A hm hi i).coeFn_toLp

omit [T2Space M] in
theorem norm_native_sq_le (A : ∀ x : M,AmbientFiber x)
    (hm : AEMeasurable (fun x=>(⟨x,A x⟩ : Total)) μ)
    (hi : Integrable (density G c A) μ) (i : J) :
    ‖native G c A hm hi i‖^2≤((patches i).densityLower)⁻¹*∫ x,density G c A x ∂μ := by
  have hb := weighted_bounds G c i (native G c A hm hi i)
  have he : (∫ y,RiemannianChartVolume.density (centers i) y*‖native G c A hm hi i y‖^2
      ∂domainMeasure (patches i).U)=∫ x in (patches i).region,density G c A x ∂μ := by
    rw [MetricPatchGlobalIntegral.integral_on_patch (patches i) hi.restrict]
    apply integral_congr_ae
    filter_upwards [native_ae G c A hm hi i,ae_restrict_mem (patches i).open_patch.measurableSet] with y hn hy
    rw [hn,density_coordinates G c A i hy]
  have h := hb.2.1.trans_eq he
  exact (le_inv_mul_iff₀ (patches i).densityLower_pos).mpr
    (h.trans (setIntegral_le_integral hi (Eventually.of_forall (density_nonneg G c A))))

end
end YangMillsUniqueness.Geometry.CocycleZeroFormL2Localization
