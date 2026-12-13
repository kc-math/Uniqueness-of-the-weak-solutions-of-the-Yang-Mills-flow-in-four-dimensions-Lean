import YangMillsUniqueness.Geometry.CocycleOriginalFrameMetric
import YangMillsUniqueness.Geometry.LocalBundleZeroFormMeasurable
import YangMillsUniqueness.Geometry.PrincipalAtlasFiniteRefinement

/-! Genuine ORIGINAL-atlas matrix L2 data realize the GIVEN rough target
in the actual associated bundle and give literal global L2 energy
convergence. No canonical target class or target H1 is assumed. -/
namespace YangMillsUniqueness.Geometry.PrincipalGaugeOriginalL2Realization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private theorem coordinate_square_integrable {rank : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
    (p : M) (s : IntrinsicMetricPatch.Patch p) (q : Lp (MatrixFiber rank) 2 (domainMeasure s.U)) :
    Integrable (fun y => ‖q y‖^2) (RiemannianChartVolume.coordinateMeasure p s.U) := by
  rw [RiemannianChartVolume.coordinateMeasure]
  apply (integrable_withDensity_iff_integrable_smul'
    (RiemannianChartVolume.density_measurable p).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  simpa only [ENNReal.toReal_ofReal (RiemannianChartVolume.density_nonneg p _),smul_eq_mul]
    using (CocycleZeroFormL2Localization.weighted_patch_bounds s q).1

variable {rank : ℕ} {M Z ι A : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [TopologicalSpace Z] [Fintype A]
  (G : ClosedMatrixGroup rank) (proj : Z → M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "μ" => RiemannianVolume.volume (M := M)

variable (a : PrincipalAtlasFiniteRefinement.Atlas G (PrincipalBundleAtlas.cocycle G proj d) A)
  (F0 : PrincipalGaugeOriginalClassification.Automorphism G proj d)
  (Q0 : ∀ l : A, Lp (MatrixFiber rank) 2 (domainMeasure (a.patches l).U))
  (hQ0 : ∀ l : A, Q0 l =ᵐ[domainMeasure (a.patches l).U] fun y =>
    PrincipalGaugeSmoothRealization.coefficient G proj d F0 (a.frameIndex l)
      ((chartAt Domain (a.centers l)).symm y))

def frame (l : A) := (CocycleAdjointBundles.ambientCore G c).localTriv (a.frameIndex l)

instance frame_mem (l : A) : MemTrivializationAtlas (frame G proj d a l) where
  out := ⟨a.frameIndex l,rfl⟩

def target (x : M) : AmbientFiber x := PrincipalGaugeSmoothRealization.associatedSection G proj d F0 x

def targetDensity (x : M) : ℝ := CocycleZeroFormL2Localization.density G c (target G proj d F0) x

variable [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]

include hQ0 in
omit [CompactSpace M] [Fintype A] in
theorem target_local_aemeasurable (l : A) :
    AEMeasurable (fun x => (⟨x,target G proj d F0 x⟩ : TotalSpace (MatrixFiber rank) AmbientFiber))
      ((μ).restrict (a.patches l).region) := by
  have hm := LocalBundleZeroFormMeasurable.lift_aemeasurable (frame G proj d a l) (a.centers l)
    (a.patches l) (fun y hy => a.closed_frame l ((a.patches l).patch_compact hy))
    (Lp.aestronglyMeasurable (Q0 l)).aemeasurable
  apply hm.congr
  apply (RiemannianPatchAE.ae_iff (a.patches l)).mpr
  filter_upwards [hQ0 l,ae_restrict_mem (a.patches l).open_patch.measurableSet] with y hq hy
  have hx := a.closed_frame l ((a.patches l).patch_compact hy)
  apply congrArg (fun v : AmbientFiber ((chartAt Domain (a.centers l)).symm y) =>
    (⟨(chartAt Domain (a.centers l)).symm y,v⟩ : TotalSpace (MatrixFiber rank) AmbientFiber))
  rw [(chartAt Domain (a.centers l)).right_inv ((a.patches l).patch_target hy),hq,
    ← CocycleOriginalFrameMetric.associatedSection_original_coordinate G proj d F0 (a.frameIndex l) hx]
  exact (frame G proj d a l).symmL_continuousLinearMapAt hx _

include hQ0 in
omit [CompactSpace M] in
theorem target_aemeasurable :
    AEMeasurable (fun x => (⟨x,target G proj d F0 x⟩ : TotalSpace (MatrixFiber rank) AmbientFiber)) μ := by
  have hm := AEMeasurable.iUnion (fun l : A => target_local_aemeasurable G proj d a F0 Q0 hQ0 l)
  have hc : (⋃ l : A,(a.patches l).region) = univ :=
    eq_univ_iff_forall.mpr (fun x => mem_iUnion.mpr (a.covers x))
  rwa [hc,Measure.restrict_univ] at hm

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
include hQ0 in
omit [Fintype A] in
omit [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
theorem target_density_ae (l : A) :
    ∀ᵐ y ∂domainMeasure (a.patches l).U,
      targetDensity G proj d F0 ((chartAt Domain (a.centers l)).symm y) = ‖Q0 l y‖^2 := by
  filter_upwards [hQ0 l,ae_restrict_mem (a.patches l).open_patch.measurableSet] with y hq hy
  have hx := a.closed_frame l ((a.patches l).patch_compact hy)
  change CompactReferenceMetric.form (rank := rank) (E := AmbientFiber) _
    (PrincipalGaugeSmoothRealization.associatedSection G proj d F0 _)
    (PrincipalGaugeSmoothRealization.associatedSection G proj d F0 _) = _
  rw [CocycleOriginalFrameMetric.form_in_original_frame G c (a.frameIndex l) hx,
    real_inner_self_eq_norm_sq,
    CocycleOriginalFrameMetric.associatedSection_original_coordinate G proj d F0 (a.frameIndex l) hx,←hq]

include hQ0 in
omit [Fintype A] in
omit [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
theorem target_patch_integral (l : A) :
    IntegrableOn (targetDensity G proj d F0) (a.patches l).region μ ∧
    (∫ x in (a.patches l).region,targetDensity G proj d F0 x ∂μ) =
      ∫ y,RiemannianChartVolume.density (a.centers l) y * ‖Q0 l y‖^2 ∂domainMeasure (a.patches l).U := by
  have hr := RiemannianPatchIntegral.realization (a.patches l) (targetDensity G proj d F0)
    (fun y => ‖Q0 l y‖^2) (coordinate_square_integrable (a.centers l) (a.patches l) (Q0 l))
    (target_density_ae G proj d a F0 Q0 hQ0 l)
  exact ⟨hr.1,hr.2.trans (RiemannianChartVolume.coordinate_integral (a.centers l) (a.patches l).U _)⟩

include hQ0 in
omit [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
theorem target_integrable : Integrable (targetDensity G proj d F0) μ :=
  FiniteCoverIntegral.integrable μ (fun l : A => (a.patches l).region) a.covers _
    (fun l => (target_patch_integral G proj d a F0 Q0 hQ0 l).1)

variable (F : ℕ → PrincipalGaugeOriginalClassification.Automorphism G proj d)
  (hF : ∀ n, PrincipalGaugeSmoothRealization.Smooth G proj d (F n))
  (Q : ℕ → ∀ l : A, Lp (MatrixFiber rank) 2 (domainMeasure (a.patches l).U))
  (hQ : ∀ (n : ℕ) (l : A), Q n l =ᵐ[domainMeasure (a.patches l).U] fun y =>
    PrincipalGaugeSmoothRealization.coefficient G proj d (F n) (a.frameIndex l)
      ((chartAt Domain (a.centers l)).symm y))

def sequence (n : ℕ) : CocycleProperH1Gauge.Space G c :=
  PrincipalGaugeSmoothRealization.realization G proj d (F n) (hF n)

def relativeNative (n : ℕ) (l : A) : Lp (MatrixFiber rank) 2 (domainMeasure (a.patches l).U) :=
  Q n l - Q0 l

def relativeDensity (n : ℕ) (x : M) : ℝ :=
  CocycleGaugeIntrinsicLimitIdentification.relativeDensity G c (target G proj d F0)
    (sequence G proj d F hF n) x

def relativeEnergy (n : ℕ) : ℝ :=
  CocycleGaugeIntrinsicLimitIdentification.relativeEnergy G c (target G proj d F0)
    (sequence G proj d F hF n)

include hQ0 hQ in
omit [Fintype A] in
omit [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
theorem relative_density_ae (n : ℕ) (l : A) :
    ∀ᵐ y ∂domainMeasure (a.patches l).U,
      relativeDensity G proj d F0 F hF n ((chartAt Domain (a.centers l)).symm y) =
        ‖relativeNative G proj d a Q0 Q n l y‖^2 := by
  filter_upwards [CocycleOriginalFrameMetric.relativeDensity_original_target_on_patch G proj d
    (F n) F0 (hF n) (a.frameIndex l) (a.centers l) (a.patches l) (a.closed_frame l),
    hQ n l,hQ0 l,Lp.coeFn_sub (Q n l) (Q0 l)] with y hd hq h0 hs
  change relativeDensity G proj d F0 F hF n _ = _ at hd
  change relativeNative G proj d a Q0 Q n l y = Q n l y - Q0 l y at hs
  rw [hd,hs,hq,h0]

include hQ0 hQ in
omit [Fintype A] in
omit [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
theorem relative_patch_integral (n : ℕ) (l : A) :
    IntegrableOn (relativeDensity G proj d F0 F hF n) (a.patches l).region μ ∧
    (∫ x in (a.patches l).region,relativeDensity G proj d F0 F hF n x ∂μ) =
      ∫ y,RiemannianChartVolume.density (a.centers l) y * ‖relativeNative G proj d a Q0 Q n l y‖^2
        ∂domainMeasure (a.patches l).U := by
  have hr := RiemannianPatchIntegral.realization (a.patches l) (relativeDensity G proj d F0 F hF n)
    (fun y => ‖relativeNative G proj d a Q0 Q n l y‖^2)
    (coordinate_square_integrable (a.centers l) (a.patches l) (relativeNative G proj d a Q0 Q n l))
    (relative_density_ae G proj d a F0 Q0 hQ0 F hF Q hQ n l)
  exact ⟨hr.1,hr.2.trans (RiemannianChartVolume.coordinate_integral (a.centers l) (a.patches l).U _)⟩

include hQ0 hQ in
omit [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
theorem relative_integrable (n : ℕ) : Integrable (relativeDensity G proj d F0 F hF n) μ :=
  FiniteCoverIntegral.integrable μ (fun l : A => (a.patches l).region) a.covers _
    (fun l => (relative_patch_integral G proj d a F0 Q0 hQ0 F hF Q hQ n l).1)

include hQ0 hQ in
omit [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
theorem relativeEnergy_le_sum (n : ℕ) : relativeEnergy G proj d F0 F hF n ≤
    ∑ l : A,(a.patches l).densityUpper * ‖relativeNative G proj d a Q0 Q n l‖^2 := by
  have hr := (FiniteCoverIntegral.bounds μ (fun l : A => (a.patches l).region)
    (fun l => (a.patches l).region_open.measurableSet) a.covers
    (relativeDensity G proj d F0 F hF n)
    (fun l => (relative_patch_integral G proj d a F0 Q0 hQ0 F hF Q hQ n l).1)
    (fun x => CocycleGaugeIntrinsicLimitIdentification.relativeDensity_nonneg G c
      (target G proj d F0) (sequence G proj d F hF n) x)).1
  refine hr.trans (Finset.sum_le_sum (fun l _ => ?_))
  rw [(relative_patch_integral G proj d a F0 Q0 hQ0 F hF Q hQ n l).2]
  exact (CocycleZeroFormL2Localization.weighted_patch_bounds (a.patches l)
    (relativeNative G proj d a Q0 Q n l)).2.2

include hQ0 hQ in
omit [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
theorem relativeEnergy_tendsto
    (hL2 : ∀ l : A, Tendsto (fun n => Q n l) atTop (𝓝 (Q0 l))) :
    Tendsto (fun n => relativeEnergy G proj d F0 F hF n) atTop (𝓝 0) := by
  have hh := tendsto_finsetSum Finset.univ (fun l (_ : l ∈ Finset.univ) =>
    ((tendsto_iff_norm_sub_tendsto_zero.mp (hL2 l)).pow 2).const_mul (a.patches l).densityUpper)
  apply squeeze_zero
    (fun n => integral_nonneg (fun x => CocycleGaugeIntrinsicLimitIdentification.relativeDensity_nonneg G c
      (target G proj d F0) (sequence G proj d F hF n) x))
    (fun n => relativeEnergy_le_sum G proj d a F0 Q0 hQ0 F hF Q hQ n)
  simpa only [relativeNative,zero_pow (by decide : 2≠0),mul_zero,Finset.sum_const_zero] using hh

end
end YangMillsUniqueness.Geometry.PrincipalGaugeOriginalL2Realization
