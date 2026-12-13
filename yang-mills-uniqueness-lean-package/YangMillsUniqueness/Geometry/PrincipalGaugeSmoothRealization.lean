import YangMillsUniqueness.Geometry.PrincipalGaugeOriginalClassification
import YangMillsUniqueness.Geometry.CocycleProperH1Gauge
import YangMillsUniqueness.Spatial.CompactPatchSmoothExtension
import YangMillsUniqueness.Spatial.CompactSmoothOneFormH1

/-! Smoothness is the literal matrix coefficient condition in each ORIGINAL
principal frame. No smooth manifold structure on the group/total space,
measurable default frame selector or global proper extension is assumed. -/
namespace YangMillsUniqueness.Geometry.PrincipalGaugeSmoothRealization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M Z ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [TopologicalSpace Z] (G : ClosedMatrixGroup rank) (proj : Z → M)
  (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d

def coefficient (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (j : ι) (x : M) : MatrixFiber rank :=
  G.mat (d.frame j (F.equivalence (PrincipalBundleAtlas.sectionAt G proj d j x))).2

def Smooth (F : PrincipalGaugeOriginalClassification.Automorphism G proj d) : Prop :=
  ∀ j, ContMDiffOn I 𝓘(ℝ, MatrixFiber rank) (⊤ : ℕ∞)
    (coefficient G proj d F j) (d.frame j).baseSet

theorem coefficient_eq (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (j : ι) {x : M} (hx : x ∈ (d.frame j).baseSet) :
    coefficient G proj d F j x = G.mat (PrincipalGaugeAutomorphism.coordinate G c
      (PrincipalGaugeOriginalClassification.multiplier G proj d F) j x) := by
  have he := PrincipalGaugeOriginalClassification.coordinates G proj d F j
    (PrincipalBundleAtlas.sectionAt G proj d j x)
    (by rw [PrincipalBundleAtlas.section_proj G proj d j hx]; exact hx)
  rw [PrincipalBundleAtlas.section_proj G proj d j hx,
    PrincipalBundleAtlas.section_coordinates G proj d j hx, mul_one] at he
  exact congrArg G.mat he

variable [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "J" => CocycleWeakFlowSetting.Index G c
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "jof" => CocycleCanonicalFrames.frameIndex G c
local notation "μ" => RiemannianVolume.volume (M := M)

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] 
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem frameIndex_eq (i : J) : jof i = d.indexAt i.val := rfl

def associatedSection (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (x : M) : AmbientFiber x := G.mat (PrincipalGaugeOriginalClassification.multiplier G proj d F x)

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] 
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem section_coordinates (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (i : J) {x : M} (hx : x ∈ (frames i).baseSet) :
    (frames i).continuousLinearMapAt ℝ x (associatedSection G proj d F x) =
      coefficient G proj d F (jof i) x := by
  rw [coefficient_eq G proj d F (jof i) hx]
  change (trivializationAt (MatrixFiber rank) AmbientFiber i.val).continuousLinearMapAt ℝ x
      (associatedSection G proj d F x) = _
  rw [(CocycleAdjointBundles.ambientCore G c).trivializationAt_continuousLinearMapAt hx]
  change ClosedMatrixGroup.conjugate (G.mat ((c).transition ((c).indexAt x) ((c).indexAt i.val) x))
    (G.mat (PrincipalGaugeOriginalClassification.multiplier G proj d F x)) = _
  simp only [PrincipalGaugeAutomorphism.coordinate, G.mat_mul, G.mat_inv,
    ClosedMatrixGroup.conjugate]
  rfl

def source (i : J) : Set Domain :=
  chartAt Domain (centers i) '' ((chartAt Domain (centers i)).source ∩ (d.frame (jof i)).baseSet)

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] 
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem source_open (i : J) : IsOpen (source G proj d i) :=
  (chartAt Domain (centers i)).isOpen_image_of_subset_source
    ((chartAt Domain (centers i)).open_source.inter (d.frame (jof i)).open_baseSet) inter_subset_left

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] 
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem source_target (i : J) : source G proj d i ⊆ (chartAt Domain (centers i)).target := by
  rintro _ ⟨x, hx, rfl⟩
  exact (chartAt Domain (centers i)).map_source hx.1

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] 
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem source_frame (i : J) : MapsTo (chartAt Domain (centers i)).symm
    (source G proj d i) (d.frame (jof i)).baseSet := by
  rintro _ ⟨x, hx, rfl⟩
  rw [(chartAt Domain (centers i)).left_inv hx.1]
  exact hx.2

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] 
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem compact_source (i : J) : (patches i).K ⊆ source G proj d i := by
  intro y hy
  refine ⟨(chartAt Domain (centers i)).symm y, ⟨(chartAt Domain (centers i)).map_target
    ((patches i).compact_target hy), ?_⟩, (chartAt Domain (centers i)).right_inv ((patches i).compact_target hy)⟩
  exact CompactBundleCover.pointPatch_frame (rank := rank) (E := AmbientFiber) i.val hy

def localCoefficient (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (i : J) (y : Domain) : MatrixFiber rank :=
  coefficient G proj d F (jof i) ((chartAt Domain (centers i)).symm y)

omit [MeasurableSpace M] [BorelSpace M] 
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem localCoefficient_smooth (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (hF : Smooth G proj d F) (i : J) :
    ContDiffOn ℝ (⊤ : ℕ∞) (localCoefficient G proj d F i) (source G proj d i) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (hF (jof i)).comp
    ((contMDiffOn_chart_symm (x := centers i)).mono (source_target G proj d i))
    (source_frame G proj d i)

def extension (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (i : J) (y : Domain) : MatrixFiber rank :=
  CompactPatchSmoothExtension.cutoff (patches i).compact (source_open G proj d i)
    (compact_source G proj d i) y • localCoefficient G proj d F i y

omit [MeasurableSpace M] [BorelSpace M] 
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem extension_smooth (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (hF : Smooth G proj d F) (i : J) : ContDiff ℝ (⊤ : ℕ∞) (extension G proj d F i) := by
  exact CompactPatchSmoothExtension.extend_smooth (patches i).compact
    (source_open G proj d i) (compact_source G proj d i)
    (fun y _ => localCoefficient G proj d F i y)
    (fun _ => localCoefficient_smooth G proj d F hF i) 0

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] 
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem extension_eq (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (i : J) {y : Domain} (hy : y ∈ (patches i).K) :
    extension G proj d F i y = localCoefficient G proj d F i y := by
  rw [extension, CompactPatchSmoothExtension.cutoff_one (patches i).compact
    (source_open G proj d i) (compact_source G proj d i) hy, one_smul]

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] 
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem extension_gradient_eq (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (i : J) {y : Domain} (hy : y ∈ (patches i).U) :
    BallPoincare.coordinateGradient (extension G proj d F i) y =
      BallPoincare.coordinateGradient (localCoefficient G proj d F i) y := by
  have he : extension G proj d F i =ᶠ[𝓝 y] localCoefficient G proj d F i := by
    filter_upwards [(patches i).open_patch.mem_nhds hy] with z hz
    exact extension_eq G proj d F i ((patches i).patch_compact hz)
  unfold BallPoincare.coordinateGradient
  rw [he.fderiv_eq (𝕜 := ℝ)]

def nativeValue (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (hF : Smooth G proj d F) (i : J) : Lp (MatrixFiber rank) 2 (domainMeasure (patches i).U) :=
  (CompactSmoothOneFormH1.memLp_of_continuous_compact (patches i).compact (patches i).patch_compact
    (extension G proj d F i) (extension_smooth G proj d F hF i).continuous.continuousOn 2).toLp _

def nativeDerivative (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (hF : Smooth G proj d F) (i : J) : Lp (CoefficientFiber rank) 2 (domainMeasure (patches i).U) :=
  (CompactSmoothOneFormH1.memLp_of_continuous_compact (patches i).compact (patches i).patch_compact
    (BallPoincare.coordinateGradient (extension G proj d F i))
    (BallPoincare.continuous_coordinateGradient
      ((extension_smooth G proj d F hF i).of_le (by simp))).continuousOn 2).toLp _

omit [MeasurableSpace M] [BorelSpace M] 
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem nativeValue_ae (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (hF : Smooth G proj d F) (i : J) : nativeValue G proj d F hF i =ᵐ[domainMeasure (patches i).U]
      localCoefficient G proj d F i := by
  filter_upwards [show nativeValue G proj d F hF i =ᵐ[domainMeasure (patches i).U]
    extension G proj d F i from MemLp.coeFn_toLp _,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y he hy
  exact he.trans (extension_eq G proj d F i ((patches i).patch_compact hy))

omit [MeasurableSpace M] [BorelSpace M] 
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem nativeDerivative_ae (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (hF : Smooth G proj d F) (i : J) : nativeDerivative G proj d F hF i =ᵐ[domainMeasure (patches i).U]
      BallPoincare.coordinateGradient (localCoefficient G proj d F i) := by
  filter_upwards [show nativeDerivative G proj d F hF i =ᵐ[domainMeasure (patches i).U]
    BallPoincare.coordinateGradient (extension G proj d F i) from MemLp.coeFn_toLp _,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y he hy
  exact he.trans (extension_gradient_eq G proj d F i hy)

def native (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (hF : Smooth G proj d F) (i : J) : CocycleProperH1Gauge.Native G c i where
  value := ⟨nativeValue G proj d F hF i, by
    filter_upwards [nativeValue_ae G proj d F hF i] with y he
    rw [he]
    exact G.mat_mem _⟩
  derivative := nativeDerivative G proj d F hF i
  weak_gradient := SmoothWeakGradient.weakGradient_congr
    (LocalSmoothWeakGradient.weakGradient_coordinateGradient_on (patches i).open_patch
      ((localCoefficient_smooth G proj d F hF i).of_le (by simp) |>.mono
        ((patches i).patch_compact.trans (compact_source G proj d i))))
    (nativeValue_ae G proj d F hF i).symm (nativeDerivative_ae G proj d F hF i).symm

theorem native_section (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (hF : Smooth G proj d F) (i : J) :
    ∀ᵐ x ∂(μ).restrict (patches i).region,
      associatedSection G proj d F x = CocycleProperH1Gauge.localSection G c i (native G proj d F hF i) x := by
  apply (RiemannianPatchAE.ae_iff (patches i)).mpr
  filter_upwards [nativeValue_ae G proj d F hF i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y he hy
  have hx := (patches i).mem_region_iff.mpr
    ⟨(chartAt Domain (centers i)).map_target ((patches i).patch_target hy),
      by rwa [(chartAt Domain (centers i)).right_inv ((patches i).patch_target hy)]⟩
  have hf := CocycleProperH1Gauge.frame_domain G c i hx
  have hc := section_coordinates G proj d F i hf
  have hv : (native G proj d F hF i).value.val
      (chartAt Domain (centers i) ((chartAt Domain (centers i)).symm y)) =
      coefficient G proj d F (jof i) ((chartAt Domain (centers i)).symm y) := by
    rw [(chartAt Domain (centers i)).right_inv ((patches i).patch_target hy)]
    exact he
  calc
    associatedSection G proj d F ((chartAt Domain (centers i)).symm y) =
      (frames i).symmL ℝ _ ((frames i).continuousLinearMapAt ℝ _
        (associatedSection G proj d F ((chartAt Domain (centers i)).symm y))) :=
      ((frames i).symmL_continuousLinearMapAt hf _).symm
    _ = _ := by rw [hc, ← hv]; rfl

def realization (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (hF : Smooth G proj d F) : CocycleProperH1Gauge.Space G c :=
  CocycleProperH1Gauge.ofSection G c (associatedSection G proj d F)
    (fun i => ⟨native G proj d F hF i, native_section G proj d F hF i⟩)

theorem representative_ae (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (hF : Smooth G proj d F) :
    CocycleProperH1Gauge.representative G c (realization G proj d F hF) =ᵐ[μ]
      associatedSection G proj d F :=
  AESectionClass.representative_mk μ AmbientFiber _

theorem localGauge_eq_native (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (hF : Smooth G proj d F) (i : J) :
    CocycleProperH1Gauge.localGauge G c (realization G proj d F hF) i = native G proj d F hF i := by
  apply CocycleProperH1Gauge.localSection_injective G c i
  filter_upwards [CocycleProperH1Gauge.localGauge_section G c (realization G proj d F hF) i,
    ae_restrict_of_ae (representative_ae G proj d F hF), native_section G proj d F hF i]
    with x hq hr hn
  exact hq.symm.trans (hr.trans hn)

theorem localGauge_value_ae (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (hF : Smooth G proj d F) (i : J) :
    (CocycleProperH1Gauge.localGauge G c (realization G proj d F hF) i).value.val
      =ᵐ[domainMeasure (patches i).U] localCoefficient G proj d F i := by
  rw [localGauge_eq_native G proj d F hF i]
  exact nativeValue_ae G proj d F hF i

theorem localGauge_derivative_ae (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (hF : Smooth G proj d F) (i : J) :
    (CocycleProperH1Gauge.localGauge G c (realization G proj d F hF) i).derivative
      =ᵐ[domainMeasure (patches i).U] BallPoincare.coordinateGradient (localCoefficient G proj d F i) := by
  rw [localGauge_eq_native G proj d F hF i]
  exact nativeDerivative_ae G proj d F hF i

theorem localGauge_compatible (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (hF : Smooth G proj d F) :
    CocycleProperH1Gauge.Compatible G c (CocycleProperH1Gauge.localGauge G c (realization G proj d F hF)) :=
  CocycleProperH1Gauge.localGauge_compatible G c _

end
end YangMillsUniqueness.Geometry.PrincipalGaugeSmoothRealization
