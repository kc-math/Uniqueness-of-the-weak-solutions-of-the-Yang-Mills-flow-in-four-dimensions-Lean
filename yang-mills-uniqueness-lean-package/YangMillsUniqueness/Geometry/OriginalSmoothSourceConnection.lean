import YangMillsUniqueness.Geometry.OriginalPrincipalSmoothSourceDifference
import YangMillsUniqueness.Geometry.PositiveTimeSmoothLieSource
import YangMillsUniqueness.Gauge.CompactLocalSmoothConnection

/-! The GIVEN smooth principal connection has its actual full native
potential and intrinsic finite curvature. All matching is derived from
the same source/reference realization and genuine weak uniqueness. -/
namespace YangMillsUniqueness.Geometry.OriginalSmoothSourceConnection
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {J : Set ℝ} (s : OriginalPrincipalSmoothSourceDifference.Data G c J) (hJ : IsOpen J)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "datum" => CocycleCanonicalFrames.frameData G c
local notation "label" => CocycleCanonicalFrames.frameIndex G c
local notation "V" => GlobalSmoothSourceLocalization.domain G c

def source (t : ℝ) : Test G c :=
  PositiveTimeSmoothLieSource.source G c (OriginalPrincipalSmoothSourceDifference.field G c s) J
    (OriginalPrincipalSmoothSourceDifference.field_joint G c s hJ)
    (fun _t ht=>OriginalPrincipalSmoothSourceDifference.field_lie G c s ht) t

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem source_value {t : ℝ} (ht : t∈J) :
    (source G c s hJ t).oneForm=OriginalPrincipalSmoothSourceDifference.field G c s t :=
  PositiveTimeSmoothLieSource.source_value G c (OriginalPrincipalSmoothSourceDifference.field G c s) J
    (OriginalPrincipalSmoothSourceDifference.field_joint G c s hJ)
    (fun _t ht=>OriginalPrincipalSmoothSourceDifference.field_lie G c s ht) ht

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem source_joint : GlobalSmoothSourceLocalization.Joint G c (source G c s hJ) J :=
  PositiveTimeSmoothLieSource.source_joint G c (OriginalPrincipalSmoothSourceDifference.field G c s) J
    (OriginalPrincipalSmoothSourceDifference.field_joint G c s hJ)
    (fun _t ht=>OriginalPrincipalSmoothSourceDifference.field_lie G c s ht)

def connection (t : ℝ) : Connection G c :=
  (setting G c).initialEmbedding (SmoothLieBundleTest.h1 G datum (source G c s hJ t))

/-- The GIVEN full source potential in its actual canonical original frame. -/
def localPotential (i : Index G c) (t : ℝ) : MatrixConnection rank := fun y n=>
  s.potential t (label i) ((chartAt Domain (centers i)).symm y)
    (frame (centers i) ((chartAt Domain (centers i)).symm y) n)

omit [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem localPotential_joint (i : Index G c) (n : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain=>localPotential G c s i z.1 z.2 n) (J×ˢV i) :=
  s.smooth (label i) (centers i) n

omit [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
private theorem localPotential_smooth (i : Index G c) {t : ℝ} (ht : t∈J) (n : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y=>localPotential G c s i t y n) (V i) :=
  (localPotential_joint G c s i n).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy=>⟨ht,hy⟩)

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
/-- The complete reference plus smooth deviation is exactly the GIVEN
full source potential; no commutator-only identification is used. -/
theorem image_eq (i : Index G c) {t : ℝ} (ht : t∈J) {y : Domain} (hy : y∈V i) (n : Fin 4) :
    CocycleSmoothDeviationCoordinates.image G c (source G c s hJ t) i y n=localPotential G c s i t y n := by
  change BundleFiniteCurvatureConnection.reference G datum i y n+
    BundleOneFormCoordinates.coefficients (frames i) (centers i) (source G c s hJ t).oneForm y n=_
  rw [source_value G c s hJ ht]
  have hd := OriginalPrincipalSmoothSourceDifference.field_coefficients G c s ht (label i) (centers i) hy n
  have hr : BundleFiniteCurvatureConnection.reference G datum i y n=
      OriginalPrincipalReference.potential G c (label i) (centers i) y n :=
    (OriginalPrincipalReference.canonical_potential G c i (centers i) y n).symm
  change BundleOneFormCoordinates.coefficients (frames i) (centers i)
    (OriginalPrincipalSmoothSourceDifference.field G c s t) y n=_ at hd
  rw [hr,hd]
  abel

private def smoothCoefficient (ψ : Test G c) : PrincipalLieL2Atlas.space (E := AmbientFiber) G :=
  (PrincipalLieL2Atlas.h1Coefficient (E := AmbientFiber) G).toLinearMap.toFun
    (SmoothLieBundleTest.h1 G datum ψ)

private theorem smooth_connection_ae (ψ : Test G c) (i : Index G c) :
    BundleFiniteCurvatureConnection.localConnection G datum i
      (smoothCoefficient G c ψ)=ᵐ[
        domainMeasure (patches i).U] SmoothConnectionGauge.valueField (CocycleSmoothDeviationCoordinates.image G c ψ i) := by
  have ht := CocycleSmoothDeviationCoordinates.total_ae G c ψ i
  have he : CocycleGaugeReferenceDerivative.reference G c i+
      CompactBundleL2Space.localValue (rank := rank) (E := AmbientFiber) i (CocycleSmoothDeviationCoordinates.ambient G c ψ)=
    BundleFiniteCurvatureConnection.localConnectionLp G datum i
      (smoothCoefficient G c ψ) := by
    unfold CocycleSmoothDeviationCoordinates.ambient CocycleInverseAffineGaugeAction.physicalDeviation testEmbedding
      CocycleIntrinsicL2Space.h1Coefficient
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [he] at ht
  exact (BundleFiniteCurvatureConnection.localConnectionLp_ae G datum i _).symm.trans ht

/-- Raw native total coefficients represent the SAME actual source. -/
theorem native_connection_ae (i : Index G c) {t : ℝ} (ht : t∈J) :
    BundleFiniteCurvatureConnection.localConnection G datum i
      (BundleFiniteCurvatureConnection.coefficient G datum (connection G c s hJ t))=ᵐ[
        domainMeasure (patches i).U] SmoothConnectionGauge.valueField (localPotential G c s i t) := by
  filter_upwards [smooth_connection_ae G c (source G c s hJ t) i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hy hm
  apply PiLp.ext
  intro n
  exact (congrArg (fun q : CoefficientFiber rank=>q n) hy).trans
    (image_eq G c s hJ i ht (GlobalSmoothSourceLocalization.compact_within G c i ((patches i).patch_compact hm)) n)

/-- Actual native source curvature class, constructed without an Lp premise. -/
def curvatureClass (i : Index G c) {t : ℝ} (ht : t∈J) :
    Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (patches i).U) :=
  CompactLocalSmoothConnection.curvature (patches i).open_patch (patches i).compact (patches i).patch_compact
    (GlobalSmoothSourceLocalization.domain_open G c i) (GlobalSmoothSourceLocalization.compact_within G c i)
    (localPotential G c s i t) (localPotential_smooth G c s i ht)

/-- Genuine native weak-curvature uniqueness identifies the actual global
intrinsic curvature with the SAME smooth source's literal curvature class. -/
theorem native_curvature_eq (i : Index G c) {t : ℝ} (ht : t∈J) :
    CocycleIntrinsicTwoFormL2Space.localValue G c i ((setting G c).curvature (connection G c s hJ t))=
      curvatureClass G c s i ht := by
  let C := CompactLocalSmoothConnection.value (patches i).open_patch (patches i).compact (patches i).patch_compact
    (GlobalSmoothSourceLocalization.domain_open G c i) (GlobalSmoothSourceLocalization.compact_within G c i)
    (localPotential G c s i t) (localPotential_smooth G c s i ht)
  have hC := CompactLocalSmoothConnection.weakCurvature (patches i).open_patch (patches i).compact (patches i).patch_compact
    (GlobalSmoothSourceLocalization.domain_open G c i) (GlobalSmoothSourceLocalization.compact_within G c i)
    (localPotential G c s i t) (localPotential_smooth G c s i ht)
  have hCa : C=ᵐ[domainMeasure (patches i).U] SmoothConnectionGauge.valueField (localPotential G c s i t) :=
    CompactLocalSmoothConnection.value_ae (patches i).open_patch (patches i).compact (patches i).patch_compact
      (GlobalSmoothSourceLocalization.domain_open G c i) (GlobalSmoothSourceLocalization.compact_within G c i)
      (localPotential G c s i t) (localPotential_smooth G c s i ht)
  exact WeakExterior.weakCurvature_unique_open (patches i).U (patches i).open_patch _ _ _
    (CocycleFiniteCurvatureHilbert.weak_curvature G c (connection G c s hJ t) i)
    (hC.congr (hCa.trans (native_connection_ae G c s hJ i ht).symm) (Eventually.of_forall fun _=>rfl))

theorem native_curvature_ae (i : Index G c) {t : ℝ} (ht : t∈J) :
    CocycleIntrinsicTwoFormL2Space.localValue G c i ((setting G c).curvature (connection G c s hJ t))=ᵐ[
      domainMeasure (patches i).U] SmoothConnectionGauge.curvatureField (localPotential G c s i t) := by
  rw [native_curvature_eq G c s hJ i ht]
  exact CompactLocalSmoothConnection.curvature_ae (patches i).open_patch (patches i).compact (patches i).patch_compact
    (GlobalSmoothSourceLocalization.domain_open G c i) (GlobalSmoothSourceLocalization.compact_within G c i)
    (localPotential G c s i t) (localPotential_smooth G c s i ht)

end
end YangMillsUniqueness.Geometry.OriginalSmoothSourceConnection
