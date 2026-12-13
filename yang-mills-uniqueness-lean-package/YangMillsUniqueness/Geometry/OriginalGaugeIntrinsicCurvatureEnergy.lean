import YangMillsUniqueness.Geometry.OriginalGaugeAffineAction
import YangMillsUniqueness.Geometry.OriginalSmoothSourceConnection
import YangMillsUniqueness.Geometry.CompactRoughFrameSmoothImage
import YangMillsUniqueness.Geometry.IntrinsicCurvatureGauge
import YangMillsUniqueness.Geometry.OriginalConnectionH1Convergence

/-! Literal ORIGINAL total gauge equations force equality of the SAME
intrinsic curvature energies, using actual weak curvature covariance,
proper conjugation and the genuine metric-volume density. -/
namespace YangMillsUniqueness.Geometry.OriginalGaugeIntrinsicCurvatureEnergy
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

private theorem ae_of_cover {X α : Type*} [MeasurableSpace X] [Countable α] (μ : Measure X)
    (U : α→Set X) (hcover : ∀ x,∃ i,x∈U i) (P : X→Prop)
    (hP : ∀ i,∀ᵐ x∂μ.restrict (U i),P x) : ∀ᵐ x∂μ,P x := by
  have he : (⋃ i,U i)=univ := eq_univ_iff_forall.mpr (fun x=>mem_iUnion.mpr (hcover x))
  simpa only [he,Measure.restrict_univ] using (ae_restrict_iUnion_iff (μ := μ) U P).mpr hP

private theorem norm_sq_eq_of_self_pairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) (he : inner ℝ x x=inner ℝ y y) : ‖x‖^2=‖y‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using he

private theorem strengthen_exists {W : Type*} {P Q L : W→Prop}
    (h : ∃ w,P w∧Q w) (hL : ∀ w,P w→Q w→L w) : ∃ w,P w∧Q w∧L w := by
  obtain ⟨w,hP,hQ⟩ := h
  exact ⟨w,hP,hQ,hL w hP hQ⟩

section Static
variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "Index" => CocycleWeakFlowSetting.Index G c
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "localGauge" => CocycleProperH1Gauge.localGauge G c

omit [T2Space M] in
private theorem native_self_density (F : Curvature G c) (i : Index) :
    (fun y=>CocycleIntrinsicTwoFormL2Space.density G c F F ((chartAt Domain (centers i)).symm y))=ᵐ[
      domainMeasure (patches i).U] fun y=>(1/2 : ℝ)*ManifoldIntrinsicEnergy.tensorNormSq (centers i) y
        (fun a b => CocycleIntrinsicTwoFormL2Space.localValue G c i F y a b) := by
  filter_upwards [(RiemannianPatchAE.ae_iff (patches i)).mp (ae_restrict_of_ae
      (CocycleIntrinsicTwoFormL2Space.density_ae G c F F)),
    CompactBundleL2TensorPairing.local_self_realization (CocycleIntrinsicTwoFormL2Space.orthogonalChanges G c)
      ((CocycleIntrinsicTwoFormL2Space.equivalence G c).symm F).val.val i] with y hd hF
  change (1/2 : ℝ)*CompactBundleL2TensorPairing.density
    ((CocycleIntrinsicTwoFormL2Space.equivalence G c).symm F).val.val
    ((CocycleIntrinsicTwoFormL2Space.equivalence G c).symm F).val.val
    ((chartAt Domain (centers i)).symm y)=_ at hd
  rw [← hd,hF]
  rfl

omit [T2Space M] in
private theorem norm_sq_eq_of_native (R : CocycleProperH1Gauge.Space G c) (F H : Curvature G c)
    (hnative : ∀ i : Index,MetricRoughGaugeLocalEquation.localCurvature G c i
      (localGauge R i).value.val (localGauge R i).value.property F=
        CocycleIntrinsicTwoFormL2Space.localValue G c i H) : ‖F‖^2=‖H‖^2 := by
  have hlocal (i : Index) : ∀ᵐ y∂domainMeasure (patches i).U,
      CocycleIntrinsicTwoFormL2Space.density G c F F ((chartAt Domain (centers i)).symm y)=
        CocycleIntrinsicTwoFormL2Space.density G c H H ((chartAt Domain (centers i)).symm y) := by
    let Q := localGauge R i
    have hco := TensorCurvatureTransfer.conjugate_ae (FixedOrthogonalConjugationInverse.inverseValue Q.value.val)
      (CocycleIntrinsicTwoFormL2Space.localValue G c i F)
      (FixedOrthogonalConjugationInverse.inverse_orthogonal Q.value.val
        (Q.value.property.mono fun _ hx=>G.orthogonal _ hx))
    have he : TensorCurvatureTransfer.conjugate (FixedOrthogonalConjugationInverse.inverseValue Q.value.val)
        (CocycleIntrinsicTwoFormL2Space.localValue G c i F)
        (FixedOrthogonalConjugationInverse.inverse_orthogonal Q.value.val
          (Q.value.property.mono fun _ hx=>G.orthogonal _ hx))=
      CocycleIntrinsicTwoFormL2Space.localValue G c i H := hnative i
    rw [he] at hco
    filter_upwards [native_self_density G c F i,native_self_density G c H i,hco,
      FixedOrthogonalConjugationInverse.inverseValue_ae Q.value.val,Q.value.property] with y hF hH hconj hinv hG
    rw [hF,hH,hconj,hinv]
    exact congrArg (fun z : ℝ=>(1/2 : ℝ)*z)
      (IntrinsicCurvatureGauge.tensorNormSq_action G y (MatrixFiber.transpose (Q.value.val y))
        (G.transpose_mem hG) (CocycleIntrinsicTwoFormL2Space.localValue G c i F y)).symm
  have hglobal : CocycleIntrinsicTwoFormL2Space.density G c F F=ᵐ[RiemannianVolume.volume]
      CocycleIntrinsicTwoFormL2Space.density G c H H :=
    ae_of_cover RiemannianVolume.volume (fun i : Index=>(patches i).region) CompactBundleCover.covers _
      (fun i=>(RiemannianPatchAE.ae_iff (patches i)).mpr (hlocal i))
  apply norm_sq_eq_of_self_pairing
  exact (CocycleIntrinsicTwoFormL2Space.inner_eq_integral G c F F).trans
    ((integral_congr_ae hglobal).trans (CocycleIntrinsicTwoFormL2Space.inner_eq_integral G c H H).symm)

variable {J : Set ℝ} (s : OriginalPrincipalSmoothSourceDifference.Data G c J) (hJ : IsOpen J)
local notation "source" => OriginalSmoothSourceConnection.source G c s hJ
local notation "sourceConnection" => OriginalSmoothSourceConnection.connection G c s hJ
local notation "B" => OriginalSmoothSourceConnection.localPotential G c s

theorem full_native_image_of_action (R : CocycleProperH1Gauge.Space G c) (X : Connection G c)
    {t : ℝ} (ht : t∈J)
    (hAction : CocycleInverseAffineGaugeAction.deviation G c R
      (CocycleInverseAffineGaugeAction.physicalDeviation G c ((setting G c).coefficient X))=
        CocycleSmoothDeviationCoordinates.ambient G c (source t)) (i : Index) :
    MetricRoughGaugeLocalEquation.localConnection G c i (localGauge R i).value.val
      (localGauge R i).derivative (localGauge R i).value.property ((setting G c).coefficient X)=ᵐ[
        domainMeasure (patches i).U] SmoothConnectionGauge.valueField (B i t) := by
  rw [← CocycleInverseAffineGaugeAction.physical_total_potential G c R ((setting G c).coefficient X) i,hAction]
  filter_upwards [CocycleSmoothDeviationCoordinates.total_ae G c (source t) i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y he hy
  rw [he]
  apply PiLp.ext
  intro n
  exact OriginalSmoothSourceConnection.image_eq G c s hJ i ht
    (GlobalSmoothSourceLocalization.compact_within G c i ((patches i).patch_compact hy)) n

theorem native_curvature_of_action (R : CocycleProperH1Gauge.Space G c) (X : Connection G c)
    {t : ℝ} (ht : t∈J)
    (hAction : CocycleInverseAffineGaugeAction.deviation G c R
      (CocycleInverseAffineGaugeAction.physicalDeviation G c ((setting G c).coefficient X))=
        CocycleSmoothDeviationCoordinates.ambient G c (source t)) (i : Index) :
    MetricRoughGaugeLocalEquation.localCurvature G c i (localGauge R i).value.val
      (localGauge R i).value.property ((setting G c).curvature X)=
        CocycleIntrinsicTwoFormL2Space.localValue G c i ((setting G c).curvature (sourceConnection t)) := by
  let Q := localGauge R i
  have hB (n : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y=>B i t y n) (GlobalSmoothSourceLocalization.domain G c i) :=
    (OriginalSmoothSourceConnection.localPotential_joint G c s i n).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy=>⟨ht,hy⟩)
  have he := CompactRoughFrameSmoothImage.local_curvature_ae G c i Q.value.val Q.derivative Q.value.property X
    Q.weak_gradient (GlobalSmoothSourceLocalization.domain_open G c i)
    (GlobalSmoothSourceLocalization.compact_within G c i) (B i t) hB
    (full_native_image_of_action G c s hJ R X ht hAction i)
  exact Lp.ext (he.trans (OriginalSmoothSourceConnection.native_curvature_ae G c s hJ i ht).symm)

theorem curvature_norm_sq_of_action (R : CocycleProperH1Gauge.Space G c) (X : Connection G c)
    {t : ℝ} (ht : t∈J)
    (hAction : CocycleInverseAffineGaugeAction.deviation G c R
      (CocycleInverseAffineGaugeAction.physicalDeviation G c ((setting G c).coefficient X))=
        CocycleSmoothDeviationCoordinates.ambient G c (source t)) :
    ‖(setting G c).curvature X‖^2=‖(setting G c).curvature (sourceConnection t)‖^2 :=
  norm_sq_eq_of_native G c R ((setting G c).curvature X) ((setting G c).curvature (sourceConnection t))
    (fun i=>native_curvature_of_action G c s hJ R X ht hAction i)

end Static

section Original
variable {rank : ℕ} {M Z ι A κ : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [TopologicalSpace Z] [Fintype A]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "Index" => CocycleWeakFlowSetting.Index G c
variable
  [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  (atlas : PrincipalAtlasFiniteRefinement.Atlas G (PrincipalBundleAtlas.cocycle G proj d) A)
  (B0 : ∀ x : M,CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d) x)
  (hB0 : ∀ᵐ x∂RiemannianVolume.volume,(show MatrixFiber rank from B0 x)∈G.carrier)
  (z0 : ∀ l : A,WeakSobolevClosed.weakGraph (rank := rank) (atlas.patches l).U)
  (hz0 : ∀ l : A,MatrixH1Restriction.value (atlas.patches l).U (z0 l)
    =ᵐ[domainMeasure (atlas.patches l).U] fun y=>
      ((CocycleAdjointBundles.ambientCore G (PrincipalBundleAtlas.cocycle G proj d)).localTriv
        (atlas.frameIndex l)).continuousLinearMapAt ℝ ((chartAt Domain (atlas.centers l)).symm y)
          (B0 ((chartAt Domain (atlas.centers l)).symm y)))
  (Fn : ℕ→PrincipalGaugeOriginalClassification.Automorphism G proj d)
  (hFn : ∀ n,PrincipalGaugeSmoothRealization.Smooth G proj d (Fn n))
  (z : ∀ l : A,ℕ→WeakSobolevClosed.weakGraph (rank := rank) (atlas.patches l).U)
  (hz : ∀ l : A,∀ n,MatrixH1Restriction.value (atlas.patches l).U (z l n)
    =ᵐ[domainMeasure (atlas.patches l).U] fun y=>PrincipalGaugeSmoothRealization.coefficient G proj d (Fn n)
      (atlas.frameIndex l) ((chartAt Domain (atlas.centers l)).symm y))
  (hH1 : ∀ l : A,Tendsto (z l) atTop (𝓝 (z0 l)))
  {J : Set ℝ} (s : OriginalPrincipalSmoothSourceDifference.Data G (PrincipalBundleAtlas.cocycle G proj d) J)
  (hJ : IsOpen J)
local notation "source" => OriginalSmoothSourceConnection.source G c s hJ
local notation "sourceConnection" => OriginalSmoothSourceConnection.connection G c s hJ
local notation "Q" => fun R i=>CocycleProperH1Gauge.localGauge G c R i

omit [Fintype A]
  [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
include hB0 hz0 in
/-- A literal ORIGINAL total equation forces intrinsic curvature-energy
equality for the SAME represented original H1 gauge. -/
theorem curvature_norm_sq_of_original_total
    (R : CocycleProperH1Gauge.Space G (PrincipalBundleAtlas.cocycle G proj d))
    (hR : ∀ᵐ x∂RiemannianVolume.volume,CocycleProperH1Gauge.representative G c R x=B0 x)
    (X : Connection G (PrincipalBundleAtlas.cocycle G proj d)) {t : ℝ} (ht : t∈J)
    (he : OriginalGaugeAffineCoordinates.TotalEquation G proj d atlas z0
      (CocycleInverseAffineGaugeAction.physicalDeviation G c ((setting G c).coefficient X))
      (CocycleSmoothDeviationCoordinates.ambient G c (source t))) :
    ‖(setting G c).curvature X‖^2=‖(setting G c).curvature (sourceConnection t)‖^2 := by
  have hAction := OriginalGaugeAffineAction.deviation_eq G proj d atlas B0 hB0 R hR z0 hz0
    (CocycleInverseAffineGaugeAction.physicalDeviation G c ((setting G c).coefficient X))
    (CocycleSmoothDeviationCoordinates.ambient G c (source t)) he
  exact curvature_norm_sq_of_action G c s hJ R X ht hAction

include hB0 hz0 hFn hz hH1 in
/-- The PARTICULAR original smooth H1 approximation constructs ONE proper
H1 gauge representing the given original AE section. Every supplied
literal ORIGINAL total equation yields equality of the actual intrinsic
curvature energies. No Model or energy/norm identity is assumed. -/
theorem exists_representing_curvature_energies
    (X : κ→Connection G (PrincipalBundleAtlas.cocycle G proj d)) (τ : κ→ℝ)
    (ht : ∀ k,τ k∈J)
    (he : ∀ k,OriginalGaugeAffineCoordinates.TotalEquation G proj d atlas z0
      (CocycleInverseAffineGaugeAction.physicalDeviation G c ((setting G c).coefficient (X k)))
      (CocycleSmoothDeviationCoordinates.ambient G c (source (τ k)))) :
    ∃ R : CocycleProperH1Gauge.Space G c,
      (∀ᵐ x∂RiemannianVolume.volume,CocycleProperH1Gauge.representative G c R x=B0 x) ∧
      Tendsto (fun n=>CocycleGaugeIntrinsicCompletion.pairEnergy G c
        (PrincipalGaugeSmoothRealization.realization G proj d (Fn n) (hFn n)) R) atTop (𝓝 0) ∧
      ∀ k,‖(setting G c).curvature (X k)‖^2=
        ‖(setting G c).curvature (sourceConnection (τ k))‖^2 := by
  apply strengthen_exists (PrincipalGaugeOriginalAEH1Realization.exists_representing_limit G proj d atlas
    B0 hB0 z0 hz0 Fn hFn z hz hH1)
  intro R hR _ k
  exact curvature_norm_sq_of_original_total G proj d atlas B0 hB0 z0 hz0 s hJ
    R hR (X k) (ht k) (he k)

end Original
end
end YangMillsUniqueness.Geometry.OriginalGaugeIntrinsicCurvatureEnergy
