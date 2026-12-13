import YangMillsUniqueness.Geometry.OriginalGaugeAffineAction
import YangMillsUniqueness.Geometry.OriginalSmoothSourceTotalCoordinates
import YangMillsUniqueness.Geometry.OriginalSmoothSourceConnection
import YangMillsUniqueness.Geometry.MetricRoughGaugeLocalEquation
import YangMillsUniqueness.Gauge.CompactLocalSmoothConnection

/-! Genuine weak curvature of the ORIGINAL rough fixed-gauge pullback is
constructed from RAW physical L2 coefficients. No admitted physical
finite-curvature connection, physical H1 or curvature contract is input. -/
namespace YangMillsUniqueness.Geometry.OriginalGaugeNativeWeakCurvature
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment WeakExterior ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

section Native
variable {rank : ℕ} {M ι : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {J : Set ℝ} (s : OriginalPrincipalSmoothSourceDifference.Data G c J) (hJ : IsOpen J)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "source" => OriginalSmoothSourceConnection.source G c s hJ
local notation "B" => OriginalSmoothSourceConnection.localPotential G c s
local notation "Q" => CocycleProperH1Gauge.localGauge G c

/-- The actual native physical curvature is the fixed rough gauge's
forward conjugate Sᵀ F_source S, genuinely constructed in L2. -/
def nativeCurvature (R : CocycleProperH1Gauge.Space G c) (i : Index G c)
    {t : ℝ} (ht : t∈J) : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (patches i).U) :=
  TensorCurvatureTransfer.conjugate (Q R i).value.val (OriginalSmoothSourceConnection.curvatureClass G c s i ht)
    ((Q R i).value.property.mono fun _ hx=>G.orthogonal _ hx)

/-- Full reference plus RAW physical coefficient transforms to the
SAME given source potential; no physical curvature is used. -/
theorem full_native_image_of_action (R : CocycleProperH1Gauge.Space G c) (a : Coefficient G c)
    {t : ℝ} (ht : t∈J)
    (hAction : CocycleInverseAffineGaugeAction.deviation G c R
      (CocycleInverseAffineGaugeAction.physicalDeviation G c a)=
        CocycleSmoothDeviationCoordinates.ambient G c (source t)) (i : Index G c) :
    MetricRoughGaugeLocalEquation.localConnection G c i (Q R i).value.val
      (Q R i).derivative (Q R i).value.property a=ᵐ[domainMeasure (patches i).U]
        SmoothConnectionGauge.valueField (B i t) := by
  rw [←CocycleInverseAffineGaugeAction.physical_total_potential G c R a i,hAction]
  filter_upwards [CocycleSmoothDeviationCoordinates.total_ae G c (source t) i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y he hy
  rw [he]
  apply PiLp.ext
  intro n
  exact OriginalSmoothSourceConnection.image_eq G c s hJ i ht
    (GlobalSmoothSourceLocalization.compact_within G c i ((patches i).patch_compact hy)) n

/-- The weak curvature graph of the GIVEN raw native coefficient is
constructed directly from locally smooth source data and fixed H1 S.
There is no physical finite-curvature admission or graph premise. -/
theorem native_weakCurvature_of_action (R : CocycleProperH1Gauge.Space G c) (a : Coefficient G c)
    {t : ℝ} (ht : t∈J)
    (hAction : CocycleInverseAffineGaugeAction.deviation G c R
      (CocycleInverseAffineGaugeAction.physicalDeviation G c a)=
        CocycleSmoothDeviationCoordinates.ambient G c (source t)) (i : Index G c) :
    WeakCurvature (patches i).U (GeometricLocalConnection.connection G c i a)
      (nativeCurvature G c s R i ht) := by
  let S := (Q R i).value.val
  let D := (Q R i).derivative
  have ho : ∀ᵐ y∂domainMeasure (patches i).U,S y*MatrixFiber.transpose (S y)=1 :=
    (Q R i).value.property.mono fun _ hx=>G.orthogonal _ hx
  have hB (n : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y=>B i t y n) (GlobalSmoothSourceLocalization.domain G c i) :=
    (OriginalSmoothSourceConnection.localPotential_joint G c s i n).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy=>⟨ht,hy⟩)
  let C := CompactLocalSmoothConnection.value (patches i).open_patch (patches i).compact (patches i).patch_compact
    (GlobalSmoothSourceLocalization.domain_open G c i) (GlobalSmoothSourceLocalization.compact_within G c i)
    (B i t) hB
  have hCa : C=ᵐ[domainMeasure (patches i).U] SmoothConnectionGauge.valueField (B i t) :=
    CompactLocalSmoothConnection.value_ae (patches i).open_patch (patches i).compact (patches i).patch_compact
      (GlobalSmoothSourceLocalization.domain_open G c i) (GlobalSmoothSourceLocalization.compact_within G c i)
      (B i t) hB
  have hImage : OpenGaugeConnectionPreimage.connection S D ho (GeometricLocalConnection.connection G c i a)=C :=
    Lp.ext ((full_native_image_of_action G c s hJ R a ht hAction i).trans hCa.symm)
  have hA := OpenGaugeConnectionPreimage.transformed_connection S D ho (GeometricLocalConnection.connection G c i a)
  rw [hImage] at hA
  have hc := CompactLocalSmoothConnection.weakCurvature_gauged (patches i).open_patch (patches i).compact
    (patches i).patch_compact (GlobalSmoothSourceLocalization.domain_open G c i)
    (GlobalSmoothSourceLocalization.compact_within G c i) (B i t) hB S D (Q R i).weak_gradient ho
  change WeakCurvature (patches i).U (OpenGaugeTestCovariance.transformedConnection S D ho C)
    (nativeCurvature G c s R i ht) at hc
  rw [hA] at hc
  exact hc
end Native

section Original
variable {rank : ℕ} {M Z ι A : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [TopologicalSpace Z]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
variable (atlas : PrincipalAtlasFiniteRefinement.Atlas G (PrincipalBundleAtlas.cocycle G proj d) A)
  (B0 : ∀ x : M,CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d) x)
  (hB0 : ∀ᵐ x∂RiemannianVolume.volume,(show MatrixFiber rank from B0 x)∈G.carrier)
  (R : CocycleProperH1Gauge.Space G (PrincipalBundleAtlas.cocycle G proj d))
  (hR : ∀ᵐ x∂RiemannianVolume.volume,
    CocycleProperH1Gauge.representative G (PrincipalBundleAtlas.cocycle G proj d) R x=B0 x)
  (g0 : ∀ j : A,WeakSobolevClosed.weakGraph (rank := rank) (atlas.patches j).U)
  (hg0 : ∀ j,MatrixH1Restriction.value (atlas.patches j).U (g0 j)
    =ᵐ[domainMeasure (atlas.patches j).U] fun y=>
      ((CocycleAdjointBundles.ambientCore G (PrincipalBundleAtlas.cocycle G proj d)).localTriv
        (atlas.frameIndex j)).continuousLinearMapAt ℝ ((chartAt Domain (atlas.centers j)).symm y)
          (B0 ((chartAt Domain (atlas.centers j)).symm y)))
  {J : Set ℝ} (s : OriginalPrincipalSmoothSourceDifference.Data G (PrincipalBundleAtlas.cocycle G proj d) J)
  (hJ : IsOpen J) (a : Coefficient G (PrincipalBundleAtlas.cocycle G proj d)) {t : ℝ}
local notation "source" => OriginalSmoothSourceConnection.source G c s hJ

/-- Literal ORIGINAL full fixed-S0 relation for a raw physical L2
coefficient. No global action or physical curvature field is supplied. -/
def OriginalEquation : Prop := ∀ j,∀ᵐ y∂domainMeasure (atlas.patches j).U,∀ n : Fin 4,
    s.potential t (atlas.frameIndex j) ((chartAt Domain (atlas.centers j)).symm y)
        (frame (atlas.centers j) ((chartAt Domain (atlas.centers j)).symm y) n)=
      MatrixH1Restriction.value (atlas.patches j).U (g0 j) y*
        (OriginalPrincipalReference.potential G c (atlas.frameIndex j) (atlas.centers j) y n+
          OriginalGaugeAffineCoordinates.coefficient G proj d (atlas.frameIndex j) (atlas.centers j)
            (CocycleInverseAffineGaugeAction.physicalDeviation G c a) y n)*
          MatrixFiber.transpose (MatrixH1Restriction.value (atlas.patches j).U (g0 j) y)-
      MatrixH1Restriction.gradient (atlas.patches j).U (g0 j) y n*
        MatrixFiber.transpose (MatrixH1Restriction.value (atlas.patches j).U (g0 j) y)

/-- Full source coordinates identify the literal original relation with
the actual original total equation, before any physical admission. -/
theorem original_total_equation (ht : t∈J) (he : OriginalEquation G proj d atlas g0 s a (t := t)) :
    OriginalGaugeAffineCoordinates.TotalEquation G proj d atlas g0
      (CocycleInverseAffineGaugeAction.physicalDeviation G c a)
      (CocycleSmoothDeviationCoordinates.ambient G c (source t)) := by
  intro j
  filter_upwards [he j,OriginalSmoothSourceTotalCoordinates.total_potential_ae G proj d s hJ
    (atlas.frameIndex j) (atlas.centers j) (atlas.patches j) (atlas.closed_frame j) ht] with y he hs
  intro n
  exact (hs n).trans (he n)

include hB0 hR hg0 hJ in
/-- The faithful fixed-S0 original equation DERIVES the weak curvature
of every actual canonical native raw coefficient with the SAME source.
No Connection, Model, PDE, norm limit or physical H1 is assumed. -/
theorem native_weakCurvature_of_original_total (ht : t∈J)
    (he : OriginalEquation G proj d atlas g0 s a (t := t)) (i : Index G c) :
    WeakCurvature (CompactBundleCover.patches i).U (GeometricLocalConnection.connection G c i a)
      (nativeCurvature G c s R i ht) := by
  have hAction := OriginalGaugeAffineAction.deviation_eq G proj d atlas B0 hB0 R hR g0 hg0
    (CocycleInverseAffineGaugeAction.physicalDeviation G c a)
    (CocycleSmoothDeviationCoordinates.ambient G c (source t))
    (original_total_equation G proj d atlas g0 s hJ a ht he)
  exact native_weakCurvature_of_action G c s hJ R a ht hAction i
include hB0 hR hg0 hJ in
/-- The exact raw coordinate weak graph required by
CocycleCurvatureGraphLift.HasWeakCurvature is a derived conclusion. -/
theorem native_graph_of_original_total (ht : t∈J)
    (he : OriginalEquation G proj d atlas g0 s a (t := t)) (i : Index G c) :
    WeakCurvature (CompactBundleCover.patches i).U
      (BundleFiniteCurvatureConnection.localConnection G (CocycleCanonicalFrames.frameData G c) i
        ((CocycleIntrinsicL2Space.equivalence G c).symm a))
      (nativeCurvature G c s R i ht) :=
  (native_weakCurvature_of_original_total G proj d atlas B0 hB0 R hR g0 hg0 s hJ a ht he i).congr
    (GeometricLocalConnection.connection_ae G c i a) (Filter.Eventually.of_forall fun _=>rfl)

end Original
end
end YangMillsUniqueness.Geometry.OriginalGaugeNativeWeakCurvature
