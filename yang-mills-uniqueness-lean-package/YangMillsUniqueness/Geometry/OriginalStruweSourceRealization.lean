import YangMillsUniqueness.Geometry.OriginalGaugeAffineAction
import YangMillsUniqueness.Geometry.PositiveTimeSmoothLieSource
import YangMillsUniqueness.Geometry.OriginalSmoothSourceCoordinates
import YangMillsUniqueness.Geometry.GlobalSourceWeightedRealization
import YangMillsUniqueness.Geometry.OriginalPrincipalSmoothSourceDifference

/-! A genuine original H1 gauge approximation, actual joint smooth
global source field, and literal ORIGINAL total-potential equation
construct the existing global source witness. Its global action and
canonical target H1 are conclusions. -/
namespace YangMillsUniqueness.Geometry.OriginalStruweSourceRealization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
variable {rank : ℕ} {M Z ι A : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [TopologicalSpace Z]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
variable (atlas : PrincipalAtlasFiniteRefinement.Atlas G (PrincipalBundleAtlas.cocycle G proj d) A)
  (z0 : ∀ l : A,WeakSobolevClosed.weakGraph (rank := rank) (atlas.patches l).U)
  {T : ℝ} {zInitial : Initial G (PrincipalBundleAtlas.cocycle G proj d)}
  (u : Model.StruweTemporalSolution (setting G (PrincipalBundleAtlas.cocycle G proj d)) zInitial T)
  (V : ℝ→∀ x : M,TangentSpace I x→L[ℝ] CocycleCanonicalFrames.Ambient G
    (PrincipalBundleAtlas.cocycle G proj d) x)

/-- The actual ORIGINAL total source potential equals the inverse gauge
action of the actual physical total potential. No global action identity
or canonical weak derivative is used in this input. -/
def OriginalEquation : Prop := ∀ t∈Ioo 0 T,∀ l : A,
  ∀ᵐ x ∂domainMeasure (atlas.patches l).U,∀ n : Fin 4,
    OriginalPrincipalReference.potential G c (atlas.frameIndex l) (atlas.centers l) x n+
      BundleOneFormCoordinates.coefficients (OriginalPrincipalReference.frame G c (atlas.frameIndex l))
        (atlas.centers l) (V t) x n=
    MatrixH1Restriction.value (atlas.patches l).U (z0 l) x*
      (OriginalPrincipalReference.potential G c (atlas.frameIndex l) (atlas.centers l) x n+
        OriginalGaugeAffineCoordinates.coefficient G proj d (atlas.frameIndex l) (atlas.centers l)
          (CocycleInverseAffineGaugeAction.physicalDeviation G c ((setting G c).coefficient (u.connection t))) x n)*
      MatrixFiber.transpose (MatrixH1Restriction.value (atlas.patches l).U (z0 l) x)-
    MatrixH1Restriction.gradient (atlas.patches l).U (z0 l) x n*
      MatrixFiber.transpose (MatrixH1Restriction.value (atlas.patches l).U (z0 l) x)

variable (hV : PositiveTimeSmoothLieSource.JointField G (PrincipalBundleAtlas.cocycle G proj d) V (Ioo 0 T))
  (hLie : ∀ t∈Ioo 0 T,∀ x : M,∀ v : TangentSpace I x,V t x v∈AdjointLieFiber.fiber G x)
local notation "ψ" => PositiveTimeSmoothLieSource.source G c V (Ioo 0 T) hV hLie

omit [T2Space M] in
include hV hLie in
private theorem original_source_ae {t : ℝ} (ht : t∈Ioo 0 T) (l : A) :
    ∀ᵐ x ∂domainMeasure (atlas.patches l).U,∀ n : Fin 4,
      OriginalGaugeAffineCoordinates.coefficient G proj d (atlas.frameIndex l) (atlas.centers l)
        (CocycleSmoothDeviationCoordinates.ambient G c (ψ t)) x n=
      BundleOneFormCoordinates.coefficients (OriginalPrincipalReference.frame G c (atlas.frameIndex l))
        (atlas.centers l) (V t) x n := by
  have h := OriginalSmoothSourceCoordinates.original_coefficients_ae G c (ψ t)
    (atlas.frameIndex l) (atlas.centers l) (atlas.patches l)
  rw [PositiveTimeSmoothLieSource.source_value G c V (Ioo 0 T) hV hLie ht] at h
  exact h

include hV hLie in
theorem total_equation (he : OriginalEquation G proj d atlas z0 u V) {t : ℝ} (ht : t∈Ioo 0 T) :
    OriginalGaugeAffineCoordinates.TotalEquation G proj d atlas z0
      (CocycleInverseAffineGaugeAction.physicalDeviation G c ((setting G c).coefficient (u.connection t)))
      (CocycleSmoothDeviationCoordinates.ambient G c (ψ t)) := by
  intro l
  filter_upwards [he t ht l,original_source_ae G proj d atlas V hV hLie ht l] with x he hψ
  intro n
  exact (congrArg (fun C : MatrixFiber rank=>
    OriginalPrincipalReference.potential G c (atlas.frameIndex l) (atlas.centers l) x n+C) (hψ n)).trans (he n)

variable [Fintype A]
  [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  (B : ∀ x : M,CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d) x)
  (hB : ∀ᵐ x ∂RiemannianVolume.volume,(show MatrixFiber rank from B x)∈G.carrier)
  (hz0 : ∀ l : A,MatrixH1Restriction.value (atlas.patches l).U (z0 l)
    =ᵐ[domainMeasure (atlas.patches l).U] fun y=>
      ((CocycleAdjointBundles.ambientCore G (PrincipalBundleAtlas.cocycle G proj d)).localTriv
        (atlas.frameIndex l)).continuousLinearMapAt ℝ ((chartAt Domain (atlas.centers l)).symm y)
          (B ((chartAt Domain (atlas.centers l)).symm y)))
  (F : ℕ→PrincipalGaugeOriginalClassification.Automorphism G proj d)
  (hF : ∀ n,PrincipalGaugeSmoothRealization.Smooth G proj d (F n))
  (z : ∀ l : A,ℕ→WeakSobolevClosed.weakGraph (rank := rank) (atlas.patches l).U)
  (hz : ∀ l : A,∀ n,MatrixH1Restriction.value (atlas.patches l).U (z l n)
    =ᵐ[domainMeasure (atlas.patches l).U] fun y=>PrincipalGaugeSmoothRealization.coefficient G proj d (F n)
      (atlas.frameIndex l) ((chartAt Domain (atlas.centers l)).symm y))
  (hH1 : ∀ l : A,Tendsto (z l) atTop (𝓝 (z0 l)))

include hB hz0 hz hH1 hF hV hLie in
/-- ONE global witness is constructed from the literal original class
data. It has the SAME genuine positive-time source, and its global action
identity and canonical H1 gauge are derived rather than supplied. -/
theorem exists_witness (he : OriginalEquation G proj d atlas z0 u V) :
    ∃ U : GlobalSourceWeightedRealization.Witness G c u,
      (∀ᵐ x ∂RiemannianVolume.volume,CocycleProperH1Gauge.representative G c U.gauge x=B x) ∧
      U.source=ψ ∧
      Tendsto (fun n=>CocycleGaugeIntrinsicCompletion.pairEnergy G c
        (PrincipalGaugeSmoothRealization.realization G proj d (F n) (hF n)) U.gauge) atTop (𝓝 0) := by
  obtain ⟨R,hR,hE,hSource⟩ := OriginalGaugeAffineAction.exists_representing_actions G proj d atlas B hB
    z0 hz0 F hF z hz hH1
    (fun t : Ioo 0 T=>CocycleInverseAffineGaugeAction.physicalDeviation G c
      ((setting G c).coefficient (u.connection t.val)))
    (fun t : Ioo 0 T=>CocycleSmoothDeviationCoordinates.ambient G c (ψ t.val))
    (fun t=>total_equation G proj d atlas z0 u V hV hLie he t.property)
  let U : GlobalSourceWeightedRealization.Witness G c u :=
    ⟨R,ψ,fun t ht=>hSource ⟨t,ht⟩,PositiveTimeSmoothLieSource.source_joint G c V (Ioo 0 T) hV hLie⟩
  exact ⟨U,hR,rfl,hE⟩

/-- The literal ORIGINAL inverse gauge relation with the GIVEN smooth
principal connection's FULL total potentials on the left. -/
def PrincipalEquation (s : OriginalPrincipalSmoothSourceDifference.Data G c (Ioo 0 T)) : Prop :=
  ∀ t∈Ioo 0 T,∀ l : A,∀ᵐ x ∂domainMeasure (atlas.patches l).U,∀ n : Fin 4,
    s.potential t (atlas.frameIndex l) ((chartAt Domain (atlas.centers l)).symm x)
      (frame (atlas.centers l) ((chartAt Domain (atlas.centers l)).symm x) n)=
    MatrixH1Restriction.value (atlas.patches l).U (z0 l) x*
      (OriginalPrincipalReference.potential G c (atlas.frameIndex l) (atlas.centers l) x n+
        OriginalGaugeAffineCoordinates.coefficient G proj d (atlas.frameIndex l) (atlas.centers l)
          (CocycleInverseAffineGaugeAction.physicalDeviation G c ((setting G c).coefficient (u.connection t))) x n)*
      MatrixFiber.transpose (MatrixH1Restriction.value (atlas.patches l).U (z0 l) x)-
    MatrixH1Restriction.gradient (atlas.patches l).U (z0 l) x n*
      MatrixFiber.transpose (MatrixH1Restriction.value (atlas.patches l).U (z0 l) x)

/-- The SAME given principal connection's genuine global difference,
packaged only on its open positive-time interval. -/
def principalSource (s : OriginalPrincipalSmoothSourceDifference.Data G c (Ioo 0 T)) : ℝ→Test G c :=
  PositiveTimeSmoothLieSource.source G c (OriginalPrincipalSmoothSourceDifference.field G c s)
    (Ioo 0 T) (OriginalPrincipalSmoothSourceDifference.field_joint G c s isOpen_Ioo)
    (fun _t ht x v=>OriginalPrincipalSmoothSourceDifference.field_lie G c s ht x v)

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [MeasurableSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
theorem principal_source_value (s : OriginalPrincipalSmoothSourceDifference.Data G c (Ioo 0 T))
    {t : ℝ} (ht : t∈Ioo 0 T) :
    (principalSource G proj d s t).oneForm=OriginalPrincipalSmoothSourceDifference.field G c s t :=
  PositiveTimeSmoothLieSource.source_value G c (OriginalPrincipalSmoothSourceDifference.field G c s)
    (Ioo 0 T) (OriginalPrincipalSmoothSourceDifference.field_joint G c s isOpen_Ioo)
    (fun _t ht x v=>OriginalPrincipalSmoothSourceDifference.field_lie G c s ht x v) ht

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [MeasurableSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
/-- The constructed local smooth image is literally the GIVEN full
principal source potential, including every reference component. -/
theorem principal_source_image (s : OriginalPrincipalSmoothSourceDifference.Data G c (Ioo 0 T))
    (i : Index G c) {t : ℝ} (ht : t∈Ioo 0 T) {y : Domain}
    (hy : y∈GlobalSmoothSourceLocalization.domain G c i) (n : Fin 4) :
    CocycleSmoothDeviationCoordinates.image G c (principalSource G proj d s t) i y n=
      s.potential t (CocycleCanonicalFrames.frameIndex G c i)
        ((chartAt Domain (CompactBundleCover.centers i)).symm y)
        (frame (CompactBundleCover.centers i) ((chartAt Domain (CompactBundleCover.centers i)).symm y) n) := by
  change BundleFiniteCurvatureConnection.reference G (CocycleCanonicalFrames.frameData G c) i y n+
    BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i) (CompactBundleCover.centers i)
      (principalSource G proj d s t).oneForm y n=_
  rw [principal_source_value G proj d s ht]
  have h := OriginalPrincipalSmoothSourceDifference.field_coefficients G c s ht
    (CocycleCanonicalFrames.frameIndex G c i) (CompactBundleCover.centers i) hy n
  have hr : BundleFiniteCurvatureConnection.reference G (CocycleCanonicalFrames.frameData G c) i y n=
      OriginalPrincipalReference.potential G c (CocycleCanonicalFrames.frameIndex G c i)
        (CompactBundleCover.centers i) y n :=
    (OriginalPrincipalReference.canonical_potential G c i (CompactBundleCover.centers i) y n).symm
  change BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i) (CompactBundleCover.centers i)
    (OriginalPrincipalSmoothSourceDifference.field G c s t) y n=_ at h
  rw [hr,h]
  abel

omit [Fintype A]
  [MeasurableSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
theorem principal_equation_to_original
    (s : OriginalPrincipalSmoothSourceDifference.Data G c (Ioo 0 T))
    (he : PrincipalEquation G proj d atlas z0 u s) :
    OriginalEquation G proj d atlas z0 u (OriginalPrincipalSmoothSourceDifference.field G c s) := by
  intro t ht l
  filter_upwards [he t ht l,ae_restrict_mem (atlas.patches l).open_patch.measurableSet] with y he hy
  intro n
  have htarget := (atlas.patches l).patch_target hy
  have hframe := atlas.closed_frame l ((atlas.patches l).patch_compact hy)
  have hs : y∈SmoothBundleFrame.source (OriginalPrincipalReference.frame G c (atlas.frameIndex l))
      (OriginalPrincipalReference.frame G c (atlas.frameIndex l)) (atlas.centers l) :=
    ⟨(chartAt Domain (atlas.centers l)).symm y,
      ⟨(chartAt Domain (atlas.centers l)).map_target htarget,hframe,hframe⟩,
      (chartAt Domain (atlas.centers l)).right_inv htarget⟩
  have h := OriginalPrincipalSmoothSourceDifference.field_coefficients G c s ht
    (atlas.frameIndex l) (atlas.centers l) hs n
  calc
    _ = s.potential t (atlas.frameIndex l) ((chartAt Domain (atlas.centers l)).symm y)
        (frame (atlas.centers l) ((chartAt Domain (atlas.centers l)).symm y) n) := by rw [h];abel
    _ = _ := he n

include hB hz0 hz hH1 hF in
/-- Original smooth principal connection data, the PARTICULAR original
matrix-H1 approximation and its literal total gauge relation construct
the retained global source witness. No source_eq or local Orbit input. -/
theorem exists_witness_of_principal_source
    (s : OriginalPrincipalSmoothSourceDifference.Data G c (Ioo 0 T))
    (he : PrincipalEquation G proj d atlas z0 u s) :
    ∃ U : GlobalSourceWeightedRealization.Witness G c u,
      (∀ᵐ x ∂RiemannianVolume.volume,CocycleProperH1Gauge.representative G c U.gauge x=B x) ∧
      U.source=principalSource G proj d s ∧
      Tendsto (fun n=>CocycleGaugeIntrinsicCompletion.pairEnergy G c
        (PrincipalGaugeSmoothRealization.realization G proj d (F n) (hF n)) U.gauge) atTop (𝓝 0) :=
  exists_witness G proj d atlas z0 u (OriginalPrincipalSmoothSourceDifference.field G c s)
    (OriginalPrincipalSmoothSourceDifference.field_joint G c s isOpen_Ioo)
    (fun _t ht x v=>OriginalPrincipalSmoothSourceDifference.field_lie G c s ht x v)
    B hB hz0 F hF z hz hH1 (principal_equation_to_original G proj d atlas z0 u s he)

end
end YangMillsUniqueness.Geometry.OriginalStruweSourceRealization
