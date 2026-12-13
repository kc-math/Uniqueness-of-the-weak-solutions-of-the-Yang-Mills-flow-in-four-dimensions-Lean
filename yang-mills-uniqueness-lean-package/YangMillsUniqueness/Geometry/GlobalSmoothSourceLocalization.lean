import YangMillsUniqueness.Geometry.CocycleSmoothDeviationCoordinates
import YangMillsUniqueness.Geometry.BundleOneFormJointCoordinates
import YangMillsUniqueness.Geometry.GeometricFiniteTemporalCutoffCover
import YangMillsUniqueness.Model.StruweTemporalPrefix

/-! An actual GLOBAL proper-gauge identity and genuinely smooth global
source give the SAME local smooth orbit and joint image. The local
gauge equation is derived, not a compatibility hypothesis. Prefixes
remain below the original open upper smoothness endpoint. -/
namespace YangMillsUniqueness.Geometry.GlobalSmoothSourceLocalization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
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
local notation "Parent" => Index G c
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "datum" => CocycleCanonicalFrames.frameData G c
local notation "partition" => CompactReferenceDerivative.partition (rank := rank) (E := AmbientFiber)
local notation "subordinate" => CompactReferenceDerivative.partition_frames (rank := rank) (E := AmbientFiber)
local notation "totalImage" => CocycleSmoothDeviationCoordinates.image G c

def domain (i : Parent) : Set Domain := SmoothBundleFrame.source (frames i) (frames i) (centers i)

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem domain_open (i : Parent) : IsOpen (domain G c i) := SmoothBundleFrame.source_open _ _ _

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem compact_within (i : Parent) : (patches i).K⊆domain G c i :=
  BundleFiniteCurvatureConnection.compact_reference_domain i

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem image_smooth (ψ : Test G c) (i : Parent) (a : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => totalImage ψ i y a) (domain G c i) :=
  (PrincipalReferenceSmooth.potential datum partition subordinate i (centers i) a).add
    (SmoothLieBundleTest.coordinates_smooth G ψ (centers i) (frames i) a)

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem image_lie (ψ : Test G c) (i : Parent) {y : Domain} (hy : y∈domain G c i) (a : Fin 4) :
    totalImage ψ i y a∈G.lie := by
  have hf := (SmoothBundleFrame.source_frames (frames i) (frames i) (centers i) hy).1
  have hl := (AdjointLieFiber.mem_iff G datum i hf _).mp
    (ψ.lie ((chartAt Domain (centers i)).symm y) (frame (centers i) ((chartAt Domain (centers i)).symm y) a))
  exact G.lie.add_mem (CompactPrincipalReference.potential_mem_lie G datum i (centers i) hy a) hl

/-- Genuine GLOBAL spacetime smoothness in the actual Hom bundle. -/
def Joint (ψ : ℝ → Test G c) (timeSet : Set ℝ) : Prop :=
  ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
    (I.prod (modelWithCornersSelf ℝ (Domain →L[ℝ] MatrixFiber rank))) (⊤ : ℕ∞)
    (fun z : ℝ×M => (⟨z.2,(ψ z.1).oneForm z.2⟩ : TotalSpace (Domain →L[ℝ] MatrixFiber rank)
      (fun x => TangentSpace I x →L[ℝ] AmbientFiber x))) (timeSet×ˢ(univ : Set M))

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem joint_image (ψ : ℝ → Test G c) (timeSet : Set ℝ) (hψ : Joint G c ψ timeSet)
    (i : Parent) (a : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => totalImage (ψ z.1) i z.2 a) (timeSet×ˢdomain G c i) := by
  have href : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ×Domain => CompactPrincipalReference.potential G datum i (centers i) z.2 a)
      (timeSet×ˢdomain G c i) :=
    (PrincipalReferenceSmooth.potential datum partition subordinate i (centers i) a).comp contDiffOn_snd (fun _ hz => hz.2)
  have hcoord := BundleOneFormJointCoordinates.coefficients_smooth (frames i) (centers i)
    (fun t => (ψ t).oneForm)
    (hψ.mono (show timeSet×ˢ((chartAt Domain (centers i)).source∩(frames i).baseSet)⊆timeSet×ˢ(univ : Set M) from
      fun z hz => ⟨hz.1,mem_univ z.2⟩)) Subset.rfl
    (SmoothBundleFrame.source_target (frames i) (frames i) (centers i))
    (fun y hy => ⟨(chartAt Domain (centers i)).map_target
      (SmoothBundleFrame.source_target (frames i) (frames i) (centers i) hy),
      (SmoothBundleFrame.source_frames (frames i) (frames i) (centers i) hy).1⟩) a
  exact href.add hcoord

theorem local_equation_of_global_identity (S : CocycleProperH1Gauge.Space G c)
    (a : Coefficient G c) (ψ : Test G c)
    (heq : CocycleInverseAffineGaugeAction.deviation G c S
      (CocycleInverseAffineGaugeAction.physicalDeviation G c a)=CocycleSmoothDeviationCoordinates.ambient G c ψ)
    (i : Parent) :
    MetricRoughGaugeLocalEquation.localConnection G c i (CocycleProperH1Gauge.localGauge G c S i).value.val
      (CocycleProperH1Gauge.localGauge G c S i).derivative (CocycleProperH1Gauge.localGauge G c S i).value.property a
        =ᵐ[domainMeasure (patches i).U] SmoothConnectionGauge.valueField (totalImage ψ i) := by
  have he := (CocycleInverseAffineGaugeAction.physical_total_potential G c S a i).symm.trans
    (congrArg (fun A : CocycleInverseAffineGaugeAction.OneForm G c =>
      CocycleGaugeReferenceDerivative.reference G c i+
        CompactBundleL2Space.localValue (rank := rank) (E := AmbientFiber) i A) heq)
  filter_upwards [CocycleSmoothDeviationCoordinates.total_ae G c ψ i] with y hy
  exact (congrArg (fun F : Lp (CoefficientFiber rank) 2 (domainMeasure (patches i).U) => F y) he).trans hy

variable {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  (S : CocycleProperH1Gauge.Space G c) (ψ : ℝ → Test G c)
  (hSource : ∀ t∈Ioo 0 T,
    CocycleInverseAffineGaugeAction.deviation G c S
      (CocycleInverseAffineGaugeAction.physicalDeviation G c ((setting G c).coefficient (u.connection t)))=
        CocycleSmoothDeviationCoordinates.ambient G c (ψ t))

include hSource in
theorem local_equation (i : Parent) {t : ℝ} (ht : t∈Ioo 0 T) :
    MetricRoughGaugeLocalEquation.localConnection G c i (CocycleProperH1Gauge.localGauge G c S i).value.val
      (CocycleProperH1Gauge.localGauge G c S i).derivative (CocycleProperH1Gauge.localGauge G c S i).value.property
      ((setting G c).coefficient (u.connection t)) =ᵐ[domainMeasure (patches i).U]
        SmoothConnectionGauge.valueField (totalImage (ψ t) i) :=
  local_equation_of_global_identity G c S ((setting G c).coefficient (u.connection t)) (ψ t) (hSource t ht) i

variable (hT : 0<T) {σ : ℝ} (hσ0 : 0≤σ) (hσT : σ<T)

/-- The actual prefix source orbit, including its endpoint σ<T. -/
def orbit (i : Parent) : GeometricFiniteTemporalCutoffCover.SmoothOrbit G c
    (u.restrictTime hT ⟨hσ0,hσT.le⟩) i where
  gauge := CocycleProperH1Gauge.localGauge G c S i
  smoothDomain := domain G c i
  open_domain := domain_open G c i
  compact_within := compact_within G c i
  image t := totalImage (ψ t) i
  smooth t _ a := image_smooth G c (ψ t) i a
  lie t _ _ hy a := image_lie G c (ψ t) i hy a
  equation _t ht := local_equation G c u S ψ hSource i ⟨ht.1,ht.2.trans_lt hσT⟩

theorem orbit_image (i : Parent) (t : ℝ) :
    (orbit G c u S ψ hSource hT hσ0 hσT i).image t=totalImage (ψ t) i := rfl

include hSource in
/-- The SAME constructed orbit image is jointly smooth because the
original global Hom-bundle source is jointly smooth. -/
theorem orbit_joint (hψ : Joint G c ψ (Ioo 0 T)) (i : Parent) (a : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ×Domain => (orbit G c u S ψ hSource hT hσ0 hσT i).image w.1 w.2 a)
      (Ioo 0 σ×ˢ(orbit G c u S ψ hSource hT hσ0 hσT i).smoothDomain) :=
  (joint_image G c ψ (Ioo 0 T) hψ i a).mono (fun _ hw => ⟨⟨hw.1.1,hw.1.2.trans hσT⟩,hw.2⟩)

end
end YangMillsUniqueness.Geometry.GlobalSmoothSourceLocalization
