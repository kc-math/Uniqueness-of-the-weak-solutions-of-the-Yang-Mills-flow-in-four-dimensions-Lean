import YangMillsUniqueness.Geometry.GeometricCausalComparisonClosure
import YangMillsUniqueness.Geometry.GeometricSelectedGaugeRecovery
import YangMillsUniqueness.Gauge.NodePhysicalRecovery
import YangMillsUniqueness.Geometry.BundleOverlapCoefficients

/-! Actual physical recovery on the SAME selected balls, followed by
full-reference cancellation and genuine volume-AE global injection.
The inputs remain already-Model flows and their proper joint sources. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalModelUniqueness
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Metric Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

private theorem ae_of_countable_cover {X A : Type*} [MeasurableSpace X] [Countable A]
    (μ : Measure X) (S : A→Set X) (hS : ∀ a,MeasurableSet (S a))
    (hcover : ∀ x,∃ a,x∈S a) (P : X→Prop) (hP : ∀ a,∀ᵐ x∂μ.restrict (S a),P x) :
    ∀ᵐ x∂μ,P x := by
  have hall : ∀ᵐ x∂μ,∀ a : A,x∈S a→P x :=
    ae_all_iff.mpr (fun a=>(ae_restrict_iff' (hS a)).mp (hP a))
  filter_upwards [hall] with x hx
  obtain ⟨a,ha⟩ := hcover x
  exact hx a ha

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

private def ambient (a : Coefficient G c) := ((CocycleIntrinsicL2Space.equivalence G c).symm a).val

private def field (a : Coefficient G c) := CompactBundleL2Space.representative (ambient G c a)

omit [T2Space M] in
private theorem field_ae_injective {a d : Coefficient G c}
    (he : ∀ᵐ x∂(RiemannianVolume.volume (M := M)),field G c a x=field G c d x) : a=d := by
  apply (CocycleIntrinsicL2Space.equivalence G c).symm.injective
  apply Subtype.ext
  exact CompactBundleL2Space.representative_ae_injective he

omit [T2Space M] in
private theorem field_coefficients (a : Coefficient G c) (i : Index G c) :
    ∀ᵐ y∂domainMeasure (CompactBundleCover.patches i).U,∀ n : Fin 4,
      BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i) (CompactBundleCover.centers i)
        (field G c a) y n=CocycleIntrinsicL2Space.localValue G c i a y n :=
  CompactBundleL2Space.representative_coefficients (ambient G c a) i

/-- Equality of actual total ball connections gives equality of SAME
global coefficient sections there; the full reference is cancelled. -/
private theorem field_eq_on_ball (i : Index G c) {b : Domain} {r : ℝ}
    (hBU : ball b r⊆(CompactBundleCover.patches i).U) (a d : Coefficient G c)
    (ha : GeometricPhysicalBallData.connection G c i hBU a=
      GeometricPhysicalBallData.connection G c i hBU d) :
    ∀ᵐ y∂domainMeasure (ball b r),
      field G c a ((chartAt Domain (CompactBundleCover.centers i)).symm y)=
        field G c d ((chartAt Domain (CompactBundleCover.centers i)).symm y) := by
  have hc : GeometricPhysicalBallData.coefficient G c i hBU a=
      GeometricPhysicalBallData.coefficient G c i hBU d := add_left_cancel ha
  have hca := OpenBallRestriction.map_ae hBU 2 (CocycleIntrinsicL2Space.localValue G c i a)
  have hcd := OpenBallRestriction.map_ae hBU 2 (CocycleIntrinsicL2Space.localValue G c i d)
  change GeometricPhysicalBallData.coefficient G c i hBU a=ᵐ[domainMeasure (ball b r)]
    CocycleIntrinsicL2Space.localValue G c i a at hca
  change GeometricPhysicalBallData.coefficient G c i hBU d=ᵐ[domainMeasure (ball b r)]
    CocycleIntrinsicL2Space.localValue G c i d at hcd
  filter_upwards [OpenBallRestriction.transfer_ae hBU (field_coefficients G c a i),
    OpenBallRestriction.transfer_ae hBU (field_coefficients G c d i),hca,hcd,
    ae_restrict_mem isOpen_ball.measurableSet] with y hfa hfd hca hcd hy
  apply BundleOverlapCoefficients.coefficients_injective (CompactBundleCover.frames i)
    (CompactBundleCover.centers i) (field G c a) (field G c d)
    ((CompactBundleCover.patches i).patch_target (hBU hy)) (CompactBundleCover.frame_domain i (hBU hy))
  intro n
  have he : CocycleIntrinsicL2Space.localValue G c i a y=CocycleIntrinsicL2Space.localValue G c i d y :=
    hca.symm.trans ((congrArg (fun f=>f y) hc).trans hcd)
  exact (hfa n).trans ((congrArg (fun q : CoefficientFiber rank=>q n) he).trans (hfd n).symm)

variable {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ) (hcap : ∀ i,0<cap i)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)
local notation "J" => GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV
local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV

private theorem selected_regions_cover (x : M) : ∃ a : J,
    x∈(GeometricFiniteTemporalCutoffCover.PointData.sourcePatch G c (selected a)).region := by
  obtain ⟨a,ha⟩ := GeometricFiniteTemporalCutoffCover.covers G c u v hT cap hcap orbitU orbitV x
  exact ⟨a,GeometricFiniteTemporalCutoffCover.PointData.plateau_subset G c (selected a) ha⟩

include hJoint in
/-- Actual zero energy/history are DERIVED from the two geometric
inequalities; inverse node recovery identifies the full physical ball. -/
theorem selected_physical_eq_on_prefix (a : J) {τ t : ℝ}
    (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    GeometricPhysicalBallData.connection G c (selected a).ball.index (selected a).ball.inside
      ((setting G c).coefficient (u.connection t))=
    GeometricPhysicalBallData.connection G c (selected a).ball.index (selected a).ball.inside
      ((setting G c).coefficient (v.connection t)) := by
  have htT : t∈Icc 0 T := ⟨ht.1,ht.2.trans hτT.le⟩
  have hz := GeometricCausalComparisonClosure.energy_history_zero_on_prefix G c u v hT cap hcap orbitU orbitV
    hJoint hτ0 hτT
  have hg := GeometricSelectedGaugeRecovery.node_gauge_eq_of_history_zero G c u v hT cap hcap orbitU orbitV a
    ⟨hτ0.le,hτT.le⟩ (hz.2 τ ⟨hτ0.le,le_rfl⟩) ⟨t,htT⟩ ht.2
  have hc := GeometricCausalComparisonClosure.node_connection_eq_on_prefix G c u v hT cap hcap orbitU orbitV
    hJoint a hτ0 hτT ht
  rw [projIcc_of_mem hT.le htT] at hc
  have hp := NodePhysicalRecovery.physical_eq_of_gauge_connection_eq
    ((selected a).pair.left.node ⟨t,htT⟩) ((selected a).pair.right.node ⟨t,htT⟩) hg hc
  exact ((selected a).pair.left.physical ⟨t,htT⟩).symm.trans
    (hp.trans ((selected a).pair.right.physical ⟨t,htT⟩))

include hJoint in
private theorem field_eq_on_selected (a : J) {τ t : ℝ}
    (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    ∀ᵐ x∂(RiemannianVolume.volume (M := M)).restrict
      (GeometricFiniteTemporalCutoffCover.PointData.sourcePatch G c (selected a)).region,
      field G c ((setting G c).coefficient (u.connection t)) x=
        field G c ((setting G c).coefficient (v.connection t)) x := by
  apply (RiemannianPatchAE.ae_iff
    (GeometricFiniteTemporalCutoffCover.PointData.sourcePatch G c (selected a))).mpr
  exact field_eq_on_ball G c (selected a).ball.index (selected a).ball.inside _ _
    (selected_physical_eq_on_prefix G c u v hT cap hcap orbitU orbitV hJoint a hτ0 hτT ht)

include hT cap hcap hJoint in
/-- SAME finite selected domains cover the manifold. True volume-AE
gluing and faithful class injection recover the global coefficient. -/
theorem coefficient_eq_on_prefix {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    (setting G c).coefficient (u.connection t)=(setting G c).coefficient (v.connection t) := by
  apply field_ae_injective G c
  exact ae_of_countable_cover RiemannianVolume.volume
    (fun a : J=>(GeometricFiniteTemporalCutoffCover.PointData.sourcePatch G c (selected a)).region)
    (fun a=>(GeometricFiniteTemporalCutoffCover.PointData.sourcePatch G c (selected a)).region_open.measurableSet)
    (selected_regions_cover G c u v hT cap hcap orbitU orbitV)
    (fun x=>field G c ((setting G c).coefficient (u.connection t)) x=
      field G c ((setting G c).coefficient (v.connection t)) x)
    (fun a=>field_eq_on_selected G c u v hT cap hcap orbitU orbitV hJoint a hτ0 hτT ht)

include hT cap hcap hJoint in
theorem connection_eq_on_prefix {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    u.connection t=v.connection t :=
  (setting G c).coefficient_injective
    (coefficient_eq_on_prefix G c u v hT cap hcap orbitU orbitV hJoint hτ0 hτT ht)

include hT cap hcap hJoint in
/-- Preterminal uniqueness of actual physical connections in the
already-realized Model class, with retained proper joint source orbits. -/
theorem connection_eq {t : ℝ} (ht : t∈Ico 0 T) : u.connection t=v.connection t := by
  let τ := (t+T)/2
  have hτ0 : 0<τ := by dsimp only [τ];linarith [ht.1]
  have hτT : τ<T := by dsimp only [τ];linarith [ht.2]
  exact connection_eq_on_prefix G c u v hT cap hcap orbitU orbitV hJoint hτ0 hτT
    ⟨ht.1,by dsimp only [τ];linarith [ht.2]⟩

end
end YangMillsUniqueness.Geometry.GeometricPhysicalModelUniqueness
