import YangMillsUniqueness.Geometry.OriginalRawTemporalRealization
import YangMillsUniqueness.Geometry.OriginalPrincipalSourceRestriction
import YangMillsUniqueness.Geometry.OriginalStruweSourceRealization

/-! The honest ORIGINAL raw construction retains its SAME fixed gauge
and classical source as an actual global witness. Neither a Model nor a
constructed GLOBAL source-action identity is supplied in the final theorem;
the faithful original total equation remains explicit. -/
namespace YangMillsUniqueness.Geometry.OriginalRawSourceWitness
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch CocycleWeakFlowSetting
open JointSmoothMetricCodifferentialTime GeometricFlowEquation
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

private theorem add_witness {H : Type*} {P : H→Prop} {W : H→Type*}
    (h : ∃ x,P x) (hw : ∀ x,P x→Nonempty (W x)) : ∃ x,∃ _w : W x,P x := by
  obtain ⟨x,hp⟩ := h
  obtain ⟨w⟩ := hw x hp
  exact ⟨x,w,hp⟩

private theorem nonempty_of_property {H : Type*} {P : H→Prop} (h : ∃ x,P x) : Nonempty H := by
  obtain ⟨x,_hp⟩ := h
  exact ⟨x⟩

variable {rank : ℕ} {M Z ι A : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [TopologicalSpace Z] [Fintype A]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
variable (atlas : PrincipalAtlasFiniteRefinement.Atlas G (PrincipalBundleAtlas.cocycle G proj d) A)
  {T : ℝ} (s : OriginalPrincipalSmoothSourceDifference.Data G (PrincipalBundleAtlas.cocycle G proj d) (Ioo 0 T))
  (F : ℕ→PrincipalGaugeOriginalClassification.Automorphism G proj d)
  (hF : ∀ k,PrincipalGaugeSmoothRealization.Smooth G proj d (F k))
  (g : ℕ→∀ j : A,WeakSobolevClosed.weakGraph (rank := rank) (atlas.patches j).U)
  (hg : ∀ k j,MatrixH1Restriction.value (atlas.patches j).U (g k j)
    =ᵐ[domainMeasure (atlas.patches j).U] fun y=>PrincipalGaugeSmoothRealization.coefficient G proj d (F k)
      (atlas.frameIndex j) ((chartAt Domain (atlas.centers j)).symm y))
  (τ : ℕ→ℝ) (hτ : ∀ k,τ k∈Ioo 0 T)
  (q : ℕ→∀ j : A,OneFormH1Space.Space (rank := rank) (atlas.patches j).U)
  (hq : ∀ k j,∀ᵐ y∂domainMeasure (atlas.patches j).U,∀ n : Fin 4,
    OneFormH1Space.value (atlas.patches j).U (q k j) y n=
      OriginalSmoothPrincipalPullback.potential G proj d (F k) s (τ k) (atlas.frameIndex j)
          ((chartAt Domain (atlas.centers j)).symm y)
          (frame (atlas.centers j) ((chartAt Domain (atlas.centers j)).symm y) n)-
        OriginalPrincipalReference.potential G (PrincipalBundleAtlas.cocycle G proj d)
          (atlas.frameIndex j) (atlas.centers j) y n)

variable
  [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  (B0 : ∀ x : M,CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d) x)
  (hB0 : ∀ᵐ x∂RiemannianVolume.volume,(show MatrixFiber rank from B0 x)∈G.carrier)
  (g0 : ∀ j : A,WeakSobolevClosed.weakGraph (rank := rank) (atlas.patches j).U)
  (hg0 : ∀ j,MatrixH1Restriction.value (atlas.patches j).U (g0 j)
    =ᵐ[domainMeasure (atlas.patches j).U] fun y=>
      ((CocycleAdjointBundles.ambientCore G (PrincipalBundleAtlas.cocycle G proj d)).localTriv
        (atlas.frameIndex j)).continuousLinearMapAt ℝ ((chartAt Domain (atlas.centers j)).symm y)
          (B0 ((chartAt Domain (atlas.centers j)).symm y)))
  (hH1 : ∀ j,Tendsto (fun k=>g k j) atTop (𝓝 (g0 j)))
variable (z0 : Initial G (PrincipalBundleAtlas.cocycle G proj d))
  (hc : ∀ j,Tendsto (fun k=>q k j) atTop
    (𝓝 (OriginalConnectionH1Convergence.originalGraph G (PrincipalBundleAtlas.cocycle G proj d) atlas z0 j)))
  (a v : ℝ→Coefficient G (PrincipalBundleAtlas.cocycle G proj d))
  (F_old : ℝ→Curvature G (PrincipalBundleAtlas.cocycle G proj d))

/-- Restriction keeps the GIVEN source's full principal potential. -/
def prefixSource (S : ℝ) (hST : S<T) : OriginalPrincipalSmoothSourceDifference.Data G c (Ioo 0 S) :=
  OriginalPrincipalSourceRestriction.restrict G c s (fun _ ht=>⟨ht.1,ht.2.trans hST⟩)

omit [Fintype A]
  [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
private theorem principal_equation_of_incidence {S : ℝ} (hST : S<T)
    (he : ∀ t∈Ioo 0 T,OriginalGaugeNativeWeakCurvature.OriginalEquation G proj d atlas g0 s (a t) (t := t))
    (u : Model.StruweTemporalSolution (setting G c) z0 S)
    (hu : ∀ t,t∈Icc 0 S→(setting G c).coefficient (u.connection t)=a t) :
    OriginalStruweSourceRealization.PrincipalEquation G proj d atlas g0 u (prefixSource G proj d s S hST) := by
  intro t ht
  change OriginalGaugeNativeWeakCurvature.OriginalEquation G proj d atlas g0 s
    ((setting G c).coefficient (u.connection t)) (t := t)
  rw [hu t ⟨ht.1.le,ht.2.le⟩]
  exact he t ⟨ht.1,ht.2.trans hST⟩

include hB0 hg0 hF hg hH1 in
/-- The actual ORIGINAL gauge approximation and raw coefficient
incidence DERIVE a genuine source witness for the constructed prefix. -/
theorem exists_source_witness_of_incidence {S : ℝ} (hST : S<T)
    (he : ∀ t∈Ioo 0 T,OriginalGaugeNativeWeakCurvature.OriginalEquation G proj d atlas g0 s (a t) (t := t))
    (u : Model.StruweTemporalSolution (setting G c) z0 S)
    (hu : ∀ t,t∈Icc 0 S→(setting G c).coefficient (u.connection t)=a t) :
    ∃ U : GlobalSourceWeightedRealization.Witness G c u,
      (∀ᵐ x∂RiemannianVolume.volume,CocycleProperH1Gauge.representative G c U.gauge x=B0 x) ∧
      U.source=OriginalStruweSourceRealization.principalSource G proj d (prefixSource G proj d s S hST) ∧
      Tendsto (fun k=>CocycleGaugeIntrinsicCompletion.pairEnergy G c
        (PrincipalGaugeSmoothRealization.realization G proj d (F k) (hF k)) U.gauge) atTop (𝓝 0) :=
  OriginalStruweSourceRealization.exists_witness_of_principal_source G proj d atlas g0 u
    B0 hB0 hg0 F hF (fun j k=>g k j) (fun j k=>hg k j) hH1 (prefixSource G proj d s S hST)
    (principal_equation_of_incidence G proj d atlas s g0 z0 a hST he u hu)

include hB0 hg0 hF hg hH1 hτ hq hc in
/-- Honest ORIGINAL raw weak-flow data construct BOTH the actual prefix
Model and its faithful global source witness, preserving exactly the
physical coefficients and velocity. Neither object is a premise. -/
theorem exists_temporal_solution_and_witness_on_prefix
    (he : ∀ t∈Ioo 0 T,OriginalGaugeNativeWeakCurvature.OriginalEquation G proj d atlas g0 s (a t) (t := t))
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (hYM : ∀ i : Index G c,SourceYangMills (OriginalSmoothSourceConnection.localPotential G c s i)
      (U := Ioo 0 T×ˢ(CompactBundleCover.patches i).U) (metric (CompactBundleCover.centers i)))
    (ha : ContinuousOn a (Icc 0 T)) (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : HasGeometricTimeDerivative G c a v T)
    (h0 : a 0=CocycleIntrinsicL2Space.h1Coefficient G c z0)
    (hF_old : ∀ᵐ t∂volume.restrict (Icc 0 T),CocycleCurvatureGraphLift.HasWeakCurvature G c (a t) (F_old t))
    (hPDE_old : DistributionalFlow G c a F_old T)
    {S : ℝ} (hS : 0<S) (hST : S<T) :
    ∃ u : Model.StruweTemporalSolution (setting G c) z0 S,
      ∃ _U : GlobalSourceWeightedRealization.Witness G c u,u.velocity=v ∧
        ∀ t,t∈Icc 0 S→(setting G c).coefficient (u.connection t)=a t := by
  apply add_witness (OriginalRawTemporalRealization.exists_temporal_solution_on_prefix
    G proj d atlas s F hF g hg τ hτ q hq B0 hB0 g0 hg0 hH1 z0 hc a v F_old
    he hτ0 hYM ha hv hw h0 hF_old hPDE_old hS hST)
  intro u hu
  exact nonempty_of_property (exists_source_witness_of_incidence
    G proj d atlas s F hF g hg B0 hB0 g0 hg0 hH1 z0 a hST he u hu.2)

end
end YangMillsUniqueness.Geometry.OriginalRawSourceWitness
