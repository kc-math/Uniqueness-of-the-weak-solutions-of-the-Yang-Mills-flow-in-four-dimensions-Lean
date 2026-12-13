import YangMillsUniqueness.Geometry.OriginalPhysicalTemporalRealization
import YangMillsUniqueness.Geometry.OriginalGaugeCurvatureRealization
import YangMillsUniqueness.Geometry.OriginalWeakFlowTransfer

/-! Honest raw original coefficient/time/weak-PDE data and the actual
particular Struwe source/gauge trace construct all temporal Model fields
on every strict preterminal interval. Neither physical finite-curvature
admission nor curvature continuity is an input. -/
namespace YangMillsUniqueness.Geometry.OriginalRawTemporalRealization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch CocycleWeakFlowSetting
open JointSmoothMetricCodifferentialTime GeometricFlowEquation
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

private theorem use_gauge {H : Type*} {P Q : H→Prop} {Z : Prop}
    (h : ∃ x,P x∧Q x) (hz : ∀ x,P x→Z) : Z := by
  obtain ⟨x,hp,_hq⟩ := h
  exact hz x hp

private theorem use_curve {H : Type*} {P Q L R : H→Prop} {Z : Prop}
    (h : ∃ x,P x∧Q x∧L x∧R x) (hz : ∀ x,P x→Q x→R x→Z) : Z := by
  obtain ⟨x,hp,hq,_hl,hr⟩ := h
  exact hz x hp hq hr

private theorem retain_coefficients {Conn H K Test H1 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (S : Model.WeakFlowSetting Conn H K Test H1) (X : ℝ→Conn) (a v : ℝ→H)
    {z : H1} {T : ℝ} (hc : ∀ t∈Icc 0 T,S.coefficient (X t)=a t)
    (h : ∃ u : Model.StruweTemporalSolution S z T,u.velocity=v ∧
      ∀ t,t∈Icc 0 T→u.connection t=X t) :
    ∃ u : Model.StruweTemporalSolution S z T,u.velocity=v ∧
      ∀ t,t∈Icc 0 T→S.coefficient (u.connection t)=a t := by
  obtain ⟨u,hv,hu⟩ := h
  exact ⟨u,hv,fun t ht=>(congrArg S.coefficient (hu t ht)).trans (hc t ht)⟩

private theorem prefix_subset_insert {T S : ℝ} (hST : S<T) : Icc 0 S⊆insert 0 (Ioo 0 T) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hz | hpos
  · exact Or.inl hz.symm
  · exact Or.inr ⟨hpos,ht.2.trans_lt hST⟩

private theorem ae_on_prefix {Y : Type*} {f g : ℝ→Y} {S : ℝ}
    (h : ∀ t∈Icc 0 S,f t=g t) : f=ᵐ[volume.restrict (Icc 0 S)] g := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact h t ht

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

omit [Fintype A] in
omit [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
private theorem original_equation_of_incidence
    (he : ∀ t∈Ioo 0 T,OriginalGaugeNativeWeakCurvature.OriginalEquation G proj d atlas g0 s (a t) (t := t))
    (X : ℝ→Connection G c)
    (hXa : ∀ t∈insert 0 (Ioo 0 T),(setting G c).coefficient (X t)=a t) :
    OriginalPhysicalCurvatureTrace.OriginalEquation G proj d atlas s g0 X := by
  intro t ht
  change OriginalGaugeNativeWeakCurvature.OriginalEquation G proj d atlas g0 s
    ((setting G c).coefficient (X t)) (t := t)
  rw [hXa t (Or.inr ht)]
  exact he t ht

omit [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
private theorem weak_time_on_prefix (hT : 0<T)
    (ha : ContinuousOn a (Icc 0 T)) (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : HasGeometricTimeDerivative G c a v T)
    {S : ℝ} (hS : 0<S) (hST : S<T) (X : ℝ→Connection G c)
    (hcoef : ∀ t∈Icc 0 S,(setting G c).coefficient (X t)=a t) :
    HasGeometricTimeDerivative G c (fun t=>(setting G c).coefficient (X t)) v S := by
  have hAE := ae_on_prefix (fun t ht=>(hcoef t ht).symm)
  have hwS := WeakTimeDerivativeRestriction.restrict hT ⟨hS.le,hST.le⟩ ha hv
    ((geometric_time_derivative_iff G c a v T).mp hw)
  exact OriginalWeakFlowTransfer.weak_time_congr G c hAE
    (Filter.Eventually.of_forall fun _=>rfl)
    ((geometric_time_derivative_iff G c a v S).mpr hwS)

omit [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
private theorem distributional_on_prefix
    (hF_old : ∀ᵐ t∂volume.restrict (Icc 0 T),CocycleCurvatureGraphLift.HasWeakCurvature G c (a t) (F_old t))
    (hPDE_old : DistributionalFlow G c a F_old T)
    {S : ℝ} (hST : S<T) (X : ℝ→Connection G c)
    (hcoef : ∀ t∈Icc 0 S,(setting G c).coefficient (X t)=a t) :
    DistributionalFlow G c (fun t=>(setting G c).coefficient (X t))
      (fun t=>(setting G c).curvature (X t)) S := by
  have hAE := ae_on_prefix (fun t ht=>(hcoef t ht).symm)
  have hsub : Icc (0 : ℝ) S⊆Icc 0 T := Icc_subset_Icc_right hST.le
  have hF_oldS := hF_old.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))
  exact OriginalWeakFlowTransfer.distributional_of_ae_graphs G c hAE hF_oldS
    (Filter.Eventually.of_forall fun t=>CocycleCurvatureGraphLift.hasWeakCurvature G c (X t))
    (OriginalWeakFlowTransfer.distributional_restrict G c hST.le hPDE_old)

include hB0 hg0 hF hg hH1 hτ hq hc in
private theorem model_of_constructed_curve
    (he : ∀ t∈Ioo 0 T,OriginalGaugeNativeWeakCurvature.OriginalEquation G proj d atlas g0 s (a t) (t := t))
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (hYM : ∀ i : Index G c,SourceYangMills (OriginalSmoothSourceConnection.localPotential G c s i)
      (U := Ioo 0 T×ˢ(CompactBundleCover.patches i).U) (metric (CompactBundleCover.centers i)))
    (ha : ContinuousOn a (Icc 0 T)) (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : HasGeometricTimeDerivative G c a v T)
    (hF_old : ∀ᵐ t∂volume.restrict (Icc 0 T),CocycleCurvatureGraphLift.HasWeakCurvature G c (a t) (F_old t))
    (hPDE_old : DistributionalFlow G c a F_old T)
    {S : ℝ} (hS : 0<S) (hST : S<T)
    (X : ℝ→Connection G c) (hX0 : X 0=(setting G c).initialEmbedding z0)
    (hXa : ∀ t∈insert 0 (Ioo 0 T),(setting G c).coefficient (X t)=a t)
    (hp : ContinuousOn (fun t=>(setting G c).curvature (X t)) (Ioo 0 T)) :
    ∃ u : Model.StruweTemporalSolution (setting G c) z0 S,u.velocity=v ∧
      ∀ t,t∈Icc 0 S→(setting G c).coefficient (u.connection t)=a t := by
  have hsub : Icc (0 : ℝ) S⊆Icc 0 T := Icc_subset_Icc_right hST.le
  have hcoef : ∀ t∈Icc 0 S,(setting G c).coefficient (X t)=a t :=
    fun t ht=>hXa t (prefix_subset_insert hST ht)
  have heX := original_equation_of_incidence G proj d atlas s g0 a he X hXa
  have haX := (ha.mono hsub).congr (fun t ht=>hcoef t ht)
  have hvS := hv.mono_measure (Measure.restrict_mono_set volume hsub)
  have hT : (0 : ℝ)<T := (hτ 0).1.trans (hτ 0).2
  have hwX := weak_time_on_prefix G proj d a v hT ha hv hw hS hST X hcoef
  have hPX := distributional_on_prefix G proj d a F_old hF_old hPDE_old hST X hcoef
  apply retain_coefficients (setting G c) X a v hcoef
  exact OriginalPhysicalTemporalRealization.exists_temporal_solution_on_prefix G proj d atlas s
    F hF g hg τ hτ q hq B0 hB0 g0 hg0 hH1 X z0 hc heX hτ0 hYM hp hS hST haX
    (congrArg ((setting G c).coefficient) hX0) v hvS hwX hPX

include hB0 hg0 hF hg hH1 hτ hq hc in
/-- The faithful ORIGINAL raw data construct a genuine Model on each
strict prefix, with EXACT physical coefficients and velocity. Admission,
positive curvature continuity, the initial trace and all variational
fields are derived. No Model or desired analytic compatibility is input. -/
theorem exists_temporal_solution_on_prefix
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
    ∃ u : Model.StruweTemporalSolution (setting G c) z0 S,u.velocity=v ∧
      ∀ t,t∈Icc 0 S→(setting G c).coefficient (u.connection t)=a t := by
  apply use_gauge (OriginalPhysicalCurvatureTrace.exists_representing_limit
    G proj d atlas F hF g hg B0 hB0 g0 hg0 hH1)
  intro R hR
  apply use_curve (OriginalGaugeCurvatureRealization.exists_connection_curve
    G proj d atlas B0 hB0 R hR g0 hg0 s isOpen_Ioo a he z0 (by simp)
      (h0.trans (initial_coefficient G c z0).symm))
  intro X hX0 hXa hp
  exact model_of_constructed_curve G proj d atlas s F hF g hg τ hτ q hq
    B0 hB0 g0 hg0 hH1 z0 hc a v F_old he hτ0 hYM ha hv hw hF_old hPDE_old hS hST X hX0 hXa hp

end
end YangMillsUniqueness.Geometry.OriginalRawTemporalRealization
