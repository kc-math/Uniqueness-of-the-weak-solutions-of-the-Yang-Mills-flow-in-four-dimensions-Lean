import YangMillsUniqueness.Geometry.OriginalPhysicalCurvatureTrace
import YangMillsUniqueness.Geometry.GeometricTemporalRealization
import Mathlib.Topology.Order.LeftRight

/-! Join the derived ORIGINAL curvature trace at zero to genuine
positive-time continuity, then build the actual temporal weak-flow Model
on every strict preterminal interval. All-time finite-curvature admission
and positive-time continuity are explicit intermediate prerequisites. -/
namespace YangMillsUniqueness.Geometry.OriginalPhysicalTemporalRealization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch CocycleWeakFlowSetting
open JointSmoothMetricCodifferentialTime
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

private theorem right_trace_of_prefix {H : Type*} [TopologicalSpace H]
    {f : ℝ→H} {S : ℝ} (hS : 0<S) (h : ContinuousOn f (Icc 0 S)) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
  ((continuousWithinAt_Icc_iff_Ici hS).mp (h 0 ⟨le_rfl,hS.le⟩)).mono Ioi_subset_Ici_self

private theorem continuousOn_prefix {H : Type*} [TopologicalSpace H]
    {f : ℝ→H} {T S : ℝ} (hS : 0<S) (hST : S<T)
    (hp : ContinuousOn f (Ioo 0 T))
    (h0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0))) : ContinuousOn f (Icc 0 S) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hzero | hpos
  · subst t
    apply (continuousWithinAt_Icc_iff_Ici hS).mpr
    exact continuousWithinAt_Ioi_iff_Ici.mp h0
  · exact ((hp t ⟨hpos,ht.2.trans_lt hST⟩).continuousAt
      (isOpen_Ioo.mem_nhds ⟨hpos,ht.2.trans_lt hST⟩)).continuousWithinAt

private theorem change_trace {H : Type*} [TopologicalSpace H]
    {f : ℝ→H} {a b : H} (hab : a=b)
    (h : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 a)) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 b) := hab ▸ h

private theorem recover_curve {Conn H K Test H1 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (S : Model.WeakFlowSetting Conn H K Test H1) (X : ℝ→Conn) (v : ℝ→H)
    {z : H1} {T : ℝ}
    (h : ∃ u : Model.StruweTemporalSolution S z T,u.velocity=v ∧
      ∀ t∈Icc 0 T,S.coefficient (u.connection t)=S.coefficient (X t) ∧
        S.curvature (u.connection t)=S.curvature (X t)) :
    ∃ u : Model.StruweTemporalSolution S z T,u.velocity=v ∧
      ∀ t,t∈Icc 0 T→u.connection t=X t := by
  obtain ⟨u,hv,hinc⟩ := h
  exact ⟨u,hv,fun t ht=>S.coefficient_injective (hinc t ht).1⟩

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
  (X : ℝ→Connection G (PrincipalBundleAtlas.cocycle G proj d))
local notation "source" => OriginalSmoothSourceConnection.source G c s isOpen_Ioo
local notation "sourceConnection" => OriginalSmoothSourceConnection.connection G c s isOpen_Ioo

variable (z0 : Initial G (PrincipalBundleAtlas.cocycle G proj d))
  (hc : ∀ j,Tendsto (fun k=>q k j) atTop
    (𝓝 (OriginalConnectionH1Convergence.originalGraph G (PrincipalBundleAtlas.cocycle G proj d) atlas z0 j)))

include hB0 hg0 hF hg hH1 hτ hq hc in
/-- The actual ORIGINAL particular approximation derives the missing
initial curvature trace, which joins true positive-time continuity on a
strict preterminal closed interval. No curvature trace/energy bound input. -/
theorem curvature_continuousOn_prefix
    (he : OriginalPhysicalCurvatureTrace.OriginalEquation G proj d atlas s g0 X)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (hYM : ∀ i : Index G c,SourceYangMills (OriginalSmoothSourceConnection.localPotential G c s i)
      (U := Ioo 0 T×ˢ(CompactBundleCover.patches i).U) (metric (CompactBundleCover.centers i)))
    (hp : ContinuousOn (fun t=>(setting G c).curvature (X t)) (Ioo 0 T))
    {S : ℝ} (hS : 0<S) (hST : S<T)
    (ha : ContinuousOn (fun t=>(setting G c).coefficient (X t)) (Icc 0 S))
    (h0 : (setting G c).coefficient (X 0)=
      (setting G c).coefficient ((setting G c).initialEmbedding z0)) :
    ContinuousOn (fun t=>(setting G c).curvature (X t)) (Icc 0 S) := by
  have ha0 := right_trace_of_prefix hS ha
  have hcurv0 := OriginalPhysicalCurvatureTrace.curvature_tendsto_zero G proj d atlas s
    F hF g hg τ hτ q hq B0 hB0 g0 hg0 hH1 X z0 hc he hτ0 hYM (change_trace h0 ha0)
  have hX0 : X 0=(setting G c).initialEmbedding z0 := (setting G c).coefficient_injective h0
  exact continuousOn_prefix hS hST hp
    (change_trace (congrArg ((setting G c).curvature) hX0).symm hcurv0)

include hB0 hg0 hF hg hH1 hτ hq hc in
/-- The genuine original trace supplies complete curvature continuity;
the honest original physical weak time derivative/PDE then construct all
Model fields on the strict prefix, retaining exactly the physical curve.
The upstream X-admission and positive continuity obligations stay explicit. -/
theorem exists_temporal_solution_on_prefix
    (he : OriginalPhysicalCurvatureTrace.OriginalEquation G proj d atlas s g0 X)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (hYM : ∀ i : Index G c,SourceYangMills (OriginalSmoothSourceConnection.localPotential G c s i)
      (U := Ioo 0 T×ˢ(CompactBundleCover.patches i).U) (metric (CompactBundleCover.centers i)))
    (hp : ContinuousOn (fun t=>(setting G c).curvature (X t)) (Ioo 0 T))
    {S : ℝ} (hS : 0<S) (hST : S<T)
    (ha : ContinuousOn (fun t=>(setting G c).coefficient (X t)) (Icc 0 S))
    (h0 : (setting G c).coefficient (X 0)=
      (setting G c).coefficient ((setting G c).initialEmbedding z0))
    (v : ℝ→Coefficient G c) (hv : MemLp v 2 (volume.restrict (Icc 0 S)))
    (hw : GeometricFlowEquation.HasGeometricTimeDerivative G c
      (fun t=>(setting G c).coefficient (X t)) v S)
    (hPDE : GeometricFlowEquation.DistributionalFlow G c
      (fun t=>(setting G c).coefficient (X t)) (fun t=>(setting G c).curvature (X t)) S) :
    ∃ u : Model.StruweTemporalSolution (setting G c) z0 S,u.velocity=v ∧
      ∀ t,t∈Icc 0 S→u.connection t=X t := by
  have hFc := curvature_continuousOn_prefix G proj d atlas s F hF g hg τ hτ q hq
    B0 hB0 g0 hg0 hH1 X z0 hc he hτ0 hYM hp hS hST ha h0
  apply recover_curve (setting G c) X v
  exact GeometricTemporalRealization.exists_temporal_solution G c hS z0
    (fun t=>(setting G c).coefficient (X t)) v (fun t=>(setting G c).curvature (X t))
    (fun t _ht=>CocycleCurvatureGraphLift.hasWeakCurvature G c (X t))
    ha hFc hv hw (h0.trans (initial_coefficient G c z0)) hPDE

end
end YangMillsUniqueness.Geometry.OriginalPhysicalTemporalRealization
