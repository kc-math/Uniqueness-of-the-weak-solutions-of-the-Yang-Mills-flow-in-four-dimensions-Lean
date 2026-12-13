import YangMillsUniqueness.Geometry.BundleOneFormH1GraphRealization
import YangMillsUniqueness.Geometry.OriginalSmoothSourceTotalCoordinates
import YangMillsUniqueness.Geometry.OriginalGaugeIntrinsicCurvatureEnergy
import YangMillsUniqueness.Geometry.OriginalSmoothSourceAdjoint

/-! The particular source trace is constructed from actual original H1 graphs.
The particular ORIGINAL H1 trace and literal original total equation,
combined with the derived classical source energy law, yield the initial
source curvature-energy upper bound. No Model or norm-limit input. -/
namespace YangMillsUniqueness.Geometry.OriginalTraceCurvatureEnergyUpper
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch CocycleWeakFlowSetting
open JointSmoothMetricCodifferentialTime
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

private theorem half_norm_sq_tendsto {H κ : Type*} [NormedAddCommGroup H]
    {l : Filter κ} {f : κ→H} {v : H} (h : Tendsto f l (𝓝 v)) :
    Tendsto (fun n=>(1/2 : ℝ)*‖f n‖^2) l (𝓝 ((1/2 : ℝ)*‖v‖^2)) :=
  (h.norm.pow 2).const_mul (1/2 : ℝ)

private theorem affine_substitute {rank : ℕ} (Q O A B D : MatrixFiber rank) (h : A=B) :
    Q*(O+A)*MatrixFiber.transpose Q-D*MatrixFiber.transpose Q=
      Q*(O+B)*MatrixFiber.transpose Q-D*MatrixFiber.transpose Q :=
  congrArg (fun X : MatrixFiber rank=>Q*(O+X)*MatrixFiber.transpose Q-D*MatrixFiber.transpose Q) h

variable {rank : ℕ} {M Z ι A : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [TopologicalSpace Z] [Fintype A]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
variable (atlas : PrincipalAtlasFiniteRefinement.Atlas G (PrincipalBundleAtlas.cocycle G proj d) A)
  {T : ℝ} (s : OriginalPrincipalSmoothSourceDifference.Data G (PrincipalBundleAtlas.cocycle G proj d) (Ioo 0 T))
local notation "source" => OriginalSmoothSourceConnection.source G c s isOpen_Ioo
local notation "sourceConnection" => OriginalSmoothSourceConnection.connection G c s isOpen_Ioo
local notation "sourceEnergy" => OriginalSmoothSourceAdjoint.energy G c s isOpen_Ioo
local notation "originalFrame" => OriginalConnectionH1Convergence.originalFrame G (PrincipalBundleAtlas.cocycle G proj d) atlas

variable
  (L : ℕ→∀ x : M,TangentSpace I x→L[ℝ] (CocycleAdjointBundles.lieCore G (PrincipalBundleAtlas.cocycle G proj d)).Fiber x)
  (q : ℕ→∀ j : A,OneFormH1Space.Space (rank := rank) (atlas.patches j).U)
  (hq : ∀ k j,∀ᵐ y∂domainMeasure (atlas.patches j).U,∀ n : Fin 4,
    OneFormH1Space.value (atlas.patches j).U (q k j) y n=
      BundleOneFormCoordinates.coefficients (OriginalConnectionH1Convergence.originalFrame G (PrincipalBundleAtlas.cocycle G proj d) atlas j)
        (atlas.centers j) (CocycleOriginalOneFormH1Graph.ambient G (PrincipalBundleAtlas.cocycle G proj d) (L k)) y n)
def initialTrace (k : ℕ) : Initial G (PrincipalBundleAtlas.cocycle G proj d) :=
  CocycleOriginalOneFormH1Graph.initial G c atlas (L k) (q k) (hq k)

local notation "traceInitial" => initialTrace G proj d atlas L q hq

def connectionTrace (k : ℕ) : Connection G (PrincipalBundleAtlas.cocycle G proj d) :=
  (setting G c).initialEmbedding (traceInitial k)

local notation "traceConnection" => connectionTrace G proj d atlas L q hq

variable (F : ℕ→PrincipalGaugeOriginalClassification.Automorphism G proj d)
  (hF : ∀ k,PrincipalGaugeSmoothRealization.Smooth G proj d (F k))
  (g : ℕ→∀ j : A,WeakSobolevClosed.weakGraph (rank := rank) (atlas.patches j).U)
  (hg : ∀ k j,MatrixH1Restriction.value (atlas.patches j).U (g k j)
    =ᵐ[domainMeasure (atlas.patches j).U] fun y=>PrincipalGaugeSmoothRealization.coefficient G proj d (F k)
      (atlas.frameIndex j) ((chartAt Domain (atlas.centers j)).symm y))
  (τ : ℕ→ℝ) (hτ : ∀ k,τ k∈Ioo 0 T)

/-- The input is literally the ORIGINAL equation for total potentials,
using the genuine original graph values and derivatives. -/
def TraceEquation : Prop := ∀ k j,∀ᵐ y∂domainMeasure (atlas.patches j).U,∀ n : Fin 4,
  s.potential (τ k) (atlas.frameIndex j) ((chartAt Domain (atlas.centers j)).symm y)
      (frame (atlas.centers j) ((chartAt Domain (atlas.centers j)).symm y) n)=
    MatrixH1Restriction.value (atlas.patches j).U (g k j) y*
      (OriginalPrincipalReference.potential G c (atlas.frameIndex j) (atlas.centers j) y n+
        OneFormH1Space.value (atlas.patches j).U (q k j) y n)*
          MatrixFiber.transpose (MatrixH1Restriction.value (atlas.patches j).U (g k j) y)-
    MatrixH1Restriction.gradient (atlas.patches j).U (g k j) y n*
      MatrixFiber.transpose (MatrixH1Restriction.value (atlas.patches j).U (g k j) y)

include hq hτ in
/-- The canonical connection and actual embedded source enter the SAME
original equation; this compatibility is derived from literal graphs. -/
theorem total_equation (he : TraceEquation G proj d atlas s q g τ) (k : ℕ) :
    OriginalGaugeAffineCoordinates.TotalEquation G proj d atlas (g k)
      (CocycleInverseAffineGaugeAction.physicalDeviation G c ((setting G c).coefficient (traceConnection k)))
      (CocycleSmoothDeviationCoordinates.ambient G c (source (τ k))) := by
  intro j
  filter_upwards [he k j,
    OriginalSmoothSourceTotalCoordinates.total_potential_ae G proj d s isOpen_Ioo
      (atlas.frameIndex j) (atlas.centers j) (atlas.patches j) (atlas.closed_frame j) (hτ k),
    CocycleOriginalOneFormH1Graph.initial_original_deviation_ae G c atlas (L k) (q k) (hq k) j]
    with y he hs ht
  intro n
  change OriginalPrincipalReference.potential G c (atlas.frameIndex j) (atlas.centers j) y n+
    OriginalGaugeAffineCoordinates.coefficient G proj d (atlas.frameIndex j) (atlas.centers j)
      (CocycleSmoothDeviationCoordinates.ambient G c (source (τ k))) y n=_
  rw [hs n]
  change _=MatrixH1Restriction.value (atlas.patches j).U (g k j) y*
    (OriginalPrincipalReference.potential G c (atlas.frameIndex j) (atlas.centers j) y n+
      BundleOneFormCoordinates.coefficients (originalFrame j) (atlas.centers j)
        (CompactBundleL2Space.representative
          (CocycleInverseAffineGaugeAction.physicalDeviation G c ((setting G c).coefficient (traceConnection k)))) y n)*
            MatrixFiber.transpose (MatrixH1Restriction.value (atlas.patches j).U (g k j) y)-
      MatrixH1Restriction.gradient (atlas.patches j).U (g k j) y n*
        MatrixFiber.transpose (MatrixH1Restriction.value (atlas.patches j).U (g k j) y)
  have ht' : BundleOneFormCoordinates.coefficients (originalFrame j) (atlas.centers j)
      (CompactBundleL2Space.representative
        (CocycleInverseAffineGaugeAction.physicalDeviation G c ((setting G c).coefficient (traceConnection k)))) y n=
        OneFormH1Space.value (atlas.patches j).U (q k j) y n := ht n
  exact (he n).trans (affine_substitute _ _ _ _ _ ht'.symm)

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [CompactSpace M] [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [Fintype A] in
include hg in
private theorem gauge_graph_ae (k : ℕ) (j : A) :
    MatrixH1Restriction.value (atlas.patches j).U (g k j)
    =ᵐ[domainMeasure (atlas.patches j).U] fun y=>
      ((CocycleAdjointBundles.ambientCore G c).localTriv (atlas.frameIndex j)).continuousLinearMapAt ℝ
        ((chartAt Domain (atlas.centers j)).symm y)
          (PrincipalGaugeSmoothRealization.associatedSection G proj d (F k)
            ((chartAt Domain (atlas.centers j)).symm y)) := by
  filter_upwards [hg k j,ae_restrict_mem (atlas.patches j).open_patch.measurableSet] with y hy hmem
  exact hy.trans (CocycleOriginalFrameMetric.associatedSection_original_coordinate G proj d (F k)
    (atlas.frameIndex j) (atlas.closed_frame j ((atlas.patches j).patch_compact hmem))).symm

include hq hg hτ hF in
/-- Actual weak curvature covariance and true metric-volume energy
invariance identify the source energy at every particular trace time. -/
theorem trace_curvature_norm_sq (he : TraceEquation G proj d atlas s q g τ) (k : ℕ) :
    ‖(setting G c).curvature (traceConnection k)‖^2=
      ‖(setting G c).curvature (sourceConnection (τ k))‖^2 := by
  apply OriginalGaugeIntrinsicCurvatureEnergy.curvature_norm_sq_of_original_total G proj d atlas
    (PrincipalGaugeSmoothRealization.associatedSection G proj d (F k))
    (Filter.Eventually.of_forall fun _=>G.mat_mem _) (g k)
    (gauge_graph_ae G proj d atlas F g hg k) s isOpen_Ioo
    (PrincipalGaugeSmoothRealization.realization G proj d (F k) (hF k))
    (PrincipalGaugeSmoothRealization.representative_ae G proj d (F k) (hF k))
    (traceConnection k) (hτ k)
  exact total_equation G proj d atlas s L q hq g τ hτ he k

variable (z0 : Initial G (PrincipalBundleAtlas.cocycle G proj d))
  (q0 : ∀ j : A,OneFormH1Space.Space (rank := rank) (atlas.patches j).U)
  (hq0 : ∀ j,∀ᵐ y∂domainMeasure (atlas.patches j).U,∀ n : Fin 4,
    OneFormH1Space.value (atlas.patches j).U (q0 j) y n=
      BundleOneFormCoordinates.coefficients (OriginalConnectionH1Convergence.originalFrame G (PrincipalBundleAtlas.cocycle G proj d) atlas j)
        (atlas.centers j) (CompactIntrinsicEnergy.oneForm z0.val) y n)
  (hc : ∀ j,Tendsto (fun k=>q k j) atTop (𝓝 (q0 j)))

include hq hq0 hc in
/-- Canonical H1 sequence membership and curvature convergence are both
derived from the particular genuine original H1 graphs. -/
theorem trace_curvature_tendsto :
    Tendsto (fun k=>(setting G c).curvature (traceConnection k)) atTop
      (𝓝 ((setting G c).curvature ((setting G c).initialEmbedding z0))) := by
  apply ((CocycleH1CurvatureContinuity.continuous_curvature G c).tendsto z0).comp
  exact OriginalConnectionH1Convergence.tendsto G c atlas _ z0 q q0
    (fun k j=>CocycleOriginalOneFormH1Graph.initial_original_value_ae G c atlas (L k) (q k) (hq k) j) hq0 hc

include hq hg hτ hF hq0 hc in
/-- The actual source energies at the particular trace times converge
by derived intrinsic gauge invariance and genuine original H1 trace. -/
theorem source_energy_trace_tendsto (he : TraceEquation G proj d atlas s q g τ) :
    Tendsto (fun k=>sourceEnergy (τ k)) atTop
      (𝓝 ((1/2 : ℝ)*‖(setting G c).curvature ((setting G c).initialEmbedding z0)‖^2)) := by
  have hlim := half_norm_sq_tendsto (trace_curvature_tendsto G proj d atlas L q hq z0 q0 hq0 hc)
  apply hlim.congr'
  exact Filter.Eventually.of_forall fun k=>
    congrArg (fun r : ℝ=>(1/2 : ℝ)*r)
      (trace_curvature_norm_sq G proj d atlas s L q hq F hF g hg τ hτ he k)

include hτ in
private theorem source_energy_bound_from_trace {limit : ℝ}
    (hlim : Tendsto (fun k=>sourceEnergy (τ k)) atTop (𝓝 limit))
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (hYM : ∀ i : Index G c,SourceYangMills (OriginalSmoothSourceConnection.localPotential G c s i)
      (U := Ioo 0 T×ˢ(CompactBundleCover.patches i).U) (metric (CompactBundleCover.centers i)))
    {t : ℝ} (ht : t∈Ioo 0 T) : sourceEnergy t≤limit := by
  apply ge_of_tendsto hlim
  filter_upwards [hτ0.eventually (gt_mem_nhds ht.1)] with k hk
  have hstrip : Icc (τ k) t⊆Ioo 0 T := fun x hx=>
    ⟨lt_of_lt_of_le (hτ k).1 hx.1,lt_of_le_of_lt hx.2 ht.2⟩
  exact OriginalSmoothSourceAdjoint.energy_nonincreasing G c s isOpen_Ioo hYM hk.le hstrip

include hq hg hτ hF hq0 hc in
/-- Classical source monotonicity and the PARTICULAR original H1 trace
force the initial source energy bound. No energy bound or Model
curvature continuity is assumed. -/
theorem source_energy_le_initial
    (he : TraceEquation G proj d atlas s q g τ) (hτ0 : Tendsto τ atTop (𝓝 0))
    (hYM : ∀ i : Index G c,SourceYangMills (OriginalSmoothSourceConnection.localPotential G c s i)
      (U := Ioo 0 T×ˢ(CompactBundleCover.patches i).U) (metric (CompactBundleCover.centers i)))
    {t : ℝ} (ht : t∈Ioo 0 T) :
    sourceEnergy t≤(1/2 : ℝ)*‖(setting G c).curvature ((setting G c).initialEmbedding z0)‖^2 :=
  source_energy_bound_from_trace G proj d s τ hτ
    (source_energy_trace_tendsto G proj d atlas s L q hq F hF g hg τ hτ z0 q0 hq0 hc he) hτ0 hYM ht

end
end YangMillsUniqueness.Geometry.OriginalTraceCurvatureEnergyUpper
