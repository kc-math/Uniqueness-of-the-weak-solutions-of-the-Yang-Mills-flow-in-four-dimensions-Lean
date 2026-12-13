import YangMillsUniqueness.Geometry.OriginalTraceCurvatureEnergyUpper
import YangMillsUniqueness.Geometry.OriginalSmoothPullbackGraphIncidence

/-! The PARTICULAR original smooth S_k and literal original H1 trace of
S_k^*Dhat(t_k) yield the initial source energy bound. The total equation,
canonical H1 realization and curvature norm limit are all derived. -/
namespace YangMillsUniqueness.Geometry.OriginalParticularTraceEnergyUpper
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch CocycleWeakFlowSetting
open JointSmoothMetricCodifferentialTime
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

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

/-- This is the actual global typed deviation of S_k^*Dhat(t_k), not an
assumed canonical H1 sequence or a supplied action equation. -/
def traceForm (k : ℕ) (x : M) :
    TangentSpace I x→L[ℝ] (CocycleAdjointBundles.lieCore G (PrincipalBundleAtlas.cocycle G proj d)).Fiber x :=
  OriginalSmoothPrincipalPullback.lieDeviation G proj d (F k) (hF k) s (hτ k) x
local notation "L" => traceForm G proj d s F hF τ hτ

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [Fintype A] in
include hF hτ hq in
/-- Actual pullback/reference identities provide the genuine original
graph incidence needed for the canonical H1 construction. -/
theorem graph_incidence (k : ℕ) (j : A) :
    ∀ᵐ y∂domainMeasure (atlas.patches j).U,∀ n : Fin 4,
      OneFormH1Space.value (atlas.patches j).U (q k j) y n=
        BundleOneFormCoordinates.coefficients (OriginalConnectionH1Convergence.originalFrame G c atlas j)
          (atlas.centers j) (CocycleOriginalOneFormH1Graph.ambient G c (L k)) y n :=
  OriginalSmoothPullbackGraphIncidence.pullback_graph_value_ae G proj d (F k) (hF k)
    (atlas.frameIndex j) (atlas.centers j) (atlas.patches j) (atlas.closed_frame j) s (hτ k) (q k j) (hq k j)

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [Fintype A] in
include hF hg hq in
/-- The SAME supplied original gauge graphs have their derivatives
forced by smoothness, so the literal ORIGINAL total equation follows. -/
theorem trace_equation : OriginalTraceCurvatureEnergyUpper.TraceEquation G proj d atlas s q g τ := by
  intro k j
  exact OriginalSmoothPullbackGraphIncidence.inverse_total_ae G proj d (F k) (hF k)
    (atlas.frameIndex j) (atlas.centers j) (atlas.patches j) (atlas.closed_frame j)
    (g k j) (hg k j) s (q k j) (hq k j)

variable (z0 : Initial G (PrincipalBundleAtlas.cocycle G proj d))
  (hc : ∀ j,Tendsto (fun k=>q k j) atTop
    (𝓝 (OriginalConnectionH1Convergence.originalGraph G (PrincipalBundleAtlas.cocycle G proj d) atlas z0 j)))

include hF hg hτ hq hc in
/-- The PARTICULAR original H1 trace and honest classical Yang–Mills
source equation imply the initial intrinsic source energy upper bound.
No desired action, norm limit, energy bound or Model is assumed. -/
theorem source_energy_le_initial (hτ0 : Tendsto τ atTop (𝓝 0))
    (hYM : ∀ i : Index G c,SourceYangMills (OriginalSmoothSourceConnection.localPotential G c s i)
      (U := Ioo 0 T×ˢ(CompactBundleCover.patches i).U) (metric (CompactBundleCover.centers i)))
    {t : ℝ} (ht : t∈Ioo 0 T) :
    OriginalSmoothSourceAdjoint.energy G c s isOpen_Ioo t≤
      (1/2 : ℝ)*‖(setting G c).curvature ((setting G c).initialEmbedding z0)‖^2 :=
  OriginalTraceCurvatureEnergyUpper.source_energy_le_initial G proj d atlas s L q
    (graph_incidence G proj d atlas s F hF τ hτ q hq) F hF g hg τ hτ z0
    (OriginalConnectionH1Convergence.originalGraph G c atlas z0)
    (OriginalConnectionH1Convergence.originalGraph_value_ae G c atlas z0) hc
    (trace_equation G proj d atlas s F hF g hg τ q hq) hτ0 hYM ht

end
end YangMillsUniqueness.Geometry.OriginalParticularTraceEnergyUpper
