import YangMillsUniqueness.Geometry.OriginalParticularTraceEnergyUpper
import YangMillsUniqueness.Geometry.OriginalGaugeIntrinsicCurvatureEnergy
import YangMillsUniqueness.Geometry.CocycleCurvatureEnergyUpperLimit

/-! The SAME particular original smooth gauge approximation and literal
fixed-S0 total relation transfer the derived source-energy bound to the
physical connection. Strong coefficient trace then forces strong
intrinsic curvature trace, with no Model or physical positive-time H1. -/
namespace YangMillsUniqueness.Geometry.OriginalPhysicalCurvatureTrace
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch CocycleWeakFlowSetting
open JointSmoothMetricCodifferentialTime
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

private theorem bound_of_energy_equal {x y e : ℝ} (h : x=y)
    (hb : (1/2 : ℝ)*y≤(1/2 : ℝ)*e) : x≤e := by linarith

private theorem extend_representative {H : Type*} {P Q R : H→Prop}
    (h : ∃ x,P x∧Q x) (hr : ∀ x,P x→R x) : ∃ x,P x∧Q x∧R x := by
  obtain ⟨x,hp,hq⟩ := h
  exact ⟨x,hp,hq,hr x hp⟩

private theorem use_representative {H : Type*} {P Q : H→Prop} {Z : Prop}
    (h : ∃ x,P x∧Q x) (hz : ∀ x,P x→Z) : Z := by
  obtain ⟨x,hp,_hq⟩ := h
  exact hz x hp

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

/-- The faithful fixed-S0 original relation is literal total-potential
data. No global affine action or norm identity is assumed. -/
def OriginalEquation : Prop := ∀ t,t∈Ioo 0 T→∀ j,
  ∀ᵐ y∂domainMeasure (atlas.patches j).U,∀ n : Fin 4,
    s.potential t (atlas.frameIndex j) ((chartAt Domain (atlas.centers j)).symm y)
        (frame (atlas.centers j) ((chartAt Domain (atlas.centers j)).symm y) n)=
      MatrixH1Restriction.value (atlas.patches j).U (g0 j) y*
        (OriginalPrincipalReference.potential G c (atlas.frameIndex j) (atlas.centers j) y n+
          OriginalGaugeAffineCoordinates.coefficient G proj d (atlas.frameIndex j) (atlas.centers j)
            (CocycleInverseAffineGaugeAction.physicalDeviation G c ((setting G c).coefficient (X t))) y n)*
          MatrixFiber.transpose (MatrixH1Restriction.value (atlas.patches j).U (g0 j) y)-
      MatrixH1Restriction.gradient (atlas.patches j).U (g0 j) y n*
        MatrixFiber.transpose (MatrixH1Restriction.value (atlas.patches j).U (g0 j) y)

omit [Fintype A]
  [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
/-- The literal original source coordinates derive the actual original
total equation for the SAME physical connection and fixed gauge graph. -/
theorem original_total_equation (he : OriginalEquation G proj d atlas s g0 X)
    {t : ℝ} (ht : t∈Ioo 0 T) :
    OriginalGaugeAffineCoordinates.TotalEquation G proj d atlas g0
      (CocycleInverseAffineGaugeAction.physicalDeviation G c ((setting G c).coefficient (X t)))
      (CocycleSmoothDeviationCoordinates.ambient G c (source t)) := by
  intro j
  filter_upwards [he t ht j,
    OriginalSmoothSourceTotalCoordinates.total_potential_ae G proj d s isOpen_Ioo
      (atlas.frameIndex j) (atlas.centers j) (atlas.patches j) (atlas.closed_frame j) ht] with y he hs
  intro n
  exact (hs n).trans (he n)

include hB0 hg0 hF hg hH1 in
/-- The particular ORIGINAL H1 approximation constructs the fixed AE
proper gauge's ONE canonical H1 representative. -/
theorem exists_representing_limit : ∃ R : CocycleProperH1Gauge.Space G c,
    (∀ᵐ x∂RiemannianVolume.volume,CocycleProperH1Gauge.representative G c R x=B0 x) ∧
    Tendsto (fun k=>CocycleGaugeIntrinsicCompletion.pairEnergy G c
      (PrincipalGaugeSmoothRealization.realization G proj d (F k) (hF k)) R) atTop (𝓝 0) :=
  PrincipalGaugeOriginalAEH1Realization.exists_representing_limit G proj d atlas B0 hB0 g0 hg0
    F hF (fun j k=>g k j) (fun j k=>hg k j) hH1

omit [Fintype A]
  [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))] in
include hB0 hg0 in
/-- Actual weak covariance gives the SAME physical/source intrinsic
norm identity from the literal original fixed-gauge relation. -/
theorem curvature_norm_sq (R : CocycleProperH1Gauge.Space G c)
    (hR : ∀ᵐ x∂RiemannianVolume.volume,CocycleProperH1Gauge.representative G c R x=B0 x)
    (he : OriginalEquation G proj d atlas s g0 X) {t : ℝ} (ht : t∈Ioo 0 T) :
    ‖(setting G c).curvature (X t)‖^2=‖(setting G c).curvature (sourceConnection t)‖^2 :=
  OriginalGaugeIntrinsicCurvatureEnergy.curvature_norm_sq_of_original_total G proj d atlas
    B0 hB0 g0 hg0 s isOpen_Ioo R hR (X t) ht
    (original_total_equation G proj d atlas s g0 X he ht)

include hB0 hg0 hF hg hH1 in
/-- The SAME particular smooth H1 approximation constructs ONE proper
H1 representative of the fixed AE gauge and derives all physical/source
intrinsic curvature-energy equalities. -/
theorem exists_representing_curvature_energies (he : OriginalEquation G proj d atlas s g0 X) :
    ∃ R : CocycleProperH1Gauge.Space G c,
      (∀ᵐ x∂RiemannianVolume.volume,CocycleProperH1Gauge.representative G c R x=B0 x) ∧
      Tendsto (fun k=>CocycleGaugeIntrinsicCompletion.pairEnergy G c
        (PrincipalGaugeSmoothRealization.realization G proj d (F k) (hF k)) R) atTop (𝓝 0) ∧
      ∀ t,t∈Ioo 0 T→‖(setting G c).curvature (X t)‖^2=
        ‖(setting G c).curvature (sourceConnection t)‖^2 := by
  apply extend_representative (exists_representing_limit G proj d atlas F hF g hg B0 hB0 g0 hg0 hH1)
  intro R hR t ht
  exact curvature_norm_sq G proj d atlas s B0 hB0 g0 hg0 X R hR he ht

variable (z0 : Initial G (PrincipalBundleAtlas.cocycle G proj d))
  (hc : ∀ j,Tendsto (fun k=>q k j) atTop
    (𝓝 (OriginalConnectionH1Convergence.originalGraph G (PrincipalBundleAtlas.cocycle G proj d) atlas z0 j)))

include hB0 hg0 hF hg hH1 hτ hq hc in
/-- The physical curvature-energy upper bound follows from the actual
particular source trace and fixed-S0 relation, rather than being input. -/
theorem curvature_energy_le_initial (he : OriginalEquation G proj d atlas s g0 X)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (hYM : ∀ i : Index G c,SourceYangMills (OriginalSmoothSourceConnection.localPotential G c s i)
      (U := Ioo 0 T×ˢ(CompactBundleCover.patches i).U) (metric (CompactBundleCover.centers i)))
    {t : ℝ} (ht : t∈Ioo 0 T) :
    ‖(setting G c).curvature (X t)‖^2≤
      ‖(setting G c).curvature ((setting G c).initialEmbedding z0)‖^2 := by
  apply use_representative (exists_representing_limit G proj d atlas F hF g hg B0 hB0 g0 hg0 hH1)
  intro R hR
  have heq := curvature_norm_sq G proj d atlas s B0 hB0 g0 hg0 X R hR he ht
  have hb := OriginalParticularTraceEnergyUpper.source_energy_le_initial
    G proj d atlas s F hF g hg τ hτ q hq z0 hc hτ0 hYM ht
  change (1/2 : ℝ)*‖(setting G c).curvature (sourceConnection t)‖^2≤
    (1/2 : ℝ)*‖(setting G c).curvature ((setting G c).initialEmbedding z0)‖^2 at hb
  exact bound_of_energy_equal heq hb

include hB0 hg0 hF hg hH1 hτ hq hc in
/-- Genuine original strong coefficient trace and the DERIVED energy
upper bound force strong intrinsic curvature trace at zero. There is no
Model, physical positive-time H1, weak-curvature or norm-limit premise. -/
theorem curvature_tendsto_zero (he : OriginalEquation G proj d atlas s g0 X)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (hYM : ∀ i : Index G c,SourceYangMills (OriginalSmoothSourceConnection.localPotential G c s i)
      (U := Ioo 0 T×ˢ(CompactBundleCover.patches i).U) (metric (CompactBundleCover.centers i)))
    (ha : Tendsto (fun t=>(setting G c).coefficient (X t)) (𝓝[>] (0 : ℝ))
      (𝓝 ((setting G c).coefficient ((setting G c).initialEmbedding z0)))) :
    Tendsto (fun t=>(setting G c).curvature (X t)) (𝓝[>] (0 : ℝ))
      (𝓝 ((setting G c).curvature ((setting G c).initialEmbedding z0))) := by
  apply CocycleCurvatureEnergyUpperLimit.curvature_tendsto_of_energy_le G c X
    ((setting G c).initialEmbedding z0) ha
  have hT : (0 : ℝ)<T := (hτ 0).1.trans (hτ 0).2
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  exact curvature_energy_le_initial G proj d atlas s F hF g hg τ hτ q hq
    B0 hB0 g0 hg0 hH1 X z0 hc he hτ0 hYM ht

end
end YangMillsUniqueness.Geometry.OriginalPhysicalCurvatureTrace
