import YangMillsUniqueness.Geometry.PrincipalAtlasH1Convergence
import YangMillsUniqueness.Geometry.PrincipalGaugeAERepresentative

/-! The GIVEN original H1 graphs and SAME represented global rough gauge
agree as full weak H1 graphs on the actual refinement intersections. -/
namespace YangMillsUniqueness.Geometry.OriginalGaugeCanonicalGraphAgreement
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric WeakSobolevClosed
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {M Z ι A : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [TopologicalSpace Z]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "μ" => RiemannianVolume.volume (M := M)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "label" => CocycleCanonicalFrames.frameIndex G c

variable (a : PrincipalAtlasFiniteRefinement.Atlas G (PrincipalBundleAtlas.cocycle G proj d) A)
  (B : ∀ x : M,CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d) x)
  (hB : ∀ᵐ x ∂RiemannianVolume.volume,(show MatrixFiber rank from B x)∈G.carrier)
  (R : CocycleProperH1Gauge.Space G (PrincipalBundleAtlas.cocycle G proj d))
  (hR : ∀ᵐ x ∂RiemannianVolume.volume,
    CocycleProperH1Gauge.representative G (PrincipalBundleAtlas.cocycle G proj d) R x=B x)
  (z0 : ∀ l : A,weakGraph (rank := rank) (a.patches l).U)
  (hz0 : ∀ l : A,MatrixH1Restriction.value (a.patches l).U (z0 l)
    =ᵐ[domainMeasure (a.patches l).U] fun y=>
      ((CocycleAdjointBundles.ambientCore G (PrincipalBundleAtlas.cocycle G proj d)).localTriv
        (a.frameIndex l)).continuousLinearMapAt ℝ ((chartAt Domain (a.centers l)).symm y)
          (B ((chartAt Domain (a.centers l)).symm y)))
local notation "F0" => PrincipalGaugeAERepresentative.sectionOriginal G proj d B
local notation "zSeq" => fun l (_ : ℕ)=>z0 l

/-- The actual full canonical graph of the SAME represented rough gauge. -/
def graph (j : CocycleWeakFlowSetting.Index G (PrincipalBundleAtlas.cocycle G proj d)) :
    weakGraph (rank := rank) (patches j).U :=
  ⟨(WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
    ((CocycleProperH1Gauge.localGauge G c R j).value.val,(CocycleProperH1Gauge.localGauge G c R j).derivative),
    (mem_weakGraph_iff _ _).mpr (CocycleProperH1Gauge.localGauge G c R j).weak_gradient⟩

include hB hz0 in
omit [CompactSpace M] in
private theorem original_value_ae (l : A) : MatrixH1Restriction.value (a.patches l).U (z0 l)
    =ᵐ[domainMeasure (a.patches l).U] fun y=>PrincipalGaugeSmoothRealization.coefficient G proj d F0
      (a.frameIndex l) ((chartAt Domain (a.centers l)).symm y) :=
  (hz0 l).trans (Filter.EventuallyEq.symm (PrincipalGaugeAERepresentative.sectionOriginal_coefficient_ae
    G proj d B hB (a.frameIndex l) (a.centers l) (a.patches l) (a.closed_frame l)))

include hB hR in
private theorem canonical_value_ae (j : CocycleWeakFlowSetting.Index G (PrincipalBundleAtlas.cocycle G proj d)) :
    MatrixH1Restriction.value (patches j).U (graph G proj d R j)=ᵐ[domainMeasure (patches j).U]
      fun y=>G.mat (PrincipalGaugeAutomorphism.coordinate G c
        (PrincipalGaugeOriginalClassification.multiplier G proj d F0) (label j)
          ((chartAt Domain (centers j)).symm y)) := by
  have hRF0 : CocycleProperH1Gauge.representative G c R=ᵐ[μ]
      PrincipalGaugeSmoothRealization.associatedSection G proj d F0 :=
    Filter.EventuallyEq.trans hR (Filter.EventuallyEq.symm
      (PrincipalGaugeAERepresentative.sectionOriginal_ae G proj d μ B hB))
  filter_upwards [CocycleProperH1Gauge.localGauge_value_ae G c R j,
    (RiemannianPatchAE.ae_iff (patches j)).mp (ae_restrict_of_ae hRF0),
    ae_restrict_mem (patches j).open_patch.measurableSet] with y hv he hy
  have hf := CompactBundleCover.pointPatch_frame (rank := rank) (E := AmbientFiber) j.val
    ((patches j).patch_compact hy)
  change (CocycleProperH1Gauge.localGauge G c R j).value.val y=_
  change (CocycleProperH1Gauge.localGauge G c R j).value.val y=
    (frames j).continuousLinearMapAt ℝ _ (CocycleProperH1Gauge.representative G c R _) at hv
  exact hv.trans ((congrArg ((frames j).continuousLinearMapAt ℝ _) he).trans
    ((PrincipalGaugeSmoothRealization.section_coordinates G proj d F0 j hf).trans
      (PrincipalGaugeSmoothRealization.coefficient_eq G proj d F0 (label j) hf)))

variable (j : CocycleWeakFlowSetting.Index G (PrincipalBundleAtlas.cocycle G proj d))
local notation "L" => PrincipalAtlasH1Convergence.WindowIndex G proj d a j
local notation "W" => PrincipalAtlasH1Convergence.targetDomain G proj d a j
local notation "target" => fun q=>PrincipalAtlasH1Convergence.targetGraph G proj d a zSeq j q 0
local instance finite_target (q : L) : IsFiniteMeasure (domainMeasure (W q)) := finite_ball _ _
local instance finite_inter (q : L) : IsFiniteMeasure (domainMeasure ((patches j).U∩W q)) :=
  isFiniteMeasure_of_le (domainMeasure (patches j).U) (Measure.restrict_mono inter_subset_left le_rfl)

include hB hz0 in
private theorem target_value_ae (q : L) :
    MatrixH1Restriction.value (W q) (target q)=ᵐ[domainMeasure (W q)] fun y=>
      G.mat (PrincipalGaugeAutomorphism.coordinate G c
        (PrincipalGaugeOriginalClassification.multiplier G proj d F0) (label j)
          ((chartAt Domain (centers j)).symm y)) :=
  PrincipalAtlasH1Convergence.target_value_ae G proj d a (fun _=>F0) zSeq j
    (fun l _=>original_value_ae G proj d a B hB z0 hz0 l) q 0

include hB hR hz0 in
/-- Weak-gradient uniqueness derives the FULL same-field graph identity;
the intersection is essential because the target ball can leave canonical K. -/
theorem restricted_graph_eq (q : L) :
    MatrixH1Restriction.operator (patches j).U ((patches j).U∩W q) inter_subset_left (graph G proj d R j)=
      MatrixH1Restriction.operator (W q) ((patches j).U∩W q) inter_subset_right (target q) := by
  apply FiniteMatrixH1CoverComparison.restriction_eq (patches j).U W (patches j).open_patch
    (fun _=>isOpen_ball) (graph G proj d R j) target q
  exact ((canonical_value_ae G proj d B hB R hR j).filter_mono
    (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))).trans
      (Filter.EventuallyEq.symm ((target_value_ae G proj d a B hB z0 hz0 j q).filter_mono
        (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))))

include hB hR hz0 in
/-- The actual ordinary weak derivatives agree without a derivative premise. -/
theorem gradient_ae (q : L) :
    MatrixH1Restriction.gradient (patches j).U (graph G proj d R j)=ᵐ[domainMeasure ((patches j).U∩W q)]
      MatrixH1Restriction.gradient (W q) (target q) := by
  have he := congrArg (MatrixH1Restriction.gradient ((patches j).U∩W q))
    (restricted_graph_eq G proj d a B hB R hR z0 hz0 j q)
  filter_upwards [MatrixH1Restriction.gradient_ae (patches j).U ((patches j).U∩W q) inter_subset_left
      (graph G proj d R j),
    MatrixH1Restriction.gradient_ae (W q) ((patches j).U∩W q) inter_subset_right (target q)] with x hl hr
  exact hl.symm.trans ((congrArg (fun v : Lp (CoefficientFiber rank) 2
    (domainMeasure ((patches j).U∩W q))=>v x) he).trans hr)

end
end YangMillsUniqueness.Geometry.OriginalGaugeCanonicalGraphAgreement
