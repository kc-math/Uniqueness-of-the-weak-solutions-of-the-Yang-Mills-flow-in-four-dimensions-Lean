import YangMillsUniqueness.Geometry.PrincipalAtlasFiniteRefinement
import YangMillsUniqueness.Geometry.PrincipalGaugeSmoothRealization
import YangMillsUniqueness.Geometry.CocycleGaugeNativeH1Comparison
import YangMillsUniqueness.Spatial.FiniteMatrixH1CoverComparison

/-! Literal original-atlas matrix H1 Cauchy control passes to the SAME
canonical gauges. All refinement windows are the actual fixed geometric
choices, and gradient matching is derived on their intersections. -/
namespace YangMillsUniqueness.Geometry.PrincipalAtlasH1Convergence
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric WeakSobolevClosed
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

variable {rank : ℕ} {M Z ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [TopologicalSpace Z]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
local notation "J" => CompactBundleCover.indices (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "frameIndex" => CocycleCanonicalFrames.frameIndex G c

variable {A : Type*} (a : PrincipalAtlasFiniteRefinement.Atlas G (PrincipalBundleAtlas.cocycle G proj d) A)
  (F : ℕ→PrincipalGaugeOriginalClassification.Automorphism G proj d)
  (hF : ∀ n,PrincipalGaugeSmoothRealization.Smooth G proj d (F n))
  (z : ∀ l : A,ℕ→weakGraph (rank := rank) (a.patches l).U)

local notation "S" => fun n=>PrincipalGaugeSmoothRealization.realization G proj d (F n) (hF n)
local notation "Q" => fun n j=>CocycleProperH1Gauge.localGauge G c (S n) j

/-- The full canonical weak H1 graph of the actual realized smooth gauge. -/
def canonicalGraph (j : J) (n : ℕ) : weakGraph (rank := rank) (patches j).U :=
  ⟨(WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm ((Q n j).value.val,(Q n j).derivative),
    (mem_weakGraph_iff _ _).mpr (Q n j).weak_gradient⟩

omit [T2Space M] in
include hF in
theorem canonical_value_ae (j : J) (n : ℕ) :
    MatrixH1Restriction.value (patches j).U (canonicalGraph G proj d F hF j n)
      =ᵐ[domainMeasure (patches j).U] fun y=>G.mat (PrincipalGaugeAutomorphism.coordinate G c
        (PrincipalGaugeOriginalClassification.multiplier G proj d (F n)) (frameIndex j)
          ((chartAt Domain (centers j)).symm y)) := by
  filter_upwards [PrincipalGaugeSmoothRealization.localGauge_value_ae G proj d (F n) (hF n) j,
    ae_restrict_mem (patches j).open_patch.measurableSet] with y hv hy
  change (Q n j).value.val y=_
  rw [hv]
  exact PrincipalGaugeSmoothRealization.coefficient_eq G proj d (F n) (frameIndex j)
    (CompactBundleCover.pointPatch_frame (rank := rank) (E := AmbientFiber) j.val
      ((patches j).patch_compact hy))

variable (j : CocycleWeakFlowSetting.Index G (PrincipalBundleAtlas.cocycle G proj d))
abbrev WindowIndex : Type := ↥(PrincipalAtlasFiniteRefinement.indices G c a j)
local notation "L" => WindowIndex G proj d a j
local notation "orig" => PrincipalAtlasFiniteRefinement.originalIndex G c a j
local notation "sourceBall" => PrincipalAtlasFiniteRefinement.sourceBall G c a j
local notation "sourceCenter" => PrincipalAtlasFiniteRefinement.sourceCenter G c a j
local notation "sourceRadius" => PrincipalAtlasFiniteRefinement.sourceRadius G c a j
local notation "transport" => PrincipalAtlasFiniteRefinement.transport G c a j
def targetDomain (q : L) : Set Domain := PrincipalAtlasFiniteRefinement.targetBall G c a j q.val
local notation "targetBall" => targetDomain G proj d a j

local instance finite_source (q : L) : IsFiniteMeasure (domainMeasure (sourceBall q)) :=
  finite_ball _ _
local instance finite_target (q : L) : IsFiniteMeasure (domainMeasure (targetBall q)) :=
  finite_ball _ _

/-- Restrict the original full-patch graph to the ACTUAL chosen source ball. -/
def sourceGraph (q : L) (n : ℕ) : weakGraph (rank := rank) (sourceBall q) :=
  MatrixH1Restriction.operator (a.patches (orig q)).U (sourceBall q)
    (PrincipalAtlasFiniteRefinement.sourceBall_subset G c a j q) (z (orig q) n)

/-- The ACTUAL chart/principal-frame operator on the chosen source graph. -/
def targetGraph (q : L) (n : ℕ) : weakGraph (rank := rank) (targetBall q) :=
  PrincipalAtlasH1LocalTransport.operator G c (centers j) (a.centers (orig q))
    (a.frameIndex (orig q)) (frameIndex j) q.val.val (sourceCenter q.val.val (orig q)) (sourceRadius q)
    (transport q) (PrincipalAtlasFiniteRefinement.sourceRadius_pos G c a j q)
    (sourceGraph G proj d a z j q n)

variable (hz : ∀ l : A,∀ n,MatrixH1Restriction.value (a.patches l).U (z l n)
  =ᵐ[domainMeasure (a.patches l).U] fun y=>PrincipalGaugeSmoothRealization.coefficient G proj d (F n)
    (a.frameIndex l) ((chartAt Domain (a.centers l)).symm y))

include hz

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] in
theorem original_value_ae (l : A) (n : ℕ) :
    MatrixH1Restriction.value (a.patches l).U (z l n)=ᵐ[domainMeasure (a.patches l).U]
      fun y=>G.mat (PrincipalGaugeAutomorphism.coordinate G c
        (PrincipalGaugeOriginalClassification.multiplier G proj d (F n)) (a.frameIndex l)
          ((chartAt Domain (a.centers l)).symm y)) := by
  filter_upwards [hz l n,ae_restrict_mem (a.patches l).open_patch.measurableSet] with y he hy
  rw [he]
  exact PrincipalGaugeSmoothRealization.coefficient_eq G proj d (F n) (a.frameIndex l)
    (a.closed_frame l ((a.patches l).patch_compact hy))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [IsManifold I (⊤ : ℕ∞) M] in
theorem source_value_ae (q : L) (n : ℕ) :
    SobolevTraceLinear.graphValue (sourceGraph G proj d a z j q n)=ᵐ[domainMeasure (sourceBall q)]
      fun y=>G.mat (PrincipalGaugeAutomorphism.coordinate G c
        (PrincipalGaugeOriginalClassification.multiplier G proj d (F n)) (a.frameIndex (orig q))
          ((chartAt Domain (a.centers (orig q))).symm y)) :=
  (MatrixH1Restriction.value_ae (a.patches (orig q)).U (sourceBall q)
    (PrincipalAtlasFiniteRefinement.sourceBall_subset G c a j q) (z (orig q) n)).trans
      ((original_value_ae G proj d a F z hz (orig q) n).filter_mono
        (ae_mono (Measure.restrict_mono (PrincipalAtlasFiniteRefinement.sourceBall_subset G c a j q) le_rfl)))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem target_value_ae (q : L) (n : ℕ) :
    MatrixH1Restriction.value (targetBall q) (targetGraph G proj d a z j q n)
      =ᵐ[domainMeasure (targetBall q)] fun y=>G.mat (PrincipalGaugeAutomorphism.coordinate G c
        (PrincipalGaugeOriginalClassification.multiplier G proj d (F n)) (frameIndex j)
          ((chartAt Domain (centers j)).symm y)) :=
  PrincipalAtlasH1LocalTransport.operator_principal_value_ae G c (centers j) (a.centers (orig q))
    (a.frameIndex (orig q)) (frameIndex j) q.val.val (sourceCenter q.val.val (orig q)) (sourceRadius q)
    (transport q) (PrincipalAtlasFiniteRefinement.sourceRadius_pos G c a j q)
    (PrincipalGaugeOriginalClassification.multiplier G proj d (F n)) (sourceGraph G proj d a z j q n)
    (source_value_ae G proj d a F z j hz q n)

omit hz hF [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem target_cauchy (hC : ∀ l : A,CauchySeq (z l)) (q : L) :
    CauchySeq (targetGraph G proj d a z j q) := by
  have hs := MatrixH1Restriction.operator_cauchy (a.patches (orig q)).U (sourceBall q)
    (PrincipalAtlasFiniteRefinement.sourceBall_subset G c a j q) (hC (orig q))
  exact (PrincipalAtlasH1LocalTransport.operator G c (centers j) (a.centers (orig q))
    (a.frameIndex (orig q)) (frameIndex j) q.val.val (sourceCenter q.val.val (orig q)) (sourceRadius q)
    (transport q) (PrincipalAtlasFiniteRefinement.sourceRadius_pos G c a j q)).uniformContinuous.comp_cauchySeq hs

omit [T2Space M] in
/-- The SAME canonical graph is Cauchy, derived from the literal original
matrix H1 graphs and the genuine fixed finite refinement. -/
theorem canonical_cauchy (hC : ∀ l : A,CauchySeq (z l)) :
    CauchySeq (canonicalGraph G proj d F hF j) := by
  apply FiniteMatrixH1CoverComparison.cauchy_of_local (patches j).U targetBall
    (patches j).open_patch (fun _=>isOpen_ball)
    (fun y hy=>PrincipalAtlasFiniteRefinement.covers G c a j ((patches j).patch_compact hy))
    (canonicalGraph G proj d F hF j) (targetGraph G proj d a z j)
  · intro n q
    exact ((canonical_value_ae G proj d F hF j n).filter_mono
      (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))).trans
        ((target_value_ae G proj d a F z j hz q n).filter_mono
          (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))).symm
  · exact target_cauchy G proj d a z j hC

omit [T2Space M] in
/-- Ordinary native matrix values are Cauchy for the SAME realized gauges. -/
theorem native_values_cauchy (hC : ∀ l : A,CauchySeq (z l)) :
    CauchySeq (fun n=>(Q n j).value.val) :=
  (MatrixH1Restriction.value (rank := rank) (patches j).U).uniformContinuous.comp_cauchySeq
    (canonical_cauchy G proj d a F hF z j hz hC)

omit [T2Space M] in
/-- Ordinary native weak gradients are Cauchy, with no gradient matching input. -/
theorem native_gradients_cauchy (hC : ∀ l : A,CauchySeq (z l)) :
    CauchySeq (fun n=>(Q n j).derivative) :=
  (MatrixH1Restriction.gradient (rank := rank) (patches j).U).uniformContinuous.comp_cauchySeq
    (canonical_cauchy G proj d a F hF z j hz hC)

omit j in
/-- Literal original matrix-H1 Cauchy control implies the already constructed
intrinsic zero-form/reference-derivative Cauchy condition. -/
theorem intrinsic_cauchy (hC : ∀ l : A,CauchySeq (z l)) :
    CocycleGaugeIntrinsicCompletion.IntrinsicCauchy G c S :=
  CocycleGaugeNativeH1Comparison.of_native_cauchy G c S
    (fun j=>native_values_cauchy G proj d a F hF z j hz hC)
    (fun j=>native_gradients_cauchy G proj d a F hF z j hz hC)

end
end YangMillsUniqueness.Geometry.PrincipalAtlasH1Convergence
