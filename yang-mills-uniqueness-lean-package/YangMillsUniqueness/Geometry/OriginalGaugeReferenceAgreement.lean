import YangMillsUniqueness.Geometry.OriginalGaugeCanonicalGraphAgreement
import YangMillsUniqueness.Geometry.PrincipalAtlasReferenceCovariance

/-! The SAME completed rough gauge's actual native reference derivative
is identified with the GIVEN original H1 graph on the genuine windows. -/
namespace YangMillsUniqueness.Geometry.OriginalGaugeReferenceAgreement
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
private theorem covariant_congr {rank : ℕ} {D E q p A : MatrixFiber rank}
    (hD : D=E) (hq : q=p) : D+A*q-q*A=E+A*p-p*A := by rw [hD,hq]
variable {rank : ℕ} {M Z ι A : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [TopologicalSpace Z]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "label" => CocycleCanonicalFrames.frameIndex G c
local notation "datum" => CocycleCanonicalFrames.frameData G c
variable (atlas : PrincipalAtlasFiniteRefinement.Atlas G (PrincipalBundleAtlas.cocycle G proj d) A)
  (B : ∀ x : M,CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d) x)
  (hB : ∀ᵐ x ∂RiemannianVolume.volume,(show MatrixFiber rank from B x)∈G.carrier)
  (R : CocycleProperH1Gauge.Space G (PrincipalBundleAtlas.cocycle G proj d))
  (hR : ∀ᵐ x ∂RiemannianVolume.volume,
    CocycleProperH1Gauge.representative G (PrincipalBundleAtlas.cocycle G proj d) R x=B x)
  (z0 : ∀ l : A,WeakSobolevClosed.weakGraph (rank := rank) (atlas.patches l).U)
  (hz0 : ∀ l : A,MatrixH1Restriction.value (atlas.patches l).U (z0 l)
    =ᵐ[domainMeasure (atlas.patches l).U] fun y=>
      ((CocycleAdjointBundles.ambientCore G (PrincipalBundleAtlas.cocycle G proj d)).localTriv
        (atlas.frameIndex l)).continuousLinearMapAt ℝ ((chartAt Domain (atlas.centers l)).symm y)
          (B ((chartAt Domain (atlas.centers l)).symm y)))
  (j : CocycleWeakFlowSetting.Index G (PrincipalBundleAtlas.cocycle G proj d))
local notation "L" => PrincipalAtlasH1Convergence.WindowIndex G proj d atlas j
local notation "W" => PrincipalAtlasH1Convergence.targetDomain G proj d atlas j
local notation "orig" => PrincipalAtlasFiniteRefinement.originalIndex G c atlas j
local notation "bOrig" => PrincipalAtlasFiniteRefinement.sourceCenter G c atlas j
local notation "rOrig" => PrincipalAtlasFiniteRefinement.sourceRadius G c atlas j
local notation "data" => PrincipalAtlasFiniteRefinement.transport G c atlas j
local notation "zSeq" => fun l (_ : ℕ)=>z0 l
local notation "sourceGraph" => fun q=>PrincipalAtlasH1Convergence.sourceGraph G proj d atlas zSeq j q 0
local notation "targetGraph" => fun q=>PrincipalAtlasH1Convergence.targetGraph G proj d atlas zSeq j q 0
local notation "globalGraph" => OriginalGaugeCanonicalGraphAgreement.graph G proj d R j
local notation "Q" => CocycleProperH1Gauge.localGauge G c R j
local instance finite_target (q : L) : IsFiniteMeasure (domainMeasure (W q)) := finite_ball _ _
local instance finite_inter (q : L) : IsFiniteMeasure (domainMeasure ((patches j).U∩W q)) :=
  isFiniteMeasure_of_le (domainMeasure (patches j).U) (Measure.restrict_mono inter_subset_left le_rfl)

def transition (q : L) := PrincipalAtlasH1LocalTransport.frameTransition G c (centers j)
  (atlas.frameIndex (orig q)) (label j)
def chart (q : L) := ManifoldSobolevChart.transition (centers j) (atlas.centers (orig q))

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)] in
private theorem native_reference_ae :
    ∀ᵐ x ∂domainMeasure (patches j).U,∀ a : Fin 4,
      CocycleGaugeReferenceDerivative.native G c R j x a=(Q).derivative x a+
        OriginalPrincipalReference.potential G c (label j) (centers j) x a*(Q).value.val x-
        (Q).value.val x*OriginalPrincipalReference.potential G c (label j) (centers j) x a := by
  filter_upwards [CocycleGaugeReferenceDerivative.native_ae G c R j] with x hn
  intro a
  have href : BundleFiniteCurvatureConnection.reference G datum j x a=
      OriginalPrincipalReference.potential G c (label j) (centers j) x a :=
    (OriginalPrincipalReference.canonical_potential G c j (centers j) x a).symm
  exact (hn a).trans (congrArg (fun A : MatrixFiber rank=>(Q).derivative x a+A*(Q).value.val x-(Q).value.val x*A) href)

omit [T2Space M] in
include hB hR hz0 in
private theorem values_agree (q : L) :
    (Q).value.val=ᵐ[domainMeasure ((patches j).U∩W q)] SobolevTraceLinear.graphValue (targetGraph q) := by
  have he := congrArg (MatrixH1Restriction.value ((patches j).U∩W q))
    (OriginalGaugeCanonicalGraphAgreement.restricted_graph_eq G proj d atlas B hB R hR z0 hz0 j q)
  filter_upwards [MatrixH1Restriction.value_ae (patches j).U ((patches j).U∩W q) inter_subset_left globalGraph,
    MatrixH1Restriction.value_ae (W q) ((patches j).U∩W q) inter_subset_right (targetGraph q)] with x hl hr
  exact hl.symm.trans ((congrArg (fun v : Lp (MatrixFiber rank) 2
    (domainMeasure ((patches j).U∩W q))=>v x) he).trans hr)

omit [T2Space M] in
include hB hR hz0 in
/-- Actual value matching with the SAME original graph and principal factor. -/
theorem value_on_window_ae (q : L) :
    (Q).value.val=ᵐ[domainMeasure ((patches j).U∩W q)] fun x=>transition G proj d atlas j q x*
      SobolevTraceLinear.graphValue (sourceGraph q) (chart G proj d atlas j q x)*
        MatrixFiber.transpose (transition G proj d atlas j q x) :=
  (values_agree G proj d atlas B hB R hR z0 hz0 j q).trans
    ((PrincipalAtlasH1LocalTransport.operator_value_ae G c (centers j) (atlas.centers (orig q))
      (atlas.frameIndex (orig q)) (label j) q.val.val (bOrig q.val.val (orig q)) (rOrig q)
      (data q) (PrincipalAtlasFiniteRefinement.sourceRadius_pos G c atlas j q) (sourceGraph q)).filter_mono
      (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)))

include hB hR hz0 in
/-- The SAME constructed global reference derivative is the transported
ORIGINAL weak gradient plus reference commutator, with all chart factors. -/
theorem native_on_window_ae (q : L) :
    ∀ᵐ x ∂domainMeasure ((patches j).U∩W q),∀ a : Fin 4,
      CocycleGaugeReferenceDerivative.native G c R j x a=
        transition G proj d atlas j q x*
          (NonlinearChartDifferential.action (fderiv ℝ (chart G proj d atlas j q) x)
            (PrincipalAtlasReferenceCovariance.covariant (SobolevTraceLinear.graphValue (sourceGraph q))
              (SobolevTraceLinear.graphGradient (sourceGraph q))
              (PrincipalAtlasReferenceCovariance.reference G c (atlas.frameIndex (orig q))
                (atlas.centers (orig q))) (chart G proj d atlas j q x))) a*
          MatrixFiber.transpose (transition G proj d atlas j q x) := by
  filter_upwards [(native_reference_ae G proj d R j).filter_mono
      (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
    OriginalGaugeCanonicalGraphAgreement.gradient_ae G proj d atlas B hB R hR z0 hz0 j q,
    values_agree G proj d atlas B hB R hR z0 hz0 j q,
    (PrincipalAtlasReferenceCovariance.operator_covariant_ae G c (centers j) (atlas.centers (orig q))
      (atlas.frameIndex (orig q)) (label j) q.val.val (bOrig q.val.val (orig q)) (rOrig q)
      (data q) (PrincipalAtlasFiniteRefinement.sourceRadius_pos G c atlas j q) (sourceGraph q)).filter_mono
        (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))] with x hn hD hq hc
  intro a
  exact (hn a).trans ((covariant_congr (congrArg (fun D : CoefficientFiber rank=>D a) hD) hq).trans (hc a))

end
end YangMillsUniqueness.Geometry.OriginalGaugeReferenceAgreement
