import YangMillsUniqueness.Geometry.PrincipalAtlasReferenceCovariance
import YangMillsUniqueness.Geometry.OriginalGaugeCanonicalGraphAgreement
import YangMillsUniqueness.Geometry.CocycleInverseAffineGaugeAction

/-! The literal ORIGINAL total-potential equation gives its actual
reference-deviation equation on the genuine refinement windows.
Every chart action and principal conjugation is retained. -/
namespace YangMillsUniqueness.Geometry.OriginalGaugeAffineCoordinates
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

private theorem total_to_reference {R : Type*} [Ring R] (q qi D w a b : R)
    (hq : q*qi=1) (he : w+b=q*(w+a)*qi-D*qi) :
    b=q*a*qi-(D+w*q-q*w)*qi :=
  add_left_cancel (he.trans (InverseAffineGaugeNative.total_algebra q qi D w a hq).symm)

private theorem action_sub {rank : ℕ} (L : Domain→L[ℝ] Domain) (a b : CoefficientFiber rank) :
    NonlinearChartDifferential.action L (a-b)=
      NonlinearChartDifferential.action L a-NonlinearChartDifferential.action L b :=
  (NonlinearChartDifferential.actionL L).map_sub a b

private theorem reference_value_congr {rank : ℕ} {q p D E w a b : MatrixFiber rank}
    (hq : q=p) (hD : D=E)
    (he : b=p*a*MatrixFiber.transpose p-(E+w*p-p*w)*MatrixFiber.transpose p) :
    b=CocycleGaugeL2Multiplication.raw false q a-
      CocycleGaugeL2Multiplication.raw true q (D+w*q-q*w) := by
  rw [hq,hD]
  exact he

private theorem restriction_reference_ae {rank : ℕ} (G : ClosedMatrixGroup rank)
    (U V : Set Domain) [IsFiniteMeasure (domainMeasure U)] [IsFiniteMeasure (domainMeasure V)]
    (hVU : V⊆U) (z : WeakSobolevClosed.weakGraph (rank := rank) U)
    (w a b : Domain→CoefficientFiber rank)
    (hp : ∀ᵐ x ∂domainMeasure U,MatrixH1Restriction.value U z x∈G.carrier)
    (he : ∀ᵐ x ∂domainMeasure U,∀ n : Fin 4,
      w x n+b x n=MatrixH1Restriction.value U z x*(w x n+a x n)*
        MatrixFiber.transpose (MatrixH1Restriction.value U z x)-
        MatrixH1Restriction.gradient U z x n*MatrixFiber.transpose (MatrixH1Restriction.value U z x)) :
    ∀ᵐ x ∂domainMeasure V,∀ n : Fin 4,
      b x n=CocycleGaugeL2Multiplication.raw false
        (MatrixH1Restriction.value V (MatrixH1Restriction.operator U V hVU z) x) (a x n)-
      CocycleGaugeL2Multiplication.raw true
        (MatrixH1Restriction.value V (MatrixH1Restriction.operator U V hVU z) x)
        (PrincipalAtlasReferenceCovariance.covariant
          (MatrixH1Restriction.value V (MatrixH1Restriction.operator U V hVU z))
          (MatrixH1Restriction.gradient V (MatrixH1Restriction.operator U V hVU z)) w x n) := by
  filter_upwards [he.filter_mono (ae_mono (Measure.restrict_mono hVU le_rfl)),
    hp.filter_mono (ae_mono (Measure.restrict_mono hVU le_rfl)),
    MatrixH1Restriction.value_ae U V hVU z,MatrixH1Restriction.gradient_ae U V hVU z] with x he hp hv hD
  intro n
  exact reference_value_congr hv (congrArg (fun C : CoefficientFiber rank=>C n) hD)
    (total_to_reference _ _ _ _ _ _ (G.orthogonal _ hp) (he n))

private theorem action_reference {rank : ℕ} (L : Domain→L[ℝ] Domain)
    (q : MatrixFiber rank) (C a b : CoefficientFiber rank)
    (he : ∀ n : Fin 4,b n=CocycleGaugeL2Multiplication.raw false q (a n)-
      CocycleGaugeL2Multiplication.raw true q (C n)) :
    ∀ n : Fin 4,NonlinearChartDifferential.action L b n=
      CocycleGaugeL2Multiplication.raw false q (NonlinearChartDifferential.action L a n)-
      CocycleGaugeL2Multiplication.raw true q (NonlinearChartDifferential.action L C n) := by
  have heq : b=CocycleGaugeL2Multiplication.array false q a-CocycleGaugeL2Multiplication.array true q C :=
    PiLp.ext he
  have h := congrArg (NonlinearChartDifferential.action L) heq
  rw [action_sub,CocycleGaugeL2Multiplication.action_array,CocycleGaugeL2Multiplication.action_array] at h
  intro n
  exact congrArg (fun C : CoefficientFiber rank=>C n) h

private theorem pull_reference {rank : ℕ} (w : NonlinearChartMeasure.Window) (V : Set Domain)
    (hm : w.targetMeasure≤domainMeasure V) (q : Domain→MatrixFiber rank)
    (C a b : Domain→CoefficientFiber rank)
    (he : ∀ᵐ y ∂domainMeasure V,∀ n : Fin 4,
      b y n=CocycleGaugeL2Multiplication.raw false (q y) (a y n)-
        CocycleGaugeL2Multiplication.raw true (q y) (C y n)) :
    ∀ᵐ x ∂w.sourceMeasure,∀ n : Fin 4,
      NonlinearChartDifferential.action (fderiv ℝ w.chart x) (b (w.chart x)) n=
      CocycleGaugeL2Multiplication.raw false (q (w.chart x))
        (NonlinearChartDifferential.action (fderiv ℝ w.chart x) (a (w.chart x)) n)-
      CocycleGaugeL2Multiplication.raw true (q (w.chart x))
        (NonlinearChartDifferential.action (fderiv ℝ w.chart x) (C (w.chart x)) n) := by
  filter_upwards [(NonlinearChartRestriction.quasiFrom w hm).ae he,
    ae_restrict_mem w.open_patch.measurableSet] with x hx hmem
  rw [NonlinearChartMeasure.point_eq w.chart (w.patch_source hmem)] at hx
  exact action_reference _ _ _ _ _ hx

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
local notation "OneForm" => CocycleInverseAffineGaugeAction.OneForm G c

/-- Coefficients of the actual given global L2 one-form representative,
in any ORIGINAL principal frame and coordinate chart. -/
def coefficient (i : ι) (p : M) (a : OneForm) (x : Domain) : CoefficientFiber rank :=
  WithLp.toLp 2 (fun n=>BundleOneFormCoordinates.coefficients
    (OriginalPrincipalReference.frame G c i) p (CompactBundleL2Space.representative a) x n)

variable (atlas : PrincipalAtlasFiniteRefinement.Atlas G (PrincipalBundleAtlas.cocycle G proj d) A)
  (z0 : ∀ l : A,WeakSobolevClosed.weakGraph (rank := rank) (atlas.patches l).U)

/-- The original inverse affine gauge relation, stated for TOTAL
potentials and the GIVEN original weak H1 value and derivative. -/
def TotalEquation (a b : OneForm) : Prop := ∀ l : A,
  ∀ᵐ x ∂domainMeasure (atlas.patches l).U,∀ n : Fin 4,
    OriginalPrincipalReference.potential G c (atlas.frameIndex l) (atlas.centers l) x n+
      coefficient G proj d (atlas.frameIndex l) (atlas.centers l) b x n=
    MatrixH1Restriction.value (atlas.patches l).U (z0 l) x*
      (OriginalPrincipalReference.potential G c (atlas.frameIndex l) (atlas.centers l) x n+
        coefficient G proj d (atlas.frameIndex l) (atlas.centers l) a x n)*
          MatrixFiber.transpose (MatrixH1Restriction.value (atlas.patches l).U (z0 l) x)-
      MatrixH1Restriction.gradient (atlas.patches l).U (z0 l) x n*
        MatrixFiber.transpose (MatrixH1Restriction.value (atlas.patches l).U (z0 l) x)

variable (B : ∀ x : M,CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d) x)
  (hB : ∀ᵐ x ∂RiemannianVolume.volume,(show MatrixFiber rank from B x)∈G.carrier)
  (hz0 : ∀ l : A,MatrixH1Restriction.value (atlas.patches l).U (z0 l)
    =ᵐ[domainMeasure (atlas.patches l).U] fun y=>
      ((CocycleAdjointBundles.ambientCore G (PrincipalBundleAtlas.cocycle G proj d)).localTriv
        (atlas.frameIndex l)).continuousLinearMapAt ℝ ((chartAt Domain (atlas.centers l)).symm y)
          (B ((chartAt Domain (atlas.centers l)).symm y)))
  (j : CocycleWeakFlowSetting.Index G (PrincipalBundleAtlas.cocycle G proj d))
local notation "L" => PrincipalAtlasH1Convergence.WindowIndex G proj d atlas j
local notation "W" => PrincipalAtlasH1Convergence.targetDomain G proj d atlas j
local notation "orig" => PrincipalAtlasFiniteRefinement.originalIndex G c atlas j
local notation "ballOrig" => PrincipalAtlasFiniteRefinement.sourceBall G c atlas j
local notation "bOrig" => PrincipalAtlasFiniteRefinement.sourceCenter G c atlas j
local notation "rOrig" => PrincipalAtlasFiniteRefinement.sourceRadius G c atlas j
local notation "data" => PrincipalAtlasFiniteRefinement.transport G c atlas j
local notation "zSeq" => fun l (_ : ℕ)=>z0 l
local notation "sourceGraph" => fun q=>PrincipalAtlasH1Convergence.sourceGraph G proj d atlas zSeq j q 0
local notation "K" => fun q=>PrincipalAtlasH1LocalTransport.frameTransition G c (centers j)
  (atlas.frameIndex (orig q)) (label j)
local notation "H" => fun q=>ManifoldSobolevChart.transition (centers j) (atlas.centers (orig q))
local instance finite_source (q : L) : IsFiniteMeasure (domainMeasure (ballOrig q)) := finite_ball _ _

omit [CompactSpace M] [T2Space M] in
include hB hz0 in
private theorem proper_original_ae (l : A) :
    ∀ᵐ x ∂domainMeasure (atlas.patches l).U,
      MatrixH1Restriction.value (atlas.patches l).U (z0 l) x∈G.carrier := by
  filter_upwards [hz0 l,PrincipalGaugeAERepresentative.sectionOriginal_coefficient_ae
      G proj d B hB (atlas.frameIndex l) (atlas.centers l) (atlas.patches l) (atlas.closed_frame l),
    ae_restrict_mem (atlas.patches l).open_patch.measurableSet] with x hz hf hx
  rw [hz,←hf,PrincipalGaugeSmoothRealization.coefficient_eq G proj d
    (PrincipalGaugeAERepresentative.sectionOriginal G proj d B) (atlas.frameIndex l)
      (atlas.closed_frame l ((atlas.patches l).patch_compact hx))]
  exact G.mat_mem _

include hB hz0 in
/-- Actual source-ball equation for the ORIGINAL reference derivative;
orthogonality follows from AE properness, rather than being an input. -/
theorem source_reference_ae (a b : OneForm) (he : TotalEquation G proj d atlas z0 a b) (q : L) :
    ∀ᵐ x ∂domainMeasure (ballOrig q),∀ n : Fin 4,
      coefficient G proj d (atlas.frameIndex (orig q)) (atlas.centers (orig q)) b x n=
        CocycleGaugeL2Multiplication.raw false (SobolevTraceLinear.graphValue (sourceGraph q) x)
          (coefficient G proj d (atlas.frameIndex (orig q)) (atlas.centers (orig q)) a x n)-
        CocycleGaugeL2Multiplication.raw true (SobolevTraceLinear.graphValue (sourceGraph q) x)
          (PrincipalAtlasReferenceCovariance.covariant (SobolevTraceLinear.graphValue (sourceGraph q))
            (SobolevTraceLinear.graphGradient (sourceGraph q))
            (PrincipalAtlasReferenceCovariance.reference G c (atlas.frameIndex (orig q))
              (atlas.centers (orig q))) x n) :=
  restriction_reference_ae G (atlas.patches (orig q)).U (ballOrig q)
    (PrincipalAtlasFiniteRefinement.sourceBall_subset G c atlas j q) (z0 (orig q))
    (PrincipalAtlasReferenceCovariance.reference G c (atlas.frameIndex (orig q)) (atlas.centers (orig q)))
    (coefficient G proj d (atlas.frameIndex (orig q)) (atlas.centers (orig q)) a)
    (coefficient G proj d (atlas.frameIndex (orig q)) (atlas.centers (orig q)) b)
    (proper_original_ae G proj d atlas z0 B hB hz0 (orig q)) (he (orig q))

include hB hz0 in
/-- The ORIGINAL source equation pulled through the genuine C2 window,
including the full Jacobian on both the one-forms and the derivative. -/
theorem transported_reference_ae (a b : OneForm)
    (he : TotalEquation G proj d atlas z0 a b) (q : L) :
    ∀ᵐ x ∂domainMeasure (W q),∀ n : Fin 4,
      NonlinearChartDifferential.action (fderiv ℝ (H q) x)
        (coefficient G proj d (atlas.frameIndex (orig q)) (atlas.centers (orig q)) b (H q x)) n=
      CocycleGaugeL2Multiplication.raw false (SobolevTraceLinear.graphValue (sourceGraph q) (H q x))
        ((NonlinearChartDifferential.action (fderiv ℝ (H q) x)
          (coefficient G proj d (atlas.frameIndex (orig q)) (atlas.centers (orig q)) a (H q x))) n)-
      CocycleGaugeL2Multiplication.raw true (SobolevTraceLinear.graphValue (sourceGraph q) (H q x))
        ((NonlinearChartDifferential.action (fderiv ℝ (H q) x)
          (PrincipalAtlasReferenceCovariance.covariant (SobolevTraceLinear.graphValue (sourceGraph q))
            (SobolevTraceLinear.graphGradient (sourceGraph q))
            (PrincipalAtlasReferenceCovariance.reference G c (atlas.frameIndex (orig q))
              (atlas.centers (orig q))) (H q x))) n) := by
  let w := PrincipalAtlasH1LocalTransport.window G c (centers j) (atlas.centers (orig q))
    (atlas.frameIndex (orig q)) (label j) q.val.val (bOrig q.val.val (orig q)) (rOrig q) (data q)
  have hm : w.targetMeasure≤domainMeasure (ballOrig q) := Measure.restrict_mono
    (PrincipalAtlasFiniteRefinement.image_subset G c atlas j q) le_rfl
  exact pull_reference w (ballOrig q) hm (SobolevTraceLinear.graphValue (sourceGraph q))
    (PrincipalAtlasReferenceCovariance.covariant (SobolevTraceLinear.graphValue (sourceGraph q))
      (SobolevTraceLinear.graphGradient (sourceGraph q))
      (PrincipalAtlasReferenceCovariance.reference G c (atlas.frameIndex (orig q)) (atlas.centers (orig q))))
    (coefficient G proj d (atlas.frameIndex (orig q)) (atlas.centers (orig q)) a)
    (coefficient G proj d (atlas.frameIndex (orig q)) (atlas.centers (orig q)) b)
    (source_reference_ae G proj d atlas z0 B hB hz0 j a b he q)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
/-- The value-coordinate law is derived from the actual global one-form,
with both its chart Jacobian and its principal transition. -/
theorem coordinates_on_window (a : OneForm) (q : L) {x : Domain} (hx : x∈W q) (n : Fin 4) :
    coefficient G proj d (label j) (centers j) a x n=
      K q x*(NonlinearChartDifferential.action (fderiv ℝ (H q) x)
        (coefficient G proj d (atlas.frameIndex (orig q)) (atlas.centers (orig q)) a (H q x))) n*
          MatrixFiber.transpose (K q x) := by
  have hs := PrincipalAtlasFiniteRefinement.targetBall_within G c atlas j q hx
  have hf := PrincipalAtlasH1LocalTransport.source_frames G c (centers j) (atlas.centers (orig q))
    (atlas.frameIndex (orig q)) (label j) hs
  have ht := PrincipalAtlasH1LocalTransport.source_transition G c (centers j) (atlas.centers (orig q))
    (atlas.frameIndex (orig q)) (label j) hs
  exact (BundleOneFormTransition.coefficients_chart
    (OriginalPrincipalReference.frame G c (atlas.frameIndex (orig q)))
    (OriginalPrincipalReference.frame G c (label j)) (centers j) (atlas.centers (orig q))
      (CompactBundleL2Space.representative a) ht hf n).trans
        ((OriginalPrincipalReference.frameData G c).action (atlas.frameIndex (orig q)) (label j)
          _ hf _)

omit [T2Space M] in
/-- Actual canonical native L2 coefficients on the same intersection. -/
theorem native_coordinates_on_window_ae (a : OneForm) (q : L) :
    ∀ᵐ x ∂domainMeasure ((patches j).U∩W q),∀ n : Fin 4,
      CompactBundleL2Space.localValue j a x n=
        K q x*(NonlinearChartDifferential.action (fderiv ℝ (H q) x)
          (coefficient G proj d (atlas.frameIndex (orig q)) (atlas.centers (orig q)) a (H q x))) n*
            MatrixFiber.transpose (K q x) := by
  filter_upwards [(CompactBundleL2Space.representative_coefficients a j).filter_mono
      (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
    ae_restrict_mem ((patches j).open_patch.inter isOpen_ball).measurableSet] with x hc hx
  intro n
  have hv : coefficient G proj d (label j) (centers j) a x n=CompactBundleL2Space.localValue j a x n := hc n
  exact hv.symm.trans (coordinates_on_window G proj d atlas j a q hx.2 n)

end
end YangMillsUniqueness.Geometry.OriginalGaugeAffineCoordinates
