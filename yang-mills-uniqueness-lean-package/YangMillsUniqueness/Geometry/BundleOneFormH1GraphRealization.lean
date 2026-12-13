import YangMillsUniqueness.Geometry.BundleAtlasGluing
import YangMillsUniqueness.Geometry.BundleAtlasL2Space
import YangMillsUniqueness.Geometry.OriginalConnectionH1Convergence
import YangMillsUniqueness.Geometry.CocycleInverseAffineGaugeAction

/-! Genuine original one-form H1 graphs of ONE global bundle one-form
construct a compatible H1 atlas. Every chart Jacobian and bundle frame
change is derived; compatibility is not a supplied condition. -/
namespace YangMillsUniqueness.Geometry.BundleOneFormH1GraphRealization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch ManifoldSobolevChart
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M=>TangentSpace I x)]
  {E : M→Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x,NormedAddCommGroup (E x)] [∀ x,NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [MemTrivializationAtlas e] [MemTrivializationAtlas f]

/-- Actual transport of a graph representing ONE global section agrees
with that section's common-chart coefficients, with every Jacobian. -/
theorem transport_coefficients_ae (p q : M) (s : Patch q)
    (w : NonlinearChartMeasure.Window)
    (hS : w.chart.source⊆(transition p q).source)
    (hA : EqOn w.chart (transition p q) w.chart.source)
    (hb : ContinuousOn (chartAt Domain p).symm w.chart.source)
    (hB : MapsTo (chartAt Domain p).symm w.chart.source (e.baseSet∩f.baseSet))
    (himage : w.chart '' w.U⊆s.U)
    (v : Lp (CoefficientFiber rank) 2 (domainMeasure s.U))
    (A : ∀ x : M,TangentSpace I x→L[ℝ] E x)
    (hv : ∀ᵐ y∂domainMeasure s.U,∀ i : Fin 4,
      v y i=BundleOneFormCoordinates.coefficients e q A y i) :
    ∀ᵐ y∂domainMeasure w.U,∀ i : Fin 4,
      BundleFrameLpTransport.transport e f w (chartAt Domain p).symm hb hB
        (Measure.restrict_mono himage le_rfl) v y i=
          BundleOneFormCoordinates.coefficients f p A y i := by
  have hpull := w.quasi_forward.ae (hv.filter_mono (ae_mono (Measure.restrict_mono himage le_rfl)))
  filter_upwards [BundleFrameLpTransport.transport_ae e f w (chartAt Domain p).symm hb hB
      (Measure.restrict_mono himage le_rfl) v,hpull,
    ae_restrict_mem w.open_patch.measurableSet] with y ht hv hy
  have hs := w.patch_source hy
  have heq : (w.chart : Domain→Domain)=ᶠ[𝓝 y] (transition p q) :=
    Filter.Eventually.mono (w.chart.open_source.mem_nhds hs) (fun _ hz=>hA hz)
  have hd : fderiv ℝ w.chart y=fderiv ℝ (transition p q) y := heq.fderiv_eq
  rw [NonlinearChartMeasure.point_eq _ hs,hA hs] at hv
  intro i
  rw [ht,BundleFrameLpTransport.field,BundleFrameLpTransport.actionL_apply,
    NonlinearChartDifferential.action_apply,NonlinearChartMeasure.point_eq _ hs,hA hs,hd,
    BundleOneFormTransition.coefficients_chart e f p q A (hS hs) (hB hs) i]
  simp_rw [hv]
  rfl

variable {ι : Type*} [Fintype ι] (centers : ι→M) (patches : ∀ i,Patch (centers i))
  (frames : ι→Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i,MemTrivializationAtlas (frames i)]
  (A : ∀ x : M,TangentSpace I x→L[ℝ] E x)
  (q : ∀ i,OneFormH1Space.Space (rank := rank) (patches i).U)
  (hq : ∀ j,∀ᵐ y∂domainMeasure (patches j).U,∀ i : Fin 4,
    OneFormH1Space.value (patches j).U (q j) y i=
      BundleOneFormCoordinates.coefficients (frames j) (centers j) A y i)

omit [Fintype ι] in
include hq in
/-- Every actual overlap equation follows from the SAME global section.
Neither compatibility nor a canonical H1 representative is an input. -/
theorem graph_overlap (i j : ι) (o : BundleAtlasH1Space.Overlap centers patches frames i j) :
    o.leftMap (q i)=o.rightMap (q j) := by
  letI := o.frame_mem
  apply Lp.ext
  filter_upwards [transport_coefficients_ae (frames i) o.frame o.center (centers i) (patches i)
      o.leftWindow o.left_source o.left_agrees o.left_base o.left_frame_domain o.left_image
      (OneFormH1Space.value (patches i).U (q i)) A (hq i),
    transport_coefficients_ae (frames j) o.frame o.center (centers j) (patches j)
      o.rightWindow o.right_source o.right_agrees o.right_base o.right_frame_domain o.right_image
      (OneFormH1Space.value (patches j).U (q j)) A (hq j)] with y hl hr
  exact PiLp.ext fun n=>(hl n).trans (hr n).symm

/-- The actual compatible H1 atlas constructed from literal local graphs. -/
def realization : BundleAtlasH1Space.Space centers patches frames :=
  ⟨WithLp.toLp 2 q,(CompatibleHilbertAtlas.mem_compatible_iff _ _ _ _ _ _ _).mpr
    (fun k=>graph_overlap centers patches frames A q hq k.1 k.2.1 k.2.2)⟩

@[simp] theorem localValue_realization (i : ι) :
    BundleAtlasH1Space.localValue centers patches frames i (realization centers patches frames A q hq)=q i := rfl

variable [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  (hcover : ∀ x : M,∃ i,x∈(patches i).region)
  (hE : ∀ i,MapsTo (chartAt Domain (centers i)).symm (patches i).U (frames i).baseSet)

include hq hE in
/-- The constructed class represents exactly the GIVEN global one-form,
with no measurability or continuity assumption on a selector. -/
theorem realization_section_ae :
    ∀ᵐ x∂RiemannianVolume.volume,
      BundleAtlasGluing.glued centers patches frames hcover (realization centers patches frames A q hq) x=A x := by
  have hr : ∀ᵐ x∂RiemannianVolume.volume,
      A x=BundleAtlasGluing.glued centers patches frames hcover (realization centers patches frames A q hq) x := by
    apply BundleAtlasGluing.unique centers patches frames hcover
    intro i
    apply (RiemannianPatchAE.ae_iff (patches i)).mpr
    filter_upwards [hq i,ae_restrict_mem (patches i).open_patch.measurableSet] with y hy hmem
    apply BundleOverlapCoefficients.coefficients_injective (frames i) (centers i) _ _
      ((patches i).patch_target hmem) (hE i hmem)
    intro n
    exact (hy n).symm.trans
      (LocalBundleH1Space.coefficients_representative (frames i) (patches i) (hE i) (q i) hmem n).symm
  filter_upwards [hr] with x hx
  exact hx.symm

variable [CompactSpace M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
/-- The Lie H1 inclusion preserves the actual ambient coefficient class. -/
theorem principal_h1_coefficient_val (G : ClosedMatrixGroup rank)
    (w : PrincipalLieH1Atlas.space (E := E) G) :
    ((PrincipalLieL2Atlas.h1Coefficient (E := E) G).toLinearMap.toFun w).val=
      (CompactBundleL2Space.coefficient (rank := rank) (E := E)).toLinearMap.toFun w.val := rfl

end
end YangMillsUniqueness.Geometry.BundleOneFormH1GraphRealization

namespace YangMillsUniqueness.Geometry.CocycleOriginalOneFormH1Graph
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

variable {rank : ℕ} {M ι A : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [Fintype A]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (a : PrincipalAtlasFiniteRefinement.Atlas G c A)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "originalFrame" => OriginalConnectionH1Convergence.originalFrame G c a

/-- A genuine adjoint-Lie-bundle one-form embedded in the actual ambient
bundle. This is not a canonical H1 class or an affine action contract. -/
def ambient (L : ∀ x : M,TangentSpace I x→L[ℝ] (CocycleAdjointBundles.lieCore G c).Fiber x)
    (x : M) : TangentSpace I x→L[ℝ] AmbientFiber x := (CocycleAdjointBundles.embed G c x).comp (L x)

variable (L : ∀ x : M,TangentSpace I x→L[ℝ] (CocycleAdjointBundles.lieCore G c).Fiber x)
  (q : ∀ j : A,OneFormH1Space.Space (rank := rank) (a.patches j).U)
  (hq : ∀ j : A,∀ᵐ y∂domainMeasure (a.patches j).U,∀ n : Fin 4,
    OneFormH1Space.value (a.patches j).U (q j) y n=
      BundleOneFormCoordinates.coefficients (OriginalConnectionH1Convergence.originalFrame G c a j)
        (a.centers j) (ambient G c L) y n)

def canonical : CompactBundleH1Space.Atlas (rank := rank) (E := AmbientFiber) :=
  SpatialAtlasH1Topology.equivalence (rank := rank) (M := M) (E := AmbientFiber) a.centers a.patches originalFrame centers patches frames
    a.closed_frame (fun j=>CompactBundleCover.pointPatch_frame (rank := rank) (E := AmbientFiber) j.val)
    a.covers CompactBundleCover.covers
      (BundleOneFormH1GraphRealization.realization a.centers a.patches originalFrame (ambient G c L) q hq)

omit [T2Space M] in
/-- The actual atlas equivalence preserves the SAME given Lie-bundle
one-form; all canonical H1 compatibility has been constructed. -/
theorem canonical_section_ae : ∀ᵐ x∂RiemannianVolume.volume,
    CompactIntrinsicEnergy.oneForm (canonical G c a L q hq) x=ambient G c L x := by
  have he := SpatialAtlasH1Topology.same_global_section (rank := rank) (M := M) (E := AmbientFiber) a.centers a.patches originalFrame centers patches frames
    a.closed_frame (fun j=>CompactBundleCover.pointPatch_frame (rank := rank) (E := AmbientFiber) j.val)
    a.covers CompactBundleCover.covers
      (BundleOneFormH1GraphRealization.realization a.centers a.patches originalFrame (ambient G c L) q hq)
  filter_upwards [he,BundleOneFormH1GraphRealization.realization_section_ae a.centers a.patches originalFrame
    (ambient G c L) q hq a.covers (fun j _ hy=>a.closed_frame j ((a.patches j).patch_compact hy))] with x he hq
  exact he.symm.trans hq

omit [T2Space M] in
private theorem canonical_mem : canonical G c a L q hq∈PrincipalLieH1Atlas.space (E := AmbientFiber) G := by
  apply (PrincipalLieH1Atlas.mem_iff (rank := rank) (M := M) (E := AmbientFiber) G _).mpr
  intro j
  filter_upwards [BundleAtlasGluing.glued_coefficients centers patches frames CompactBundleCover.covers
      (fun i _ hy=>CompactBundleCover.pointPatch_frame (rank := rank) (E := AmbientFiber) i.val
        ((patches i).patch_compact hy)) (canonical G c a L q hq) j,
    (RiemannianPatchAE.ae_iff (patches j)).mp (ae_restrict_of_ae (canonical_section_ae G c a L q hq)),
    ae_restrict_mem (patches j).open_patch.measurableSet] with y hc he hy
  intro n
  have hm : ambient G c L ((chartAt Domain (centers j)).symm y)
      (frame (centers j) ((chartAt Domain (centers j)).symm y) n)∈
        AdjointLieFiber.fiber (E := AmbientFiber) G ((chartAt Domain (centers j)).symm y) :=
    (CocycleLieFiberRange.mem_fiber_iff G c _ _).mpr (L _ _).property
  have hv := (AdjointLieFiber.mem_iff G (CocycleCanonicalFrames.frameData G c) j
    (CompactBundleCover.frame_domain j hy) _).mp hm
  change BundleOneFormCoordinates.coefficients (frames j) (centers j) (ambient G c L) y n∈G.lie at hv
  change (frames j).continuousLinearMapAt ℝ _
    (ambient G c L _ (frame (centers j) _ n))∈G.lie at hv
  rw [← he] at hv
  change BundleOneFormCoordinates.coefficients (frames j) (centers j)
    (CompactIntrinsicEnergy.oneForm (canonical G c a L q hq)) y n∈G.lie at hv
  change ∀ k : Fin 4,BundleOneFormCoordinates.coefficients (frames j) (centers j)
    (CompactIntrinsicEnergy.oneForm (canonical G c a L q hq)) y k=
      OneFormH1Space.value (patches j).U
        (BundleAtlasH1Space.localValue centers patches frames j (canonical G c a L q hq)) y k at hc
  rw [hc n] at hv
  exact hv

/-- The canonical Lie-valued H1 class is constructed from original graphs,
with no target or sequence canonical-membership assumption. -/
def initial : Initial G c := ⟨canonical G c a L q hq,canonical_mem G c a L q hq⟩

omit [T2Space M] in
/-- The full original graphs represent the SAME constructed initial class. -/
theorem initial_original_value_ae (j : A) :
    ∀ᵐ y∂domainMeasure (a.patches j).U,∀ n : Fin 4,
      OneFormH1Space.value (a.patches j).U (q j) y n=
        BundleOneFormCoordinates.coefficients (originalFrame j) (a.centers j)
          (CompactIntrinsicEnergy.oneForm (initial G c a L q hq).val) y n := by
  filter_upwards [hq j,(RiemannianPatchAE.ae_iff (a.patches j)).mp
    (ae_restrict_of_ae (canonical_section_ae G c a L q hq))] with y hq he
  intro n
  exact (hq n).trans (congrArg (fun v=>(originalFrame j).continuousLinearMapAt ℝ _
    (v (frame (a.centers j) _ n))) he).symm

omit [Fintype A] [T2Space M] in
private theorem physical_h1_eq (w : Initial G c) :
    CocycleInverseAffineGaugeAction.physicalDeviation G c (CocycleIntrinsicL2Space.h1Coefficient G c w)=
      ((PrincipalLieL2Atlas.h1Coefficient (E := AmbientFiber) G).toLinearMap.toFun w).val := by
  have he := (CocycleIntrinsicL2Space.equivalence G c).symm_apply_apply
    ((PrincipalLieL2Atlas.h1Coefficient (E := AmbientFiber) G).toLinearMap.toFun w)
  exact congrArg (fun v : PrincipalLieL2Atlas.space (E := AmbientFiber) G=>v.val) he

omit [Fintype A] [T2Space M] in
private theorem h1_deviation_representative (w : Initial G c) :
    CompactBundleL2Space.representative
      (CocycleInverseAffineGaugeAction.physicalDeviation G c (CocycleIntrinsicL2Space.h1Coefficient G c w))=
      CompactIntrinsicEnergy.oneForm w.val := by
  rw [physical_h1_eq G c,BundleOneFormH1GraphRealization.principal_h1_coefficient_val]
  exact CompactBundleL2Space.coefficient_representative w.val

omit [Fintype A] in
/-- The physical coefficient of an actual H1 initial connection represents
its SAME complete bundle one-form. This is a derived class identity. -/
theorem initial_deviation_representative (w : Initial G c) :
    CompactBundleL2Space.representative
      (CocycleInverseAffineGaugeAction.physicalDeviation G c
        ((setting G c).coefficient ((setting G c).initialEmbedding w)))=
      CompactIntrinsicEnergy.oneForm w.val := by
  have he := congrArg (fun v : Coefficient G c=>CompactBundleL2Space.representative
      (CocycleInverseAffineGaugeAction.physicalDeviation G c v))
    (CocycleWeakFlowSetting.initial_coefficient G c w)
  exact he.trans (h1_deviation_representative G c w)

/-- The actually constructed finite-curvature connection has exactly the
GIVEN original graph values as its original deviation coefficients. -/
theorem initial_original_deviation_ae (j : A) :
    ∀ᵐ y∂domainMeasure (a.patches j).U,∀ n : Fin 4,
      BundleOneFormCoordinates.coefficients (originalFrame j) (a.centers j)
        (CompactBundleL2Space.representative
          (CocycleInverseAffineGaugeAction.physicalDeviation G c
            ((setting G c).coefficient ((setting G c).initialEmbedding (initial G c a L q hq))))) y n=
      OneFormH1Space.value (a.patches j).U (q j) y n := by
  rw [initial_deviation_representative G c]
  exact (initial_original_value_ae G c a L q hq j).mono fun _ h=>fun n=>(h n).symm

variable {κ : Type*} {l : Filter κ}
  (Ln : κ→∀ x : M,TangentSpace I x→L[ℝ] (CocycleAdjointBundles.lieCore G c).Fiber x)
  (qn : κ→∀ j : A,OneFormH1Space.Space (rank := rank) (a.patches j).U)
  (hqn : ∀ k j,∀ᵐ y∂domainMeasure (a.patches j).U,∀ n : Fin 4,
    OneFormH1Space.value (a.patches j).U (qn k j) y n=
      BundleOneFormCoordinates.coefficients (OriginalConnectionH1Convergence.originalFrame G c a j)
        (a.centers j) (ambient G c (Ln k)) y n)

omit [T2Space M] in
/-- Strong ORIGINAL matrix-H1 convergence gives strong canonical H1
convergence of the actually constructed sequence and target. -/
theorem initial_tendsto (hc : ∀ j,Tendsto (fun k=>qn k j) l (𝓝 (q j))) :
    Tendsto (fun k=>initial G c a (Ln k) (qn k) (hqn k)) l (𝓝 (initial G c a L q hq)) :=
  OriginalConnectionH1Convergence.tendsto G c a _ _ qn q
    (fun k j=>initial_original_value_ae G c a (Ln k) (qn k) (hqn k) j)
    (initial_original_value_ae G c a L q hq) hc

/-- The SAME actual curvatures converge strongly; no physical curvature
continuity or desired curvature limit is an input. -/
theorem curvature_tendsto (hc : ∀ j,Tendsto (fun k=>qn k j) l (𝓝 (q j))) :
    Tendsto (fun k=>(setting G c).curvature ((setting G c).initialEmbedding
      (initial G c a (Ln k) (qn k) (hqn k)))) l
        (𝓝 ((setting G c).curvature ((setting G c).initialEmbedding (initial G c a L q hq)))) :=
  ((CocycleH1CurvatureContinuity.continuous_curvature G c).tendsto (initial G c a L q hq)).comp
    (initial_tendsto G c a L q hq Ln qn hqn hc)

end
end YangMillsUniqueness.Geometry.CocycleOriginalOneFormH1Graph
