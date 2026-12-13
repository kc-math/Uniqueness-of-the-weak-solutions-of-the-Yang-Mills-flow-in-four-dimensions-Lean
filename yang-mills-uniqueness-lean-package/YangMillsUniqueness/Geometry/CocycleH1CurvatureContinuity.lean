import YangMillsUniqueness.Geometry.CocycleWeakFlowSetting
import YangMillsUniqueness.Analysis.FiniteMeasureLp
import Mathlib.Analysis.Normed.Operator.Banach

/-! Genuine H1 connection convergence implies strong intrinsic curvature
convergence. Critical localization is proved bounded by the closed graph
theorem from the already constructed local L4 membership. -/
namespace YangMillsUniqueness.Geometry.CocycleH1CurvatureContinuity
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞)≤4) := ⟨by norm_num⟩

section Lift
variable {Ω V X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  (μ : Measure Ω) [IsFiniteMeasure μ] (L : X→L[ℝ] Lp V 2 μ)
  (hm : ∀ x : X,MemLp (L x) 4 μ)

private def liftLinear : X→ₗ[ℝ] Lp V 4 μ where
  toFun x := (hm x).toLp (L x)
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(hm (x+y)).coeFn_toLp,(hm x).coeFn_toLp,(hm y).coeFn_toLp,
      Lp.coeFn_add ((hm x).toLp (L x)) ((hm y).toLp (L y)),Lp.coeFn_add (L x) (L y)]
      with z hxy hx hy ha hb
    change ((hm (x+y)).toLp (L (x+y))) z=(((hm x).toLp (L x)+ (hm y).toLp (L y)) : Lp V 4 μ) z
    rw [ha]
    change _=((hm x).toLp (L x)) z+((hm y).toLp (L y)) z
    rw [hx,hy]
    exact hxy.trans ((congrArg (fun q : Lp V 2 μ=>q z) (L.map_add x y)).trans hb)
  map_smul' a x := by
    apply Lp.ext
    filter_upwards [(hm (a • x)).coeFn_toLp,(hm x).coeFn_toLp,
      Lp.coeFn_smul a ((hm x).toLp (L x)),Lp.coeFn_smul a (L x)] with z hax hx ha hb
    change ((hm (a • x)).toLp (L (a • x))) z=((a • (hm x).toLp (L x)) : Lp V 4 μ) z
    rw [ha]
    change _=a • ((hm x).toLp (L x)) z
    rw [hx]
    exact hax.trans ((congrArg (fun q : Lp V 2 μ=>q z) (L.map_smul a x)).trans hb)

omit [CompleteSpace V] [CompleteSpace X] in
private theorem lower_lift (x : X) : FiniteMeasureLp.fourToTwo μ (liftLinear μ L hm x)=L x := by
  apply Lp.ext
  exact (FiniteMeasureLp.fourToTwo_ae μ _).trans (hm x).coeFn_toLp

omit [CompleteSpace V] in
private theorem lower_injective : Function.Injective (FiniteMeasureLp.fourToTwo μ (V := V)) := by
  intro x y h
  apply Lp.ext
  exact (FiniteMeasureLp.fourToTwo_ae μ x).symm.trans
    ((congrArg (fun q : Lp V 2 μ=>fun z=>q z) h).eventuallyEq.trans (FiniteMeasureLp.fourToTwo_ae μ y))

/-- The faithful higher-exponent lift is bounded, with no supplied
embedding constant or convergence hypothesis. -/
private def criticalLift : X→L[ℝ] Lp V 4 μ :=
  ContinuousLinearMap.ofSeqClosedGraph (g := liftLinear μ L hm) (by
    intro u x y hu hy
    apply lower_injective μ
    rw [lower_lift]
    apply tendsto_nhds_unique (l := (atTop : Filter ℕ))
    · have ht := ((FiniteMeasureLp.fourToTwo μ (V := V)).continuous.tendsto y).comp hy
      simpa only [Function.comp_def,lower_lift] using ht
    · exact (L.continuous.tendsto x).comp hu)

private theorem criticalLift_ae (x : X) : criticalLift μ L hm x=ᵐ[μ] L x := (hm x).coeFn_toLp
end Lift

section Geometric
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {E : M→Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x,NormedAddCommGroup (E x)] [∀ x,NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (G : ClosedMatrixGroup rank)
  (d : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := E)))
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := E)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := E)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := E)
local notation "J" => CompactBundleCover.indices (rank := rank) (E := E)
local notation "Init" => PrincipalLieH1Atlas.space (E := E) G

private abbrev NH (i : J) : Type _ := OneFormH1Space.Space (rank := rank) (patches i).U
local instance : ∀ i : J,SeminormedAddCommGroup (NH (rank := rank) (E := E) i) := fun _=>inferInstance
local instance : SeminormedAddCommGroup (PiLp 2 (NH (rank := rank) (E := E))) :=
  PiLp.seminormedAddCommGroup 2 (NH (rank := rank) (E := E))
local instance : NormedSpace ℝ Init := (Submodule.innerProductSpace _).toNormedSpace

private def native (i : J) : Init→L[ℝ] OneFormH1Space.Space (rank := rank) (patches i).U :=
  (BundleAtlasH1Space.localValue centers patches frames i).comp
    (PrincipalLieH1Atlas.space (E := E) G).subtypeL

/-- Actual bounded critical localization of the full compatible H1 connection. -/
def critical (i : J) : Init→L[ℝ] Lp (CoefficientFiber rank) 4 (domainMeasure (patches i).U) :=
  criticalLift (domainMeasure (patches i).U) ((OneFormH1Space.value (patches i).U).comp (native G i))
    (fun z=>BundleH1CriticalLocality.atlas_local_memLp_four z.val i)

omit [T2Space M] in
theorem critical_ae (i : J) (z : Init) : critical G i z=ᵐ[domainMeasure (patches i).U]
    OneFormH1Space.value (patches i).U (native G i z) := criticalLift_ae _ _ _ _

private def totalFour (i : J) (z : Init) :
    Lp (CoefficientFiber rank) 4 (domainMeasure (patches i).U) :=
  ((BundleFiniteCurvatureConnection.reference_memLp G d i 4).toLp
    (BundleFiniteCurvatureConnection.reference G d i))+critical G i z

private theorem totalFour_ae (i : J) (z : Init) : totalFour G d i z=ᵐ[domainMeasure (patches i).U]
    OneFormH1Space.value (patches i).U (PrincipalH1LocalCurvature.localGraph G d i z) := by
  let R4 := (BundleFiniteCurvatureConnection.reference_memLp G d i 4).toLp
    (BundleFiniteCurvatureConnection.reference G d i)
  let R2 := OneFormH1Space.value (patches i).U (PrincipalH1LocalCurvature.referenceGraph G d i)
  let V2 := OneFormH1Space.value (patches i).U (native G i z)
  have he : (R4+critical G i z : Lp (CoefficientFiber rank) 4 (domainMeasure (patches i).U))=ᵐ[
      domainMeasure (patches i).U] (R2+V2 : Lp (CoefficientFiber rank) 2 (domainMeasure (patches i).U)) := by
    filter_upwards [Lp.coeFn_add R4 (critical G i z),critical_ae G i z,
      (BundleFiniteCurvatureConnection.reference_memLp G d i 4).coeFn_toLp,
      PrincipalH1LocalCurvature.referenceGraph_value_ae G d i,Lp.coeFn_add R2 V2]
        with y ha hc hr hR hsum
    change (R4+critical G i z) y=R4 y+critical G i z y at ha
    change R2 y= _ at hR
    change R4 y= _ at hr
    change critical G i z y=V2 y at hc
    calc
      _=R4 y+critical G i z y := ha
      _=R2 y+V2 y := by rw [hc,hr,hR]
      _=_ := hsum.symm
  have hv : R2+V2=OneFormH1Space.value (patches i).U (PrincipalH1LocalCurvature.localGraph G d i z) :=
    (map_add (OneFormH1Space.value (patches i).U) _ _).symm
  exact he.trans (Filter.Eventually.of_forall fun y=>congrArg (fun q : Lp (CoefficientFiber rank) 2
    (domainMeasure (patches i).U)=>q y) hv)

private theorem local_polynomial (i : J) (z : Init) :
    PrincipalH1LocalCurvature.curvature G d i z=
      OpenOneFormCurvature.curl (patches i).U
        (OneFormH1Space.derivative (patches i).U (PrincipalH1LocalCurvature.localGraph G d i z))+
      HilbertCurvature.bracket (rank := rank) (domainMeasure (patches i).U) (totalFour G d i z) (totalFour G d i z) := by
  have he : OpenOneFormCurvature.four (patches i).U (PrincipalH1LocalCurvature.localGraph G d i z)
      (PrincipalH1LocalCurvature.localGraph_memLp_four G d i z)=totalFour G d i z := by
    apply Lp.ext
    exact (PrincipalH1LocalCurvature.localGraph_memLp_four G d i z).coeFn_toLp.trans
      (Filter.EventuallyEq.symm (totalFour_ae G d i z))
  change OpenOneFormCurvature.curl _ _+_= _
  rw [he]

private theorem continuous_curl (U : Set Domain) :
    Continuous (OpenOneFormCurvature.curl (rank := rank) U) := by
  unfold OpenOneFormCurvature.curl
  simp_rw [HilbertArrayLp.assemble_eq_sum]
  fun_prop

/-- The actual local weak curvature, including the same reference, is continuous. -/
theorem continuous_local_curvature (i : J) :
    Continuous (PrincipalH1LocalCurvature.curvature G d i) := by
  have hG : Continuous (PrincipalH1LocalCurvature.localGraph G d i) :=
    continuous_const.add (native G i).continuous
  have hF : Continuous (totalFour G d i) := continuous_const.add (critical G i).continuous
  have hc : Continuous (fun z : Init=>OpenOneFormCurvature.curl (patches i).U
      (OneFormH1Space.derivative (patches i).U (PrincipalH1LocalCurvature.localGraph G d i z))+
      HilbertCurvature.bracket (rank := rank) (domainMeasure (patches i).U) (totalFour G d i z) (totalFour G d i z)) :=
    ((continuous_curl (patches i).U).comp ((OneFormH1Space.derivative (patches i).U).continuous.comp hG)).add
      (((HilbertCurvature.bracket (rank := rank) (domainMeasure (patches i).U)).continuous.comp hF).clm_apply hF)
  exact hc.congr (fun z=>(local_polynomial G d i z).symm)

/-- The actual compatible two-form atlas curvature is continuous in full H1. -/
theorem continuous_atlas_curvature : Continuous (PrincipalH1GlobalCurvature.curvature G d) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  change Continuous (fun z : Init=>WithLp.toLp 2 (fun i : J=>PrincipalH1LocalCurvature.curvature G d i z))
  exact (PiLp.continuous_toLp 2 (fun i : J=>
    Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (patches i).U))).comp
      (continuous_pi fun i=>continuous_local_curvature G d i)
end Geometric

variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

local instance initialNormedAddCommGroup : NormedAddCommGroup (Initial G c) :=
  (PrincipalLieH1Atlas.space (E := CocycleCanonicalFrames.Ambient G c) G).normedAddCommGroup

local instance initialInnerProductSpace : InnerProductSpace ℝ (Initial G c) :=
  (PrincipalLieH1Atlas.space (E := CocycleCanonicalFrames.Ambient G c) G).innerProductSpace

local instance rawCurvatureNormedAddCommGroup : NormedAddCommGroup (CocycleIntrinsicTwoFormL2Space.Raw G c) :=
  (PrincipalLieL2TwoFormAtlas.space (E := CocycleCanonicalFrames.Ambient G c) G).normedAddCommGroup

local instance rawCurvatureInnerProductSpace : InnerProductSpace ℝ (CocycleIntrinsicTwoFormL2Space.Raw G c) :=
  (PrincipalLieL2TwoFormAtlas.space (E := CocycleCanonicalFrames.Ambient G c) G).innerProductSpace

local instance rawCurvatureCompleteSpace : CompleteSpace (CocycleIntrinsicTwoFormL2Space.Raw G c) :=
  PrincipalLieL2TwoFormAtlas.complete (E := CocycleCanonicalFrames.Ambient G c) G

/-- Strong full H1 convergence gives strong actual global intrinsic curvature convergence. -/
theorem continuous_curvature :
    Continuous (fun z : Initial G c=>(setting G c).curvature ((setting G c).initialEmbedding z)) := by
  let atlas : Initial G c → BundleFiniteCurvatureConnection.Curvature
      (rank := rank) (M := M) (E := CocycleCanonicalFrames.Ambient G c) :=
    PrincipalH1GlobalCurvature.curvature (rank := rank) (M := M)
      (E := CocycleCanonicalFrames.Ambient G c) G (CocycleCanonicalFrames.frameData G c)
  have hmem (z : Initial G c) : atlas z ∈ PrincipalLieL2TwoFormAtlas.space
      (rank := rank) (M := M) (E := CocycleCanonicalFrames.Ambient G c) G :=
    PrincipalLieL2TwoFormAtlas.curvature_mem (rank := rank) (M := M)
      (E := CocycleCanonicalFrames.Ambient G c) G (CocycleCanonicalFrames.frameData G c)
      (PrincipalLieL2Atlas.h1Coefficient (rank := rank) (M := M)
        (E := CocycleCanonicalFrames.Ambient G c) G z) (atlas z)
      (PrincipalH1GlobalCurvature.weak_curvature (rank := rank) (M := M)
        (E := CocycleCanonicalFrames.Ambient G c) G (CocycleCanonicalFrames.frameData G c) z)
  let raw (z : Initial G c) : CocycleIntrinsicTwoFormL2Space.Raw G c := ⟨atlas z, hmem z⟩
  have ha : Continuous atlas :=
    continuous_atlas_curvature (rank := rank) (M := M)
      (E := CocycleCanonicalFrames.Ambient G c) G (CocycleCanonicalFrames.frameData G c)
  have hr : Continuous raw := ha.subtype_mk _
  have he : (fun z : Initial G c => (setting G c).curvature ((setting G c).initialEmbedding z)) =
      fun z => CocycleIntrinsicTwoFormL2Space.equivalence G c (raw z) := by
    funext z
    change CocycleFiniteCurvatureHilbert.curvature G c
      (CocycleH1InitialRealization.initialEmbedding G c z) = _
    unfold CocycleFiniteCurvatureHilbert.curvature
    apply congrArg (CocycleIntrinsicTwoFormL2Space.equivalence G c)
    apply Subtype.ext
    rfl
  rw [he]
  simpa only [Function.comp_def] using
    (CocycleIntrinsicTwoFormL2Space.equivalence G c).continuous.comp hr

end
end YangMillsUniqueness.Geometry.CocycleH1CurvatureContinuity
