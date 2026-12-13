import YangMillsUniqueness.Geometry.PrincipalLieL2Atlas
import YangMillsUniqueness.Geometry.BundleAtlasL2TensorSpace
import YangMillsUniqueness.Geometry.PrincipalReferenceSmooth
import YangMillsUniqueness.Spatial.OpenWeakCurvatureUniqueness
import YangMillsUniqueness.Spatial.WeakCurvatureLimit

/-! The genuine finite-curvature graph relative to the constructed smooth
principal reference. Its deviation is an actual global adjoint Lie L2
one-form; its curvature is a compatible alternating global L2 two-form.
Every chart equation is the literal distributional curvature equation for
reference plus deviation. Uniqueness derives a canonical curvature map.
No H1 regularity or existence of curvature for arbitrary L2 data is assumed. -/

namespace YangMillsUniqueness.Geometry.BundleFiniteCurvatureConnection
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment WeakExterior ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
private theorem weakCurvature_zero {rank : ℕ} (U : Set Domain) :
    WeakCurvature U (fun _ => (0 : CoefficientFiber rank))
      (fun _ => (0 : HilbertCurvature.TensorFiber rank)) := by
  intro φ _ _ _ i j
  simp [HilbertCurvature.bracketFiber, Ring.lie_def]

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (G : ClosedMatrixGroup rank)
  (d : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := E)))

abbrev Index := CompactBundleCover.indices (rank := rank) (E := E)
abbrev Deviation := PrincipalLieL2Atlas.space (E := E) G
abbrev Curvature := BundleAtlasL2TensorSpace.compactTwoFormSpace (rank := rank) (E := E)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := E)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := E)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := E)

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [∀ x, NormedSpace ℝ (E x)]
  [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem compact_reference_domain (i : Index (rank := rank) (E := E)) :
    (patches i).K ⊆ SmoothBundleFrame.source (frames i) (frames i) (centers i) := by
  intro y hy
  have ht := (patches i).compact_target hy
  have hf := CompactBundleCover.pointPatch_frame (rank := rank) (E := E) i.val hy
  exact ⟨(chartAt Domain (centers i)).symm y,
    ⟨(chartAt Domain (centers i)).map_target ht,hf,hf⟩,(chartAt Domain (centers i)).right_inv ht⟩

def reference (i : Index (rank := rank) (E := E)) (y : Domain) : CoefficientFiber rank :=
  WithLp.toLp 2 (fun a => CompactPrincipalReference.potential G d i (centers i) y a)

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem reference_component_continuous (i : Index (rank := rank) (E := E)) (a : Fin 4) :
    ContinuousOn (fun y => reference G d i y a) (patches i).K := by
  have hs := PrincipalReferenceSmooth.potential d (CompactReferenceDerivative.partition (rank := rank) (E := E))
    (CompactReferenceDerivative.partition_frames (rank := rank) (E := E)) i (centers i) a
  exact hs.continuousOn.mono (compact_reference_domain i)

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem reference_component_memLp (i : Index (rank := rank) (E := E)) (a : Fin 4) (p : ℝ≥0∞) :
    MemLp (fun y => reference G d i y a) p (domainMeasure (patches i).U) := by
  let K := (patches i).K
  have hK : IsCompact K := (patches i).compact
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hf := reference_component_continuous G d i a
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf
  have hm : AEStronglyMeasurable (fun y => reference G d i y a) (volume.restrict K) :=
    hf.aestronglyMeasurable hK.measurableSet
  have hb : ∀ᵐ y ∂volume.restrict K, ‖reference G d i y a‖≤C :=
    (ae_restrict_mem hK.measurableSet).mono fun y hy => hC y hy
  exact ((memLp_top_of_bound hm C hb).mono_exponent le_top).mono_measure
    (Measure.restrict_mono (patches i).patch_compact le_rfl)

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem reference_memLp (i : Index (rank := rank) (E := E)) (p : ℝ≥0∞) :
    MemLp (reference G d i) p (domainMeasure (patches i).U) :=
  MemLp.of_eval_piLp (fun a => reference_component_memLp G d i a p)

def referenceLp (i : Index (rank := rank) (E := E)) : Lp (CoefficientFiber rank) 2 (domainMeasure (patches i).U) :=
  (reference_memLp G d i 2).toLp (reference G d i)

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem referenceLp_ae (i : Index (rank := rank) (E := E)) :
    referenceLp G d i =ᵐ[domainMeasure (patches i).U] reference G d i := MemLp.coeFn_toLp _

def localDeviation (i : Index (rank := rank) (E := E)) (a : Deviation (E := E) G) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (patches i).U) := CompactBundleL2Space.localValue i a.val

def localConnection (i : Index (rank := rank) (E := E)) (a : Deviation (E := E) G) (y : Domain) : CoefficientFiber rank :=
  reference G d i y+localDeviation G i a y

def localConnectionLp (i : Index (rank := rank) (E := E)) (a : Deviation (E := E) G) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (patches i).U) := referenceLp G d i+localDeviation G i a

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem localConnectionLp_ae (i : Index (rank := rank) (E := E)) (a : Deviation (E := E) G) :
    localConnectionLp G d i a =ᵐ[domainMeasure (patches i).U] localConnection G d i a := by
  filter_upwards [Lp.coeFn_add (referenceLp G d i) (localDeviation G i a),referenceLp_ae G d i] with y he hr
  exact he.trans (congrArg (·+localDeviation G i a y) hr)

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem localConnection_memLp (i : Index (rank := rank) (E := E)) (a : Deviation (E := E) G) :
    MemLp (localConnection G d i a) 2 (domainMeasure (patches i).U) :=
  MemLp.ae_eq (localConnectionLp_ae G d i a) (Lp.memLp (localConnectionLp G d i a))

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem localConnection_lie (i : Index (rank := rank) (E := E)) (a : Deviation (E := E) G) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ j : Fin 4, localConnection G d i a y j∈G.lie := by
  filter_upwards [(PrincipalLieL2Atlas.mem_iff G a.val).mp a.property i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y ha hy
  intro j
  exact G.lie.add_mem (CompactPrincipalReference.potential_mem_lie G d i (centers i)
    (compact_reference_domain i ((patches i).patch_compact hy)) j) (ha j)

/-- The total connection is an actual affine family of tangent one-forms,
using the globally glued deviation and the same constructed reference. -/
def form (j : Index (rank := rank) (E := E)) (a : Deviation (E := E) G) (x : M) :
    TangentSpace I x →L[ℝ] MatrixFiber rank :=
  PrincipalReferenceOneForm.form d (CompactReferenceDerivative.partition (rank := rank) (E := E)) j x+
    ((frames j).continuousLinearMapAt ℝ x).comp (PrincipalLieL2Atlas.representative G a x)

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem form_coefficients_ae (i : Index (rank := rank) (E := E)) (a : Deviation (E := E) G) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ j : Fin 4,
      form G d i a ((chartAt Domain (centers i)).symm y)
        (frame (centers i) ((chartAt Domain (centers i)).symm y) j)=localConnection G d i a y j := by
  filter_upwards [PrincipalLieL2Atlas.representative_coefficients G a i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y he hy
  intro j
  have hr := PrincipalReferenceOneForm.coordinates d
    (CompactReferenceDerivative.partition (rank := rank) (E := E))
    (CompactReferenceDerivative.partition_frames (rank := rank) (E := E)) i (centers i)
    (compact_reference_domain i ((patches i).patch_compact hy)) j
  have hd : (frames i).continuousLinearMapAt ℝ _
      (PrincipalLieL2Atlas.representative G a _ (frame (centers i) _ j))=localDeviation G i a y j := he j
  change _+_ = reference G d i y j+localDeviation G i a y j
  exact congrArg₂ (·+·) hr hd

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem form_affine (j m : Index (rank := rank) (E := E)) (a : Deviation (E := E) G)
    (p : M) {y : Domain} (hy : y ∈ SmoothBundleFrame.source (frames j) (frames m) p)
    (v : TangentSpace I ((chartAt Domain p).symm y)) :
    form G d m a ((chartAt Domain p).symm y) v=
      PrincipalReferenceOneForm.pureForm d j m ((chartAt Domain p).symm y) v+
        ClosedMatrixGroup.conjugate (d.transition j m ((chartAt Domain p).symm y))
          (form G d j a ((chartAt Domain p).symm y) v) := by
  have hx := SmoothBundleFrame.source_frames (frames j) (frames m) p hy
  have hd : (frames m).continuousLinearMapAt ℝ _ (PrincipalLieL2Atlas.representative G a _ v)=
      ClosedMatrixGroup.conjugate (d.transition j m ((chartAt Domain p).symm y))
        ((frames j).continuousLinearMapAt ℝ _ (PrincipalLieL2Atlas.representative G a _ v)) := by
    rw [← BundleFrameLpTransport.frame_coordinate (frames j) (frames m) hx,
      d.action j m _ hx]
  simp only [form,add_apply,ContinuousLinearMap.comp_apply]
  rw [PrincipalReferenceOneForm.affine d _
    (CompactReferenceDerivative.partition_frames (rank := rank) (E := E)) j m p hy v,hd]
  simp only [ClosedMatrixGroup.conjugate,mul_add,add_mul]
  abel

def localCurvature (i : Index (rank := rank) (E := E)) (F : Curvature (rank := rank) (E := E)) :
    Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (patches i).U) :=
  BundleAtlasL2TensorSpace.localValue centers patches frames i F.val

def Satisfies (a : Deviation (E := E) G) (F : Curvature (rank := rank) (E := E)) : Prop :=
  ∀ i : Index (rank := rank) (E := E), WeakCurvature (patches i).U (localConnection G d i a) (localCurvature i F)

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem curvature_unique (a : Deviation (E := E) G) (F H : Curvature (rank := rank) (E := E))
    (hF : Satisfies G d a F) (hH : Satisfies G d a H) : F=H := by
  apply Subtype.ext
  apply Subtype.ext
  apply PiLp.ext
  intro i
  exact weakCurvature_unique_open (patches i).U (patches i).open_patch (localConnection G d i a)
    (localCurvature i F) (localCurvature i H) (hF i) (hH i)

def Graph := {p : Deviation (E := E) G × Curvature (rank := rank) (E := E) // Satisfies G d p.1 p.2}
def coefficient (A : Graph G d) : Deviation (E := E) G := A.val.1
def curvature (A : Graph G d) : Curvature (rank := rank) (E := E) := A.val.2

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem weak_curvature (A : Graph G d) (i : Index (rank := rank) (E := E)) :
    WeakCurvature (patches i).U (localConnection G d i (coefficient G d A)) (localCurvature i (curvature G d A)) := A.property i

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem coefficient_injective : Function.Injective (coefficient G d) := by
  intro A C he
  apply Subtype.ext
  apply Prod.ext
  · exact he
  · apply curvature_unique G d (coefficient G d A) (curvature G d A) (curvature G d C) A.property
    rw [he]
    exact C.property

def Admissible (a : Deviation (E := E) G) : Prop := ∃ F : Curvature (rank := rank) (E := E), Satisfies G d a F
def Connection := {a : Deviation (E := E) G // Admissible G d a}

def canonicalCurvature (A : Connection G d) : Curvature (rank := rank) (E := E) := Classical.choose A.property

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem canonical_weak_curvature (A : Connection G d) : Satisfies G d A.val (canonicalCurvature G d A) :=
  Classical.choose_spec A.property

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem canonicalCurvature_unique (A : Connection G d) (F : Curvature (rank := rank) (E := E))
    (hF : Satisfies G d A.val F) : canonicalCurvature G d A=F :=
  curvature_unique G d A.val _ _ (canonical_weak_curvature G d A) hF

def graphEquiv : Graph G d ≃ Connection G d where
  toFun A := ⟨coefficient G d A,curvature G d A,A.property⟩
  invFun A := ⟨(A.val,canonicalCurvature G d A),canonical_weak_curvature G d A⟩
  left_inv _ := coefficient_injective G d rfl
  right_inv _ := Subtype.ext rfl

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
/-- A genuine nonvacuity result in the special case that the constructed
reference vanishes. It does not assert that a general reference is flat. -/
theorem satisfies_zero_of_reference_zero
    (hzero : ∀ i y, y ∈ (patches i).U → reference G d i y=0) :
    Satisfies G d 0 0 := by
  intro i
  have hd : localDeviation G i 0=0 := by simp [localDeviation]
  have hF : localCurvature (rank := rank) (E := E) i 0=0 := by simp [localCurvature]
  have ha : localConnection G d i 0 =ᵐ[domainMeasure (patches i).U]
      fun _ => (0 : CoefficientFiber rank) := by
    filter_upwards [Lp.coeFn_zero (E := CoefficientFiber rank) (p := 2)
      (μ := domainMeasure (patches i).U),ae_restrict_mem (patches i).open_patch.measurableSet] with y hy hmem
    simp only [localConnection,hd,hzero i y hmem,zero_add]
    exact hy
  apply (weakCurvature_zero (rank := rank) (patches i).U).congr ha.symm
  rw [hF]
  exact (Lp.coeFn_zero (E := HilbertCurvature.TensorFiber rank) (p := 2)
    (μ := domainMeasure (patches i).U)).symm

def zeroGraphOfReferenceZero
    (hzero : ∀ i y, y ∈ (patches i).U → reference G d i y=0) : Graph G d :=
  ⟨(0,0),satisfies_zero_of_reference_zero G d hzero⟩

end
end YangMillsUniqueness.Geometry.BundleFiniteCurvatureConnection
