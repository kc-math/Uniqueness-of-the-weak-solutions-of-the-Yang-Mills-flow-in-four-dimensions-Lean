import YangMillsUniqueness.Geometry.PrincipalReferenceCurvatureTensor
import YangMillsUniqueness.Geometry.BundleAtlasL2TensorReconstruction
import YangMillsUniqueness.Geometry.BundleFiniteCurvatureLie

/-! The constructed smooth principal reference has actual global L2
alternating curvature and defines an admitted finite-curvature connection
on a general bundle. No vanishing or flatness premise is imposed. -/

namespace YangMillsUniqueness.Geometry.CompactPrincipalReferenceCurvature
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment WeakExterior HilbertCurvature ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  (G : ClosedMatrixGroup rank)
  (d : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := E)))

abbrev Index := CompactBundleCover.indices (rank := rank) (E := E)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := E)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := E)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := E)
local notation "ρ" => CompactReferenceDerivative.partition (rank := rank) (E := E)
local notation "hρ" => CompactReferenceDerivative.partition_frames (rank := rank) (E := E)

def localTensor (i : Index (rank := rank) (E := E)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  PrincipalReferenceCurvatureTensor.localTensor d ρ i (centers i) x

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  in
theorem local_agreement (i j : Index (rank := rank) (E := E)) {x : M}
    (hi : x∈(patches i).region) (hj : x∈(patches j).region) : localTensor G d i x=localTensor G d j x := by
  obtain ⟨hpi,hyi⟩ := (patches i).mem_region_iff.mp hi
  obtain ⟨hpj,hyj⟩ := (patches j).mem_region_iff.mp hj
  have hfi : x∈(frames i).baseSet := by
    have h := CompactBundleCover.frame_domain i hyi
    rwa [(chartAt Domain (centers i)).left_inv hpi] at h
  have hfj : x∈(frames j).baseSet := by
    have h := CompactBundleCover.frame_domain j hyj
    rwa [(chartAt Domain (centers j)).left_inv hpj] at h
  have hf : chartAt Domain (centers i) x∈SmoothBundleFrame.source (frames i) (frames j) (centers i) :=
    ⟨x,⟨hpi,hfi,hfj⟩,rfl⟩
  have hframe := PrincipalReferenceCurvatureTensor.frame_independent d ρ hρ i j (centers i) hf
  have ht : chartAt Domain (centers i) x∈(ManifoldSobolevChart.transition (centers i) (centers j)).source :=
    ⟨(chartAt Domain (centers i)).map_source hpi,by
      change (chartAt Domain (centers i)).symm (chartAt Domain (centers i) x)∈(chartAt Domain (centers j)).source
      rwa [(chartAt Domain (centers i)).left_inv hpi]⟩
  have hE : (chartAt Domain (centers i)).symm (chartAt Domain (centers i) x)∈(frames j).baseSet := by
    rwa [(chartAt Domain (centers i)).left_inv hpi]
  have hchart := PrincipalReferenceCurvatureTensor.chart_independent d ρ hρ j (centers i) (centers j) ht hE
  rw [(chartAt Domain (centers i)).left_inv hpi] at hframe hchart
  exact hframe.trans hchart

def tensor (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  AESectionGluing.glue (fun i : Index (rank := rank) (E := E) => (patches i).region)
    CompactBundleCover.covers (localTensor G d) x

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  in
theorem tensor_on_patch (i : Index (rank := rank) (E := E)) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region, tensor G d x=localTensor G d i x := by
  apply AESectionGluing.glue_ae RiemannianVolume.volume
    (fun i : Index (rank := rank) (E := E) => (patches i).region)
    (fun i => (patches i).region_open.measurableSet) CompactBundleCover.covers (localTensor G d) _ i
  intro j k
  filter_upwards [ae_restrict_mem ((patches j).region_open.inter (patches k).region_open).measurableSet] with x hx
  exact local_agreement G d j k hx.1 hx.2

def localLp (i : Index (rank := rank) (E := E)) : Lp (TensorFiber rank) 2 (domainMeasure (patches i).U) :=
  (PrincipalReferenceCurvature.array_memLp_on_compact d ρ hρ i (centers i) (patches i).compact
    (patches i).patch_compact (BundleFiniteCurvatureConnection.compact_reference_domain i) 2).toLp
      (PrincipalReferenceCurvature.array d ρ i (centers i))

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  in
theorem localLp_ae (i : Index (rank := rank) (E := E)) :
    localLp G d i =ᵐ[domainMeasure (patches i).U] PrincipalReferenceCurvature.array d ρ i (centers i) :=
  MemLp.coeFn_toLp _

theorem tensor_coefficients (i : Index (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ a b : Fin 4,
      BundleTwoTensorCoordinates.coefficients (frames i) (centers i) (tensor G d) y a b=localLp G d i y a b := by
  filter_upwards [(RiemannianPatchAE.ae_iff (patches i)).mp (tensor_on_patch G d i),localLp_ae G d i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y ht hF hy
  intro a b
  have hc := congrArg (fun L : TangentSpace I ((chartAt Domain (centers i)).symm y) →L[ℝ]
      TangentSpace I ((chartAt Domain (centers i)).symm y) →L[ℝ] E ((chartAt Domain (centers i)).symm y) =>
        (frames i).continuousLinearMapAt ℝ _ (L (frame (centers i) _ a) (frame (centers i) _ b))) ht
  exact hc.trans ((PrincipalReferenceCurvatureTensor.coefficients_local d ρ i (centers i)
    ((patches i).patch_target hy) (CompactBundleCover.frame_domain i hy) a b).trans
      (congrArg (fun F : TensorFiber rank => F a b) hF).symm)

def atlas : BundleAtlasL2TensorSpace.compactSpace (rank := rank) (E := E) :=
  BundleAtlasL2TensorReconstruction.assemble centers patches frames CompactBundleCover.frame_domain
    (tensor G d) (localLp G d) (tensor_coefficients G d)

theorem atlas_local (i : Index (rank := rank) (E := E)) :
    BundleAtlasL2TensorSpace.localValue centers patches frames i (atlas G d)=localLp G d i := rfl

theorem atlas_skew : atlas G d∈BundleAtlasL2TensorSpace.skew centers patches frames := by
  apply (BundleAtlasL2TensorSpace.mem_skew_iff centers patches frames (atlas G d)).mpr
  intro i a b
  apply Lp.ext
  have ha := BundleAtlasL2TensorSpace.entry_ae centers patches frames i a b (atlas G d)
  have hb := BundleAtlasL2TensorSpace.entry_ae centers patches frames i b a (atlas G d)
  rw [atlas_local G d i] at ha hb
  filter_upwards [ha,hb,Lp.coeFn_neg (BundleAtlasL2TensorSpace.entry centers patches frames i b a (atlas G d)),
    localLp_ae G d i] with y ha hb hn hF
  rw [hn]
  change _= -BundleAtlasL2TensorSpace.entry centers patches frames i b a (atlas G d) y
  rw [ha,hb,hF]
  exact CoordinateCurvature.curvature_skew (PrincipalReferenceCurvature.field d ρ i (centers i)) y b a

def curvature : BundleFiniteCurvatureConnection.Curvature (rank := rank) (E := E) := ⟨atlas G d,atlas_skew G d⟩

theorem weak_curvature (i : Index (rank := rank) (E := E)) :
    WeakCurvature (patches i).U (BundleFiniteCurvatureConnection.localConnection G d i 0)
      (BundleFiniteCurvatureConnection.localCurvature i (curvature G d)) := by
  have h := PrincipalReferenceCurvature.weak_curvature d ρ hρ i (centers i) (patches i).open_patch
    ((patches i).patch_compact.trans (BundleFiniteCurvatureConnection.compact_reference_domain i))
  apply h.congr _ (Filter.EventuallyEq.symm (localLp_ae G d i))
  have hz : BundleFiniteCurvatureConnection.localDeviation G i 0=0 := map_zero _
  filter_upwards [Lp.coeFn_zero (CoefficientFiber rank) 2 (domainMeasure (patches i).U)] with y hy
  change BundleFiniteCurvatureConnection.reference G d i y=
    BundleFiniteCurvatureConnection.reference G d i y+BundleFiniteCurvatureConnection.localDeviation G i 0 y
  rw [hz,hy]
  exact (add_zero _).symm

def referenceGraph : BundleFiniteCurvatureConnection.Graph G d :=
  ⟨(0,curvature G d),weak_curvature G d⟩

theorem referenceGraph_coefficient : BundleFiniteCurvatureConnection.coefficient G d (referenceGraph G d)=0 := rfl

theorem graph_nonempty : Nonempty (BundleFiniteCurvatureConnection.Graph G d) := ⟨referenceGraph G d⟩

end
end YangMillsUniqueness.Geometry.CompactPrincipalReferenceCurvature
