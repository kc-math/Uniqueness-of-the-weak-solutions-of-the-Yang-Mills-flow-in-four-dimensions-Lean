import YangMillsUniqueness.Geometry.BundleTwoTensorCoordinates
import YangMillsUniqueness.Geometry.LocalBundleMeasurable
import YangMillsUniqueness.Geometry.LocalWeakReferenceTensor

/-!
# Measurability of actual bundle two-tensors reconstructed from L2 arrays

Use the actual twice-iterated Hom-bundle trivialization. The result is
measurability in the genuine tensor total space, not just measurability
of a coordinate norm. It applies to the completed weak reference tensor.
-/

namespace YangMillsUniqueness.Geometry.LocalTwoTensorMeasurable
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
local instance (rank : ℕ) : MeasurableSpace (TensorFiber rank) := borel _
local instance (rank : ℕ) : BorelSpace (TensorFiber rank) := ⟨rfl⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas e]

abbrev Model (rank : ℕ) := Domain →L[ℝ] Domain →L[ℝ] MatrixFiber rank
abbrev Total := TotalSpace (Model rank) (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x)

def model (D : TensorFiber rank) : Model rank :=
  ∑ a : Fin 4, (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) a).smulRight (LocalBundleMeasurable.model (D a))

omit [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [TopologicalSpace (TotalSpace (MatrixFiber rank) E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℝ (E x)] [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E] in
theorem model_continuous : Continuous (model (rank := rank)) :=
  continuous_finsetSum _ fun a _ =>
    (ContinuousLinearMap.smulRightL ℝ Domain (Domain →L[ℝ] MatrixFiber rank)
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) a)).continuous.comp
        (LocalBundleMeasurable.model_continuous.comp
          (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) a).continuous)

local instance firstChart_mem (p : M) : MemTrivializationAtlas (LocalBundleMeasurable.homChart e p) := by
  dsimp [LocalBundleMeasurable.homChart]
  infer_instance
local instance firstChart_linear (p : M) : (LocalBundleMeasurable.homChart e p).IsLinear ℝ := by
  dsimp [LocalBundleMeasurable.homChart]
  infer_instance

def homChart (p : M) :=
  (trivializationAt Domain (TangentSpace I) p).continuousLinearMap (RingHom.id ℝ) (LocalBundleMeasurable.homChart e p)

variable [MeasurableSpace (Total (rank := rank) (E := E))] [BorelSpace (Total (rank := rank) (E := E))]

def inverse (p : M) (z : M × Model rank) : Total (rank := rank) (E := E) := by
  classical
  exact if z ∈ (homChart e p).target then (homChart e p).toOpenPartialHomeomorph.symm z else ⟨p, 0⟩

theorem inverse_measurable (p : M) : Measurable (inverse e p) := by
  classical
  exact (homChart e p).toOpenPartialHomeomorph.continuousOn_symm.measurable_piecewise
    continuous_const.continuousOn (homChart e p).open_target.measurableSet

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace (Total (rank := rank) (E := E))]
  [BorelSpace (Total (rank := rank) (E := E))] in
theorem inverse_pair (p : M) (D : Domain → TensorFiber rank) {y : Domain}
    (hy : y ∈ (chartAt Domain p).target) (he : (chartAt Domain p).symm y ∈ e.baseSet) :
    inverse e p ((chartAt Domain p).symm y, model (D y)) =
      (⟨(chartAt Domain p).symm y, BundleTwoTensorCoordinates.lift e p (fun z a i => D z a i)
        ((chartAt Domain p).symm y)⟩ : Total (rank := rank) (E := E)) := by
  have ht : ((chartAt Domain p).symm y, model (D y)) ∈ (homChart e p).target :=
    ⟨⟨(chartAt Domain p).map_target hy, (chartAt Domain p).map_target hy, he⟩, mem_univ _⟩
  have hs (L : Domain →L[ℝ] MatrixFiber rank) :
      (LocalBundleMeasurable.homChart e p).symmL ℝ ((chartAt Domain p).symm y) L =
        (e.symmL ℝ ((chartAt Domain p).symm y)).comp
          (L.comp ((trivializationAt Domain (TangentSpace I) p).continuousLinearMapAt ℝ ((chartAt Domain p).symm y))) := by
    rw [(LocalBundleMeasurable.homChart e p).symmL_apply (R := ℝ)
      ⟨(chartAt Domain p).map_target hy, he⟩, Trivialization.symm_apply]
    · rfl
    · exact ⟨(chartAt Domain p).map_target hy, he⟩
  rw [inverse, ite_eq_left ht]
  change (⟨_, ((LocalBundleMeasurable.homChart e p).symmL ℝ _).comp
    ((model (D y)).comp ((trivializationAt Domain (TangentSpace I) p).continuousLinearMapAt ℝ _))⟩ :
      Total (rank := rank) (E := E)) = _
  congr 1
  ext v w
  simp only [ContinuousLinearMap.comp_apply]
  rw [hs]
  simp only [BundleTwoTensorCoordinates.lift,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, model, LocalBundleMeasurable.model,
    sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
    BundleCotangentMetric.tensor_apply, BundleCotangentMetric.form_apply,
    (chartAt Domain p).right_inv hy, map_sum, map_smul]

theorem coordinates_aemeasurable (p : M) (s : Patch p)
    (hE : MapsTo (chartAt Domain p).symm s.U e.baseSet)
    {D : Domain → TensorFiber rank} (hD : AEMeasurable D (domainMeasure s.U)) :
    AEMeasurable (fun y => (⟨(chartAt Domain p).symm y,
      BundleTwoTensorCoordinates.lift e p (fun z a i => D z a i) ((chartAt Domain p).symm y)⟩ :
        Total (rank := rank) (E := E))) (domainMeasure s.U) := by
  have hm := (inverse_measurable e p).comp_aemeasurable
    ((RiemannianChartVolume.inverse_measurable p).aemeasurable.prodMk
      (model_continuous.measurable.comp_aemeasurable hD))
  apply hm.congr
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
  dsimp only [Function.comp_apply]
  rw [RiemannianChartVolume.inverse_eq p (s.patch_target hy)]
  exact inverse_pair e p D (s.patch_target hy) (hE hy)

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]

theorem lift_aemeasurable (p : M) (s : Patch p)
    (hE : MapsTo (chartAt Domain p).symm s.U e.baseSet)
    {D : Domain → TensorFiber rank} (hD : AEMeasurable D (domainMeasure s.U)) :
    AEMeasurable (fun x => (⟨x, BundleTwoTensorCoordinates.lift e p (fun z a i => D z a i) x⟩ :
      Total (rank := rank) (E := E))) ((RiemannianVolume.volume (M := M)).restrict s.region) := by
  have hm := (coordinates_aemeasurable e p s hE hD).comp_quasiMeasurePreserving (RiemannianPatchAE.forward_quasi s)
  apply hm.congr
  filter_upwards [ae_restrict_mem s.region_open.measurableSet] with x hx
  rw [Function.comp_apply, RiemannianPatchAE.forward_eq p (s.region_source hx),
    (chartAt Domain p).left_inv (s.region_source hx)]

variable [T2Space M] [CompactSpace M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]

theorem reference_aemeasurable (p : M) (s : Patch p)
    (hK : MapsTo (chartAt Domain p).symm s.K e.baseSet) (z : OneFormH1Space.Space (rank := rank) s.U) :
    AEMeasurable (fun x => (⟨x, LocalWeakReferenceTensor.representative e s hK z x⟩ : Total (rank := rank) (E := E)))
      ((RiemannianVolume.volume (M := M)).restrict s.region) :=
  lift_aemeasurable e p s (fun _ hy => hK (s.patch_compact hy))
    (Lp.aestronglyMeasurable (CompactReferenceWeakH1.covariant e p s hK z)).aemeasurable

end
end YangMillsUniqueness.Geometry.LocalTwoTensorMeasurable
