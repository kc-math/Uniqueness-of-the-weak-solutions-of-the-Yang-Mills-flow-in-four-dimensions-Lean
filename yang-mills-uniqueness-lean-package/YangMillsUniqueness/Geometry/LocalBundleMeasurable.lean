import YangMillsUniqueness.Geometry.LocalBundleH1Space
import YangMillsUniqueness.Geometry.RiemannianPatchAE

/-!
# Measurable actual bundle representatives of the local Sobolev classes

Measurability is in the Borel total space of tangent-to-bundle maps.
It follows from the actual Hom-bundle trivialization and the L2
coefficient representative. Measurability of a scalar norm alone is
never used to infer measurability of a section.
-/

namespace YangMillsUniqueness.Geometry.LocalBundleMeasurable
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
local instance (rank : ℕ) : MeasurableSpace (CoefficientFiber rank) := borel _
local instance (rank : ℕ) : BorelSpace (CoefficientFiber rank) := ⟨rfl⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas e]

abbrev Total := TotalSpace (Domain →L[ℝ] MatrixFiber rank) (fun x => TangentSpace I x →L[ℝ] E x)

def model (a : CoefficientFiber rank) : Domain →L[ℝ] MatrixFiber rank :=
  ∑ i : Fin 4, (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).smulRight (a i)

omit [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [TopologicalSpace (TotalSpace (MatrixFiber rank) E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℝ (E x)] [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E] in
theorem model_continuous : Continuous (model (rank := rank)) :=
  continuous_finsetSum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ Domain (MatrixFiber rank)
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i)).continuous.comp
        (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).continuous)

def homChart (p : M) :=
  (trivializationAt Domain (TangentSpace I) p).continuousLinearMap (RingHom.id ℝ) e

variable [MeasurableSpace (Total (rank := rank) (E := E))] [BorelSpace (Total (rank := rank) (E := E))]

def inverse (p : M) (z : M × (Domain →L[ℝ] MatrixFiber rank)) : Total (rank := rank) (E := E) := by
  classical
  exact if z ∈ (homChart e p).target then (homChart e p).toOpenPartialHomeomorph.symm z else ⟨p, 0⟩

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem inverse_measurable (p : M) : Measurable (inverse e p) := by
  classical
  exact (homChart e p).toOpenPartialHomeomorph.continuousOn_symm.measurable_piecewise
    continuous_const.continuousOn (homChart e p).open_target.measurableSet

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace (Total (rank := rank) (E := E))]
  [BorelSpace (Total (rank := rank) (E := E))] in
theorem inverse_pair (p : M) (a : Domain → CoefficientFiber rank) {y : Domain}
    (hy : y ∈ (chartAt Domain p).target) (he : (chartAt Domain p).symm y ∈ e.baseSet) :
    inverse e p ((chartAt Domain p).symm y, model (a y)) =
      (⟨(chartAt Domain p).symm y, BundleOneFormCoordinates.lift e p (fun z i => a z i)
        ((chartAt Domain p).symm y)⟩ : Total (rank := rank) (E := E)) := by
  have ht : ((chartAt Domain p).symm y, model (a y)) ∈ (homChart e p).target :=
    ⟨⟨(chartAt Domain p).map_target hy, he⟩, mem_univ _⟩
  rw [inverse, ite_eq_left ht]
  change (⟨_, (e.symmL ℝ _).comp ((model (a y)).comp
    ((trivializationAt Domain (TangentSpace I) p).continuousLinearMapAt ℝ _))⟩ : Total (rank := rank) (E := E)) = _
  congr 1
  ext v
  simp only [BundleOneFormCoordinates.lift, ContinuousLinearMap.comp_apply, model,
    sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
    BundleCotangentMetric.form_apply, (chartAt Domain p).right_inv hy]

theorem coordinates_aemeasurable (p : M) (s : Patch p)
    (hE : MapsTo (chartAt Domain p).symm s.U e.baseSet)
    {a : Domain → CoefficientFiber rank} (ha : AEMeasurable a (domainMeasure s.U)) :
    AEMeasurable (fun y => (⟨(chartAt Domain p).symm y,
      BundleOneFormCoordinates.lift e p (fun z i => a z i) ((chartAt Domain p).symm y)⟩ : Total (rank := rank) (E := E)))
      (domainMeasure s.U) := by
  have hm := (inverse_measurable e p).comp_aemeasurable
    ((RiemannianChartVolume.inverse_measurable p).aemeasurable.prodMk
      (model_continuous.measurable.comp_aemeasurable ha))
  apply hm.congr
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
  dsimp only [Function.comp_apply]
  rw [RiemannianChartVolume.inverse_eq p (s.patch_target hy)]
  exact inverse_pair e p a (s.patch_target hy) (hE hy)

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]

theorem lift_aemeasurable (p : M) (s : Patch p)
    (hE : MapsTo (chartAt Domain p).symm s.U e.baseSet)
    {a : Domain → CoefficientFiber rank} (ha : AEMeasurable a (domainMeasure s.U)) :
    AEMeasurable (fun x => (⟨x, BundleOneFormCoordinates.lift e p (fun z i => a z i) x⟩ : Total (rank := rank) (E := E)))
      ((RiemannianVolume.volume (M := M)).restrict s.region) := by
  have hm := (coordinates_aemeasurable e p s hE ha).comp_quasiMeasurePreserving
    (RiemannianPatchAE.forward_quasi s)
  apply hm.congr
  filter_upwards [ae_restrict_mem s.region_open.measurableSet] with x hx
  rw [Function.comp_apply, RiemannianPatchAE.forward_eq p (s.region_source hx),
    (chartAt Domain p).left_inv (s.region_source hx)]

theorem representative_aemeasurable (p : M) (s : Patch p)
    (hE : MapsTo (chartAt Domain p).symm s.U e.baseSet)
    (z : OneFormH1Space.Space (rank := rank) s.U) :
    AEMeasurable (fun x => (⟨x, LocalBundleH1Space.representative e s z x⟩ : Total (rank := rank) (E := E)))
      ((RiemannianVolume.volume (M := M)).restrict s.region) :=
  lift_aemeasurable e p s hE (Lp.aestronglyMeasurable (OneFormH1Space.value s.U z)).aemeasurable

end
end YangMillsUniqueness.Geometry.LocalBundleMeasurable
