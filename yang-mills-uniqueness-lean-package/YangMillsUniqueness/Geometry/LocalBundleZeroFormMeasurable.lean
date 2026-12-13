import YangMillsUniqueness.Geometry.LocalBundleMeasurable

/-! Genuine zero-form lifts are measurable in the actual Borel bundle
TOTAL SPACE. No measurability of a default frame selector is needed. -/
namespace YangMillsUniqueness.Geometry.LocalBundleZeroFormMeasurable
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  {E : M→Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x,NormedAddCommGroup (E x)] [∀ x,NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas e]
  [MeasurableSpace (TotalSpace (MatrixFiber rank) E)] [BorelSpace (TotalSpace (MatrixFiber rank) E)]

def inverse (p : M) (z : M×MatrixFiber rank) : TotalSpace (MatrixFiber rank) E := by
  classical
  exact if z∈e.target then e.toOpenPartialHomeomorph.symm z else ⟨p,0⟩

omit [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [∀ x,NormedSpace ℝ (E x)] [FiberBundle (MatrixFiber rank) E]
  [VectorBundle ℝ (MatrixFiber rank) E] [MemTrivializationAtlas e] in
theorem inverse_measurable (p : M) : Measurable (inverse e p) := by
  classical
  exact e.toOpenPartialHomeomorph.continuousOn_symm.measurable_piecewise
    continuous_const.continuousOn e.open_target.measurableSet

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace (TotalSpace (MatrixFiber rank) E)]
  [BorelSpace (TotalSpace (MatrixFiber rank) E)] [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] in
theorem inverse_pair (p : M) (x : M) (q : MatrixFiber rank) (he : x∈e.baseSet) :
    inverse e p (x,q)=(⟨x,e.symmL ℝ x q⟩ : TotalSpace (MatrixFiber rank) E) := by
  have ht : (x,q)∈e.target := e.mem_target.mpr he
  rw [inverse,ite_eq_left ht]
  rw [Trivialization.symmL_apply _ he]
  exact (e.mk_symm he q).symm

omit [RiemannianBundle (fun x : M=>TangentSpace I x)] [IsManifold I (⊤ : ℕ∞) M] in
theorem coordinates_aemeasurable (p : M) (s : Patch p)
    (hE : MapsTo (chartAt Domain p).symm s.U e.baseSet)
    {a : Domain→MatrixFiber rank} (ha : AEMeasurable a (domainMeasure s.U)) :
    AEMeasurable (fun y=>(⟨(chartAt Domain p).symm y,
      e.symmL ℝ ((chartAt Domain p).symm y) (a y)⟩ : TotalSpace (MatrixFiber rank) E))
      (domainMeasure s.U) := by
  have hm := (inverse_measurable e p).comp_aemeasurable
    ((RiemannianChartVolume.inverse_measurable p).aemeasurable.prodMk ha)
  apply hm.congr
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
  dsimp only [Function.comp_apply]
  rw [RiemannianChartVolume.inverse_eq p (s.patch_target hy)]
  exact inverse_pair e p _ _ (hE hy)

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]

theorem lift_aemeasurable (p : M) (s : Patch p)
    (hE : MapsTo (chartAt Domain p).symm s.U e.baseSet)
    {a : Domain→MatrixFiber rank} (ha : AEMeasurable a (domainMeasure s.U)) :
    AEMeasurable (fun x=>(⟨x,e.symmL ℝ x (a (chartAt Domain p x))⟩ : TotalSpace (MatrixFiber rank) E))
      ((RiemannianVolume.volume (M := M)).restrict s.region) := by
  have hm := (coordinates_aemeasurable e p s hE ha).comp_quasiMeasurePreserving
    (RiemannianPatchAE.forward_quasi s)
  apply hm.congr
  filter_upwards [ae_restrict_mem s.region_open.measurableSet] with x hx
  rw [Function.comp_apply,RiemannianPatchAE.forward_eq p (s.region_source hx),
    (chartAt Domain p).left_inv (s.region_source hx)]

end
end YangMillsUniqueness.Geometry.LocalBundleZeroFormMeasurable
