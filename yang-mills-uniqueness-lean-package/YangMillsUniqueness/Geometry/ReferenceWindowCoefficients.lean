import YangMillsUniqueness.Geometry.ReferenceSpatialCoefficients

/-! The actual reference covector law on an admitted compact comparison
window, using the same measurable chart extension as the weak L2 maps. -/

namespace YangMillsUniqueness.Geometry.ReferenceWindowCoefficients
noncomputable section
open Bundle Manifold Set Filter Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric ManifoldSobolevChart
open scoped Bundle ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas f]
  (p q : M) (w : NonlinearChartMeasure.Window)
  (hS : w.chart.source ⊆ (transition p q).source)
  (hA : EqOn w.chart (transition p q) w.chart.source)
  (hF : MapsTo (chartAt Domain p).symm w.U f.baseSet)

include hS hA hF in
theorem change_covector {y : Domain} (hy : y ∈ w.U) (i : Fin 4) :
    CompactReferenceWeakH1.coefficients f p y i =
      ∑ a : Fin 4, (fderiv ℝ w.chart y (EuclideanSpace.single i 1)) a •
        CompactReferenceWeakH1.coefficients f q (NonlinearChartMeasure.point w.chart y) a := by
  have hs := w.patch_source hy
  have ht := hS hs
  have hyt : y ∈ (chartAt Domain p).target := ht.1
  have hxq : (chartAt Domain p).symm y ∈ (chartAt Domain q).source := ht.2
  have heq : (w.chart : Domain → Domain) =ᶠ[𝓝 y] (transition p q) :=
    Filter.Eventually.mono (w.chart.open_source.mem_nhds hs) fun _ hz => hA hz
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  have h := ReferenceSpatialCoefficients.spatial_change f p q ((chartAt Domain p).map_target hyt) hxq (hF hy) i
  rw [(chartAt Domain p).right_inv hyt] at h
  change CompactReferenceWeakH1.coefficients f p y i =
    ∑ a : Fin 4, (fderiv ℝ (transition p q) y (EuclideanSpace.single i 1)) a •
      CompactReferenceWeakH1.coefficients f q (transition p q y) a at h
  rw [← hA hs, ← hd] at h
  simpa only [NonlinearChartMeasure.point_eq _ hs] using h

end
end YangMillsUniqueness.Geometry.ReferenceWindowCoefficients
