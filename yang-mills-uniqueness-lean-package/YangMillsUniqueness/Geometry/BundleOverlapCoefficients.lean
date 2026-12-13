import YangMillsUniqueness.Geometry.BundleOverlapRegion
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Atlas L2 comparison maps are coefficients of the actual sections

The proof identifies the extended pullback, the actual chart derivative,
and the actual target-frame transition. Equality of the L2 comparison
maps thus has geometric content for the reconstructed bundle sections.
-/

namespace YangMillsUniqueness.Geometry.BundleOverlapCoefficients
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch ManifoldSobolevChart
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [MemTrivializationAtlas e] [MemTrivializationAtlas f]

theorem transport_representative_ae (p q : M) (s : Patch q)
    (hE : MapsTo (chartAt Domain q).symm s.U e.baseSet)
    (w : NonlinearChartMeasure.Window)
    (hS : w.chart.source ⊆ (transition p q).source)
    (hA : EqOn w.chart (transition p q) w.chart.source)
    (hb : ContinuousOn (chartAt Domain p).symm w.chart.source)
    (hB : MapsTo (chartAt Domain p).symm w.chart.source (e.baseSet ∩ f.baseSet))
    (himage : w.chart '' w.U ⊆ s.U) (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ y ∂domainMeasure w.U, ∀ i : Fin 4,
      BundleFrameLpTransport.transport e f w (chartAt Domain p).symm hb hB
        (Measure.restrict_mono himage le_rfl) (OneFormH1Space.value s.U z) y i =
      BundleOneFormCoordinates.coefficients f p (LocalBundleH1Space.representative e s z) y i := by
  filter_upwards [BundleFrameLpTransport.transport_ae e f w (chartAt Domain p).symm hb hB
    (Measure.restrict_mono himage le_rfl) (OneFormH1Space.value s.U z),
    ae_restrict_mem w.open_patch.measurableSet] with y ht hy
  have hs := w.patch_source hy
  have heq : (w.chart : Domain → Domain) =ᶠ[𝓝 y] (transition p q) :=
    Filter.Eventually.mono (w.chart.open_source.mem_nhds hs) fun _ hz => hA hz
  have hd : fderiv ℝ w.chart y = fderiv ℝ (transition p q) y :=
    heq.fderiv_eq
  have hi : transition p q y ∈ s.U := by
    rw [← hA hs]
    exact himage (mem_image_of_mem _ hy)
  intro i
  rw [ht, BundleFrameLpTransport.field, BundleFrameLpTransport.actionL_apply,
    NonlinearChartDifferential.action_apply, NonlinearChartMeasure.point_eq _ hs, hA hs, hd,
    BundleOneFormTransition.coefficients_chart e f p q _ (hS hs) (hB hs) i]
  simp only [LocalBundleH1Space.coefficients_representative e s hE z hi]
  rfl

theorem coefficients_injective (p : M) (A B : ∀ x : M, TangentSpace I x →L[ℝ] E x)
    {y : Domain} (hy : y ∈ (chartAt Domain p).target) (he : (chartAt Domain p).symm y ∈ e.baseSet)
    (h : ∀ i, BundleOneFormCoordinates.coefficients e p A y i = BundleOneFormCoordinates.coefficients e p B y i) :
    A ((chartAt Domain p).symm y) = B ((chartAt Domain p).symm y) := by
  rw [← BundleOneFormCoordinates.lift_coefficients e p A ((chartAt Domain p).map_target hy) he,
    ← BundleOneFormCoordinates.lift_coefficients e p B ((chartAt Domain p).map_target hy) he]
  dsimp only [BundleOneFormCoordinates.lift]
  rw [(chartAt Domain p).right_inv hy]
  congr 2
  funext i
  exact h i

end
end YangMillsUniqueness.Geometry.BundleOverlapCoefficients
