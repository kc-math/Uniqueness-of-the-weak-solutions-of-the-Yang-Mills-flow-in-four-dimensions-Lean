import YangMillsUniqueness.Geometry.RiemannianPatchAE
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Actual scalar integral transport from local coefficient realizations.
Measurability on the manifold is derived from the coordinate realization. -/

namespace YangMillsUniqueness.Geometry.RiemannianPatchIntegral
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial.WeakCoulombAlignment
open ManifoldTangentMetric RiemannianChartVolume
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

theorem realization (f : M → ℝ) (g : Domain → ℝ)
    (hg : Integrable g (coordinateMeasure p s.U))
    (he : ∀ᵐ y ∂domainMeasure s.U, f ((chartAt Domain p).symm y) = g y) :
    IntegrableOn f s.region (RiemannianVolume.volume (M := M)) ∧
      (∫ x in s.region, f x ∂RiemannianVolume.volume) = ∫ y, g y ∂coordinateMeasure p s.U := by
  have hm : AEStronglyMeasurable g
      (Measure.map (RiemannianPatchAE.forward p) ((RiemannianVolume.volume (M := M)).restrict s.region)) := by
    rw [RiemannianPatchAE.map_forward s]
    exact hg.aestronglyMeasurable
  have hi : Integrable g
      (Measure.map (RiemannianPatchAE.forward p) ((RiemannianVolume.volume (M := M)).restrict s.region)) := by
    rwa [RiemannianPatchAE.map_forward s]
  have hc := (integrable_map_measure hm (RiemannianPatchAE.forward_measurable p).aemeasurable).mp hi
  have hfg : f =ᵐ[(RiemannianVolume.volume (M := M)).restrict s.region]
      g ∘ RiemannianPatchAE.forward p := by
    apply (RiemannianPatchAE.ae_iff s).mpr
    filter_upwards [he, ae_restrict_mem s.open_patch.measurableSet] with y hy hu
    rw [Function.comp_apply, RiemannianPatchAE.forward_eq p ((chartAt Domain p).map_target (s.patch_target hu)),
      (chartAt Domain p).right_inv (s.patch_target hu)]
    exact hy
  refine ⟨hc.congr hfg.symm, ?_⟩
  rw [integral_congr_ae hfg]
  have ht := integral_map (RiemannianPatchAE.forward_measurable p).aemeasurable hm
  rw [RiemannianPatchAE.map_forward s] at ht
  exact ht.symm

end
end YangMillsUniqueness.Geometry.RiemannianPatchIntegral
