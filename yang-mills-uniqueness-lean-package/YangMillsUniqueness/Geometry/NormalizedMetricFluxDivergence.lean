import YangMillsUniqueness.Geometry.NormalizedWindowTwoFormFlux

/-! The actual normalized two-form metric flux divergence is assembled
from the actual weak covariant flux-gradient classes. It retains every
differentiated metric coefficient and preserves the proper Lie algebra. -/

namespace YangMillsUniqueness.Geometry.NormalizedMetricFluxDivergence
noncomputable section
open Bundle Manifold MeasureTheory Set Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open SmoothChartTwoFormH1
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)
local notation "w" => NormalizedChartTransitionWindow.window d

def component (F : Fields rank 2 (w).U) (C : Gradients rank (w).U) (l : Fin 4) : Lp (MatrixFiber rank) 2 (w).sourceMeasure :=
  ∑ j : Fin 4,CompactScalarGradient.project (w).toWindow j (NormalizedWindowTwoFormFlux.fluxGradient d F C j l)

def divergence (F : Fields rank 2 (w).U) (C : Gradients rank (w).U) : Lp (CoefficientFiber rank) 2 (w).sourceMeasure :=
  HilbertArrayLp.assemble (w).sourceMeasure 2 (component d F C)

theorem component_ae (F : Fields rank 2 (w).U) (C : Gradients rank (w).U) (l : Fin 4) :
    component d F C l =ᵐ[(w).sourceMeasure] fun y => ∑ j : Fin 4,NormalizedWindowTwoFormFlux.fluxGradient d F C j l y j := by
  filter_upwards [HilbertArrayLp.lp_sum_ae (w).sourceMeasure 2 Finset.univ
      (fun j => CompactScalarGradient.project (w).toWindow j (NormalizedWindowTwoFormFlux.fluxGradient d F C j l)),
    ae_all_iff.mpr (fun j => CompactScalarGradient.project_ae (w).toWindow j (NormalizedWindowTwoFormFlux.fluxGradient d F C j l))]
      with y hs hp
  change component d F C l y=_ at hs
  rw [hs]
  exact Finset.sum_congr rfl (fun j _ => hp j)

theorem divergence_ae (F : Fields rank 2 (w).U) (C : Gradients rank (w).U) :
    ∀ᵐ y ∂(w).sourceMeasure,∀ l,divergence d F C y l=∑ j : Fin 4,NormalizedWindowTwoFormFlux.fluxGradient d F C j l y j := by
  filter_upwards [HilbertArrayLp.assemble_ae (w).sourceMeasure 2 (component d F C),
    ae_all_iff.mpr (component_ae d F C)] with y ha hc
  change divergence d F C y=_ at ha
  rw [ha]
  exact hc

theorem divergence_component_ae (F : Fields rank 2 (w).U) (C : Gradients rank (w).U) :
    ∀ᵐ y ∂(w).sourceMeasure,∀ l,divergence d F C y l=component d F C l y := by
  filter_upwards [HilbertArrayLp.assemble_ae (w).sourceMeasure 2 (component d F C)] with y ha
  change divergence d F C y=_ at ha
  rw [ha]
  exact fun _ => rfl

theorem fluxGradient_mem (L : Submodule ℝ (MatrixFiber rank))
    (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U)
    (C : Gradients rank (NormalizedChartTransitionWindow.window d).U)
    (hF : ∀ᵐ y ∂(NormalizedChartTransitionWindow.window d).sourceMeasure,∀ i k,F i k y∈L)
    (hC : ∀ᵐ y ∂(NormalizedChartTransitionWindow.window d).sourceMeasure,∀ i k m,C i k y m∈L) (j l : Fin 4) :
    ∀ᵐ y ∂(w).sourceMeasure,∀ m,NormalizedWindowTwoFormFlux.fluxGradient d F C j l y m∈L := by
  filter_upwards [NormalizedWindowTwoFormFlux.gradient_ae d F C j l,hF,hC] with y he hf hc
  rw [he]
  intro m
  change (∑ z : Pair,
    (testDerivative (NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l) y m • F z.1 z.2 y+
      NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l y • C z.1 z.2 y m))∈L
  exact L.sum_mem (fun z _ => L.add_mem (L.smul_mem _ (hf z.1 z.2)) (L.smul_mem _ (hc z.1 z.2 m)))

theorem divergence_mem (L : Submodule ℝ (MatrixFiber rank))
    (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U)
    (C : Gradients rank (NormalizedChartTransitionWindow.window d).U)
    (hF : ∀ᵐ y ∂(NormalizedChartTransitionWindow.window d).sourceMeasure,∀ i k,F i k y∈L)
    (hC : ∀ᵐ y ∂(NormalizedChartTransitionWindow.window d).sourceMeasure,∀ i k m,C i k y m∈L) :
    ∀ᵐ y ∂(w).sourceMeasure,∀ l,divergence d F C y l∈L := by
  filter_upwards [divergence_ae d F C,
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun l => fluxGradient_mem d L F C hF hC j l))] with y he hl
  intro l
  rw [he l]
  exact L.sum_mem (fun j _ => hl j l j)

end
end YangMillsUniqueness.Geometry.NormalizedMetricFluxDivergence
