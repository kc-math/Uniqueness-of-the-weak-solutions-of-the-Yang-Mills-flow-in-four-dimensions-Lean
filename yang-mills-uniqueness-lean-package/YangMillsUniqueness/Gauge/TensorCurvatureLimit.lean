import YangMillsUniqueness.Gauge.TensorCurvatureTransfer
import YangMillsUniqueness.Spatial.OrthogonalCoefficientLimit
import YangMillsUniqueness.Spatial.HilbertArrayContinuity

/-!
# Strong continuity of the actual full curvature conjugation

The ordered four-by-four tensor is assembled from its actual coefficient
classes. The checked orthogonal coefficient action passes strong gauge
and curvature limits, with no spatial derivatives of the gauge required.
-/

namespace YangMillsUniqueness.Gauge.TensorCurvatureLimit

noncomputable section
open MeasureTheory Geometry Spatial Filter
open HilbertCurvature OrthogonalCoefficientAction
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def component (i : Fin 4) : Lp (TensorFiber rank) 2 μ →L[ℝ] Lp (CoefficientFiber rank) 2 μ :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).compLpL 2 μ

theorem component_ae (i : Fin 4) (F : Lp (TensorFiber rank) 2 μ) :
    component i F =ᵐ[μ] fun x => F x i :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).coeFn_compLpL F

theorem conjugate_assemble (S : Value (rank := rank) (μ := μ)) (F : Lp (TensorFiber rank) 2 μ) :
    TensorCurvatureTransfer.conjugate S.val F S.property =
      HilbertArrayLp.assemble μ 2 (fun i => action S S (component i F)) := by
  apply Lp.ext
  filter_upwards [TensorCurvatureTransfer.conjugate_ae S.val F S.property,
    HilbertArrayLp.assemble_ae μ 2 (fun i => action S S (component i F)),
    ae_all_iff.mpr (fun i => action_ae_field S S (component i F)),
    ae_all_iff.mpr (fun i => component_ae i F)] with x hc ha hact hp
  rw [hc, ha]
  apply PiLp.ext
  intro i
  change GaugeForcing.action (S.val x) (S.val x) (F x i) = action S S (component i F) x
  rw [hact i, hp i]

theorem tendsto_conjugate {ι : Type*} {l : Filter ι}
    {S : ι → Value (rank := rank) (μ := μ)} {S₀ : Value (rank := rank) (μ := μ)}
    {F : ι → Lp (TensorFiber rank) 2 μ} {F₀ : Lp (TensorFiber rank) 2 μ}
    (hS : Tendsto S l (𝓝 S₀)) (hF : Tendsto F l (𝓝 F₀)) :
    Tendsto (fun n => TensorCurvatureTransfer.conjugate (S n).val (F n) (S n).property) l
      (𝓝 (TensorCurvatureTransfer.conjugate S₀.val F₀ S₀.property)) := by
  simp only [conjugate_assemble]
  apply HilbertArrayLp.tendsto_assemble
  intro i
  exact OrthogonalCoefficientLimit.tendsto_action hS hS
    (((component (rank := rank) (μ := μ) i).continuous.tendsto F₀).comp hF)

theorem continuous_conjugate : Continuous
    (fun z : Value (rank := rank) (μ := μ) × Lp (TensorFiber rank) 2 μ =>
      TensorCurvatureTransfer.conjugate z.1.val z.2 z.1.property) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact tendsto_conjugate continuous_fst.continuousAt continuous_snd.continuousAt

end
end YangMillsUniqueness.Gauge.TensorCurvatureLimit
