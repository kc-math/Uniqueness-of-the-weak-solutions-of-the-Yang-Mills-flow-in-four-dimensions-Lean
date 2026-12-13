import YangMillsUniqueness.Geometry.HilbertCurvature
import YangMillsUniqueness.Spatial.GaugeForcing

/-!
# Orthogonal conjugation of actual L2 curvature tensors

The Euclidean ordered tensor norm is preserved exactly. The transformed
field is constructed in L2 from measurable orthogonal gauges, without a
spatial derivative assumption. Distributional gauge covariance is a
separate theorem identifying this field with the transformed curvature.
-/

namespace YangMillsUniqueness.Gauge.TensorCurvatureTransfer

noncomputable section
open MeasureTheory Geometry Spatial Filter
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

def action (S : MatrixFiber rank) (F : HilbertCurvature.TensorFiber rank) : HilbertCurvature.TensorFiber rank :=
  WithLp.toLp 2 (fun i => GaugeForcing.action S S (F i))

@[simp] theorem action_apply (S : MatrixFiber rank) (F : HilbertCurvature.TensorFiber rank) (i j : Fin 4) :
    action S F i j = MatrixFiber.transpose S * F i j * S := rfl

theorem norm_action (S : MatrixFiber rank) (F : HilbertCurvature.TensorFiber rank)
    (hS : S * MatrixFiber.transpose S = 1) : ‖action S F‖ = ‖F‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [action, PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [GaugeForcing.action_apply, Gauge.norm_right_mul_orthogonal _ S hS, Gauge.norm_left_mul_orthogonal]
  simpa only [MatrixFiber.transpose_transpose] using hS

theorem continuous_action :
    Continuous (fun p : MatrixFiber rank × HilbertCurvature.TensorFiber rank => action p.1 p.2) := by
  have hp (i : Fin 4) : Continuous
      (fun p : MatrixFiber rank × HilbertCurvature.TensorFiber rank => ((p.1, p.2 i), p.1)) :=
    (continuous_fst.prodMk
      ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).continuous.comp continuous_snd)).prodMk
        continuous_fst
  have hi (i : Fin 4) : Continuous
      (fun p : MatrixFiber rank × HilbertCurvature.TensorFiber rank => GaugeForcing.action p.1 p.1 (p.2 i)) := by
    simpa only [Function.comp_def] using (GaugeForcing.continuous_action (rank := rank)).comp (hp i)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => CoefficientFiber rank)).comp (continuous_pi hi)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem memLp_action (S : Lp (MatrixFiber rank) 2 μ) (F : Lp (HilbertCurvature.TensorFiber rank) 2 μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1) :
    MemLp (fun x => action (S x) (F x)) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => action (S x) (F x)) μ :=
    (continuous_action (rank := rank)).comp_aestronglyMeasurable
      (f := fun x => (S x, F x)) ((Lp.aestronglyMeasurable S).prodMk (Lp.aestronglyMeasurable F))
  exact (Lp.memLp F).congr_norm hm (hS.mono fun x hx => (norm_action (S x) (F x) hx).symm)

def conjugate (S : Lp (MatrixFiber rank) 2 μ) (F : Lp (HilbertCurvature.TensorFiber rank) 2 μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1) : Lp (HilbertCurvature.TensorFiber rank) 2 μ :=
  (memLp_action S F hS).toLp (fun x => action (S x) (F x))

theorem conjugate_ae (S : Lp (MatrixFiber rank) 2 μ) (F : Lp (HilbertCurvature.TensorFiber rank) 2 μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1) :
    conjugate S F hS =ᵐ[μ] fun x => action (S x) (F x) := MemLp.coeFn_toLp _

theorem norm_conjugate (S : Lp (MatrixFiber rank) 2 μ) (F : Lp (HilbertCurvature.TensorFiber rank) 2 μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1) : ‖conjugate S F hS‖ = ‖F‖ := by
  simp only [Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [conjugate_ae S F hS, hS] with x hx ho
  rw [hx, norm_action (S x) (F x) ho]

end
end YangMillsUniqueness.Gauge.TensorCurvatureTransfer
