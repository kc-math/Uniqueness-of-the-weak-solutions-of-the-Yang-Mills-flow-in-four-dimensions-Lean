import YangMillsUniqueness.Spatial.MatrixCoefficientProducts
import YangMillsUniqueness.Gauge.ForcedMatrixEstimate

/-!
# Physical forcing in the relative-gauge equation

For measurable orthogonal gauges Q and R, the actual coefficient field
`Qᵀ B R` belongs to L2 whenever the physical connection difference B does.
Its L2 norm is exactly that of B. No spatial L4 regularity of the physical
connections or absolute gauges is needed for this step.
-/

namespace YangMillsUniqueness.Spatial.GaugeForcing
noncomputable section
open MeasureTheory WithLp Geometry
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {rank : ℕ}

def action (Q R : MatrixFiber rank) (B : CoefficientFiber rank) :
    CoefficientFiber rank := toLp 2 (fun i => MatrixFiber.transpose Q * B i * R)

@[simp] theorem action_apply (Q R : MatrixFiber rank) (B : CoefficientFiber rank) (i : Fin 4) :
    action Q R B i = MatrixFiber.transpose Q * B i * R := rfl

/-- Two independent orthogonal changes of frame preserve the array norm. -/
theorem norm_action (Q R : MatrixFiber rank) (B : CoefficientFiber rank)
    (hQ : Q * MatrixFiber.transpose Q = 1) (hR : R * MatrixFiber.transpose R = 1) :
    ‖action Q R B‖ = ‖B‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [action_apply, Gauge.norm_right_mul_orthogonal _ R hR]
  rw [Gauge.norm_left_mul_orthogonal]
  simpa only [MatrixFiber.transpose_transpose] using hQ

theorem continuous_action :
    Continuous (fun p : (MatrixFiber rank × CoefficientFiber rank) × MatrixFiber rank =>
      action p.1.1 p.2 p.1.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact ((MatrixFiber.transposeL.continuous.comp (continuous_fst.comp continuous_fst)).mul
    ((PiLp.continuous_apply 2 _ i).comp (continuous_snd.comp continuous_fst))).mul continuous_snd

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem aestronglyMeasurable_action {Q R : X → MatrixFiber rank}
    (hQm : AEStronglyMeasurable Q μ) (hRm : AEStronglyMeasurable R μ)
    (B : Lp (CoefficientFiber rank) 2 μ) :
    AEStronglyMeasurable (fun x => action (Q x) (R x) (B x)) μ := by
  have hm : AEStronglyMeasurable
      (fun x => ((Q x, B x), R x)) μ :=
    (hQm.prodMk (Lp.aestronglyMeasurable B)).prodMk hRm
  exact (continuous_action (rank := rank)).comp_aestronglyMeasurable
    (f := fun x => ((Q x, B x), R x)) hm

theorem memLp_action {Q R : X → MatrixFiber rank}
    (hQm : AEStronglyMeasurable Q μ) (hRm : AEStronglyMeasurable R μ)
    (hQ : ∀ᵐ x ∂μ, Q x * MatrixFiber.transpose (Q x) = 1)
    (hR : ∀ᵐ x ∂μ, R x * MatrixFiber.transpose (R x) = 1)
    (B : Lp (CoefficientFiber rank) 2 μ) : MemLp (fun x => action (Q x) (R x) (B x)) 2 μ := by
  refine (Lp.memLp B).congr_norm (aestronglyMeasurable_action hQm hRm B) ?_
  filter_upwards [hQ, hR] with x hx hy
  exact (norm_action (Q x) (R x) (B x) hx hy).symm

/-- The actual physical error field, as a constructed L2 equivalence class. -/
def toLp {Q R : X → MatrixFiber rank}
    (hQm : AEStronglyMeasurable Q μ) (hRm : AEStronglyMeasurable R μ)
    (hQ : ∀ᵐ x ∂μ, Q x * MatrixFiber.transpose (Q x) = 1)
    (hR : ∀ᵐ x ∂μ, R x * MatrixFiber.transpose (R x) = 1)
    (B : Lp (CoefficientFiber rank) 2 μ) : Lp (CoefficientFiber rank) 2 μ :=
  (memLp_action hQm hRm hQ hR B).toLp (fun x => action (Q x) (R x) (B x))

theorem toLp_ae {Q R : X → MatrixFiber rank}
    (hQm : AEStronglyMeasurable Q μ) (hRm : AEStronglyMeasurable R μ)
    (hQ : ∀ᵐ x ∂μ, Q x * MatrixFiber.transpose (Q x) = 1)
    (hR : ∀ᵐ x ∂μ, R x * MatrixFiber.transpose (R x) = 1)
    (B : Lp (CoefficientFiber rank) 2 μ) :
    toLp hQm hRm hQ hR B =ᵐ[μ] fun x => action (Q x) (R x) (B x) :=
  MemLp.coeFn_toLp _

theorem norm_toLp {Q R : X → MatrixFiber rank}
    (hQm : AEStronglyMeasurable Q μ) (hRm : AEStronglyMeasurable R μ)
    (hQ : ∀ᵐ x ∂μ, Q x * MatrixFiber.transpose (Q x) = 1)
    (hR : ∀ᵐ x ∂μ, R x * MatrixFiber.transpose (R x) = 1)
    (B : Lp (CoefficientFiber rank) 2 μ) : ‖toLp hQm hRm hQ hR B‖ = ‖B‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [toLp_ae hQm hRm hQ hR B, hQ, hR] with x hx hqx hrx
  rw [hx, norm_action (Q x) (R x) (B x) hqx hrx]

end
end YangMillsUniqueness.Spatial.GaugeForcing
