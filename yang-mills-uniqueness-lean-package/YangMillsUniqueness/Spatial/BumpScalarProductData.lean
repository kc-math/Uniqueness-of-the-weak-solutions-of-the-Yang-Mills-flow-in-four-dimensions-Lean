import YangMillsUniqueness.Spatial.GlobalSmoothScalarProduct

/-! Genuine compact bump functions supply the bounded scalar and actual
derivative data for global H1 multiplication. The derivative bound is
constructed from compactness. A canonical physical-ball interior cutoff
has support inside the ball and is one on its smaller closed ball. -/

namespace YangMillsUniqueness.Spatial.BumpScalarProductData
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
variable {b : Domain} (φ : ContDiffBump b)

def derivativeBound : ℝ := Classical.choose (WeakCutoff.exists_scalarGradient_bound
  (show ContDiff ℝ 1 φ from φ.contDiff) φ.hasCompactSupport)

theorem derivativeBound_nonneg : 0≤derivativeBound φ :=
  (Classical.choose_spec (WeakCutoff.exists_scalarGradient_bound
    (show ContDiff ℝ 1 φ from φ.contDiff) φ.hasCompactSupport)).1

theorem derivative_le (i : Fin 4) (x : Domain) : ‖testDerivative φ x i‖≤derivativeBound φ :=
  (PiLp.norm_apply_le (WeakCutoff.scalarGradient φ x) i).trans
    ((Classical.choose_spec (WeakCutoff.exists_scalarGradient_bound
      (show ContDiff ℝ 1 φ from φ.contDiff) φ.hasCompactSupport)).2 x)

theorem scalar_le (x : Domain) : ‖φ x‖≤1 := by
  rw [Real.norm_of_nonneg φ.nonneg]
  exact φ.le_one

def data : GlobalSmoothScalarProduct.Data where
  scalar := {
    value := φ
    measurable := φ.continuous.aestronglyMeasurable
    bound := 1
    nonneg := by norm_num
    bounded := Eventually.of_forall (scalar_le φ) }
  smooth := φ.contDiff
  derivative := fun i => {
    value := fun x => testDerivative φ x i
    measurable := (((show ContDiff ℝ (⊤ : ℕ∞) φ from φ.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    bound := derivativeBound φ
    nonneg := derivativeBound_nonneg φ
    bounded := Eventually.of_forall (derivative_le φ i) }
  derivative_eq := fun _ _ => rfl

theorem data_value : (data φ).scalar.value=φ := rfl
theorem data_derivative (i : Fin 4) : ((data φ).derivative i).value=fun x => testDerivative φ x i := rfl

variable (b : Domain) {r : ℝ} (hr : 0<r)

def cutoff : ContDiffBump b where
  rIn := r/4
  rOut := r/2
  rIn_pos := div_pos hr (by norm_num)
  rIn_lt_rOut := by linarith

theorem support_inside : tsupport (cutoff b hr)⊆ball b r := by
  rw [(cutoff b hr).tsupport_eq]
  apply closedBall_subset_ball
  change r/2<r
  linarith

theorem one {x : Domain} (hx : x∈closedBall b (r/4)) : cutoff b hr x=1 :=
  (cutoff b hr).one_of_mem_closedBall hx

def interiorData : GlobalSmoothScalarProduct.Data := data (cutoff b hr)

theorem interiorData_support : tsupport (interiorData b hr).scalar.value⊆ball b r := support_inside b hr

end
end YangMillsUniqueness.Spatial.BumpScalarProductData
