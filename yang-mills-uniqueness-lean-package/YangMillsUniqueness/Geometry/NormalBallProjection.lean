import YangMillsUniqueness.Geometry.NormalBallCurrent
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth tangential projection near a sphere

The radial denominator is removed near the center by an actual smooth
cutoff. On the sphere the operator is the orthogonal tangential projection.
No singular coefficient is differentiated at the center.
-/

namespace YangMillsUniqueness.Geometry.NormalBallProjection

noncomputable section
open Set Metric Filter
open scoped Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ}

def radiusCoordinate (c : EuclideanFour) (i : Fin 4) (x : EuclideanFour) : ℝ := (x - c) i

theorem contDiff_radiusCoordinate (c : EuclideanFour) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (radiusCoordinate c i) :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).contDiff.comp (contDiff_id.sub contDiff_const)

def radialWeight (c : EuclideanFour) (r : ℝ) (x : EuclideanFour) : ℝ :=
  Real.smoothTransition (2 * ‖x - c‖ ^ 2 / r ^ 2 - 1) / ‖x - c‖ ^ 2

private theorem radialWeight_zero (c : EuclideanFour) {r : ℝ} (hr : 0 < r)
    {x : EuclideanFour} (hx : ‖x - c‖ < r / 2) : radialWeight c r x = 0 := by
  have hz : Real.smoothTransition (2 * ‖x - c‖ ^ 2 / r ^ 2 - 1) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    rw [sub_nonpos, div_le_iff₀ (sq_pos_of_pos hr)]
    nlinarith [norm_nonneg (x - c)]
  simp only [radialWeight, hz, zero_div]

/-- The cutoff makes the coefficient genuinely C-infinity everywhere. -/
theorem contDiff_radialWeight (c : EuclideanFour) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (radialWeight c r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = c
  · subst x
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds c (half_pos hr)] with y hy
    exact radialWeight_zero c hr (by simpa only [mem_ball, dist_eq_norm] using hy)
  · have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanFour => ‖y - c‖ ^ 2) x :=
      (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
    exact (Real.smoothTransition.contDiff.contDiffAt.comp x
      (((contDiffAt_const.mul hs).div_const _).sub contDiffAt_const)).div hs
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))

def correctionWeight (c : EuclideanFour) (r : ℝ) (i : Fin 4) (x : EuclideanFour) : ℝ :=
  radialWeight c r x * radiusCoordinate c i x

theorem contDiff_correctionWeight (c : EuclideanFour) {r : ℝ} (hr : 0 < r) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (correctionWeight c r i) :=
  (contDiff_radialWeight c hr).mul (contDiff_radiusCoordinate c i)

def normalPotential (c : EuclideanFour) (A : MatrixConnection rank) (x : EuclideanFour) :
    MatrixFiber rank := ∑ i, radiusCoordinate c i x • A x i

def project (c : EuclideanFour) (r : ℝ) (A : MatrixConnection rank) (x : EuclideanFour) (i : Fin 4) :
    MatrixFiber rank := A x i - correctionWeight c r i x • normalPotential c A x

theorem contDiff_normalPotential (c : EuclideanFour) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) :
    ContDiff ℝ (⊤ : ℕ∞) (normalPotential c A) :=
  ContDiff.sum fun i _ => (contDiff_radiusCoordinate c i).smul (hA i)

theorem contDiff_project (c : EuclideanFour) {r : ℝ} (hr : 0 < r) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => project c r A x i) :=
  (hA i).sub ((contDiff_correctionWeight c hr i).smul (contDiff_normalPotential c A hA))

theorem radialWeight_boundary (c : EuclideanFour) {r : ℝ} (hr : 0 < r)
    {x : EuclideanFour} (hx : x ∈ sphere c r) : radialWeight c r x = 1 / r ^ 2 := by
  have hn : ‖x - c‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hx
  rw [radialWeight, hn, mul_div_cancel_right₀ _ (pow_ne_zero 2 hr.ne')]
  norm_num

/-- The constructed operator has exactly zero normal contraction at every
point of the sphere, without any regularity assumption on its input. -/
theorem normalContraction_project (c : EuclideanFour) {r : ℝ} (hr : 0 < r)
    (A : MatrixConnection rank) {x : EuclideanFour} (hx : x ∈ sphere c r) :
    NormalBallCurrent.normalContraction c (project c r A) x = 0 := by
  have hn : ‖x - c‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hx
  have hs : (∑ i, radiusCoordinate c i x * correctionWeight c r i x) = 1 := by
    calc
      _ = radialWeight c r x * ∑ i, ((x - c) i) ^ 2 := by
        simp only [radiusCoordinate, correctionWeight, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = radialWeight c r x * ‖x - c‖ ^ 2 := by
        congr 1
        simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq (x - c)).symm
      _ = 1 := by rw [radialWeight_boundary c hr hx, hn]; field_simp
  simp only [NormalBallCurrent.normalContraction, project, smul_sub, smul_smul,
    Finset.sum_sub_distrib]
  change normalPotential c A x - (∑ i, (radiusCoordinate c i x * correctionWeight c r i x) •
    normalPotential c A x) = 0
  rw [← Finset.sum_smul, hs, one_smul, sub_self]

end
end YangMillsUniqueness.Geometry.NormalBallProjection
