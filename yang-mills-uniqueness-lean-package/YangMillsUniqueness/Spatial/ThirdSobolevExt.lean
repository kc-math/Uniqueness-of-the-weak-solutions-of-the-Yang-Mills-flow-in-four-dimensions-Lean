import YangMillsUniqueness.Spatial.ThirdSobolevGraph
import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness

/-!
# Genuine W2,3 fields are determined by their values

Faithful finite-volume lowering and actual distributional uniqueness
identify both derivative levels. Constant matrix fields also belong to
the same graph with literal zero gradient and Hessian.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevExt
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment ThirdSobolevGraph
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
variable {rank : ℕ} (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]

theorem lower_weak (q : Value (rank := rank) U) (D : Gradient (rank := rank) U)
    (hw : WeakGradient U q D) :
    WeakGradient U (FiniteMeasureThree.lower (domainMeasure U) q)
      (FiniteMeasureThree.lower (domainMeasure U) D) :=
  SmoothWeakGradient.weakGradient_congr hw (FiniteMeasureThree.lower_ae _ _).symm
    (FiniteMeasureThree.lower_ae _ _).symm

theorem value_injective (hU : IsOpen U) : Function.Injective (value (rank := rank) U) := by
  intro z w he
  have hz := lower_weak U _ _ (weak_gradient U z)
  have hw := lower_weak U _ _ (weak_gradient U w)
  rw [← he] at hw
  have hD : gradient U z = gradient U w :=
    FiniteMeasureThree.lower_injective (domainMeasure U)
      (LocalWeakGradientUniqueness.weakGradient_unique hU _ _ _ hz hw)
  have hrows (i : Fin 4) : row U i (hessian U z) = row U i (hessian U w) := by
    have hz := lower_weak U _ _ (weak_hessian_component U z i)
    have hw := lower_weak U _ _ (weak_hessian_component U w i)
    rw [← hD] at hw
    exact FiniteMeasureThree.lower_injective (domainMeasure U)
      (LocalWeakGradientUniqueness.weakGradient_unique hU _ _ _ hz hw)
  have hH : hessian U z = hessian U w := by
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr (fun i => Lp.ext_iff.mp (hrows i)),
      ae_all_iff.mpr (fun i => row_ae U i (hessian U z)),
      ae_all_iff.mpr (fun i => row_ae U i (hessian U w))] with x hh hz hw
    exact PiLp.ext fun i => (hz i).symm.trans ((hh i).trans (hw i))
  apply Subtype.ext
  exact Prod.ext he (Prod.ext hD hH)

theorem weak_constant (v : MatrixFiber rank) :
    WeakGradient U (Lp.const 3 (domainMeasure U) v)
      (0 : Gradient (rank := rank) U) := by
  apply SmoothWeakGradient.weakGradient_congr
    (SmoothWeakGradient.weakGradient_coordinateGradient (f := fun _ : Domain => v) contDiff_const U)
    (Lp.coeFn_const (p := (3 : ℝ≥0∞)) (μ := domainMeasure U) (c := v)).symm
  filter_upwards [Lp.coeFn_zero (E := CoefficientFiber rank) (p := (3 : ℝ≥0∞))
    (μ := domainMeasure U)] with x hx
  rw [hx]
  ext i
  simp [SmoothWeakGradient.coordinateGradient_apply]

def constant (v : MatrixFiber rank) : Space (rank := rank) U :=
  ofWeakHessian U (Lp.const 3 (domainMeasure U) v) 0 0 (weak_constant U v) (by
    intro i
    have hz : WeakGradient U (fun _ : Domain => (0 : MatrixFiber rank))
        (fun _ : Domain => (0 : CoefficientFiber rank)) := by
      have hc : BallPoincare.coordinateGradient (fun _ : Domain => (0 : MatrixFiber rank)) =
          (fun _ : Domain => (0 : CoefficientFiber rank)) := by
        funext x
        ext j
        simp [SmoothWeakGradient.coordinateGradient_apply]
      simpa only [hc] using SmoothWeakGradient.weakGradient_coordinateGradient
        (f := fun _ : Domain => (0 : MatrixFiber rank)) contDiff_const U
    apply SmoothWeakGradient.weakGradient_congr hz
    · filter_upwards [Lp.coeFn_zero (E := CoefficientFiber rank) (p := (3 : ℝ≥0∞))
        (μ := domainMeasure U)] with x hx
      rw [hx]
      rfl
    · rw [map_zero]
      exact (Lp.coeFn_zero _ _ _).symm)

@[simp] theorem value_constant (v : MatrixFiber rank) :
    value U (constant U v) = Lp.const 3 (domainMeasure U) v := rfl
@[simp] theorem gradient_constant (v : MatrixFiber rank) : gradient U (constant U v) = 0 := rfl
@[simp] theorem hessian_constant (v : MatrixFiber rank) : hessian U (constant U v) = 0 := rfl

theorem constant_ae (v : MatrixFiber rank) : value U (constant U v) =ᵐ[domainMeasure U] fun _ => v :=
  Lp.coeFn_const _ _ _

end
end YangMillsUniqueness.Spatial.ThirdSobolevExt
