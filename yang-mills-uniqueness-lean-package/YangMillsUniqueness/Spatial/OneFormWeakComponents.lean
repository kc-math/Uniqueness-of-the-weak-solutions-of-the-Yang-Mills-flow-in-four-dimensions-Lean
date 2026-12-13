import YangMillsUniqueness.Spatial.OneFormH1Space
import YangMillsUniqueness.Spatial.C2ChartOneForm

/-!
# Literal components of the completed weak one-form graph

Projection of an L2 class and evaluation of its representative agree
almost everywhere. This identifies the graph's component identities
with the literal value and derivative arrays, without choosing new data.
-/

namespace YangMillsUniqueness.Spatial.OneFormWeakComponents
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment HilbertCurvature
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (U : Set Domain)

theorem weakGradient_iff (A : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (D : Lp (TensorFiber rank) 2 (domainMeasure U)) (a : Fin 4) :
    WeakGradient U (WeakSobolevClosed.coefficientProjection U a A) (OneFormH1Space.row U a D) ↔
      WeakGradient U (fun x => A x a) (fun x => D x a) := by
  have hA := WeakSobolevClosed.coefficientProjection_ae U a A
  have hD := C2ChartOneForm.row_ae (domainMeasure U) a D
  exact ⟨fun h => SmoothWeakGradient.weakGradient_congr h hA hD,
    fun h => SmoothWeakGradient.weakGradient_congr h hA.symm hD.symm⟩

variable [IsFiniteMeasure (domainMeasure U)]

theorem weakGradient (z : OneFormH1Space.Space (rank := rank) U) (a : Fin 4) :
    WeakGradient U (fun x => OneFormH1Space.value U z x a)
      (fun x => OneFormH1Space.derivative U z x a) :=
  (weakGradient_iff U _ _ a).mp (OneFormH1Space.weakGradient U z a)

end
end YangMillsUniqueness.Spatial.OneFormWeakComponents
