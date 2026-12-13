import YangMillsUniqueness.Spatial.OpenBallRestriction
import YangMillsUniqueness.Spatial.OpenOneFormCurvature
import YangMillsUniqueness.Spatial.WeakConnectionSobolev

/-! Construct the actual ballwise H1 initial value and gradient data
from a completed open-domain weak one-form graph. Their value and
curvature are the literal restrictions of the original classes. -/

namespace YangMillsUniqueness.Spatial.OpenBallH1Source
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace WeakExterior
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]
  {c : Domain} {r : ℝ} (hBU : ball c r ⊆ U) (z : OneFormH1Space.Space (rank := rank) U)

def values : Values (rank := rank) c r :=
  fun i => OpenBallRestriction.map hBU 2 (WeakSobolevClosed.coefficientProjection U i (OneFormH1Space.value U z))

def gradients : Gradients (rank := rank) c r :=
  fun i => OpenBallRestriction.map hBU 2 (OneFormH1Space.row U i (OneFormH1Space.derivative U z))

theorem weak_gradients (i : Fin 4) : WeakGradient (ball c r) (values hBU z i) (gradients hBU z i) :=
  OpenBallRestriction.weakGradient hBU _ _ (OneFormH1Space.weakGradient U z i)

theorem values_ae (i : Fin 4) : values hBU z i =ᵐ[domainMeasure (ball c r)] fun x => OneFormH1Space.value U z x i :=
  (OpenBallRestriction.map_ae hBU 2 _).trans
    (OpenBallRestriction.transfer_ae hBU (WeakSobolevClosed.coefficientProjection_ae U i (OneFormH1Space.value U z)))

theorem gradients_ae (i : Fin 4) : gradients hBU z i =ᵐ[domainMeasure (ball c r)] fun x => OneFormH1Space.derivative U z x i :=
  (OpenBallRestriction.map_ae hBU 2 _).trans
    (OpenBallRestriction.transfer_ae hBU (C2ChartOneForm.row_ae (domainMeasure U) i (OneFormH1Space.derivative U z)))

theorem value_two : WeakConnectionSobolev.valueTwo (values hBU z)=OpenBallRestriction.map hBU 2 (OneFormH1Space.value U z) := by
  apply Lp.ext
  filter_upwards [WeakConnectionSobolev.valueTwo_ae (values hBU z),
    OpenBallRestriction.map_ae hBU 2 (OneFormH1Space.value U z),ae_all_iff.mpr (values_ae hBU z)] with x ha hr hv
  rw [ha,hr]
  exact PiLp.ext hv

theorem curvature_eq (hr : 0 < r) (h4 : MemLp (OneFormH1Space.value U z) 4 (domainMeasure U)) :
    WeakConnectionSobolev.curvature c hr (values hBU z) (gradients hBU z) (weak_gradients hBU z)=
      OpenBallRestriction.map hBU 2 (OpenOneFormCurvature.curvature U z h4) := by
  apply weakCurvature_unique (OpenBallRestriction.map hBU 2 (OneFormH1Space.value U z))
  · rw [← value_two hBU z]
    exact WeakConnectionSobolev.weakCurvature c hr (values hBU z) (gradients hBU z) (weak_gradients hBU z)
  · exact OpenBallRestriction.weakCurvature hBU _ _ (OpenOneFormCurvature.weak_curvature U z h4)

theorem norm_curvature_le (hr : 0 < r) (h4 : MemLp (OneFormH1Space.value U z) 4 (domainMeasure U)) :
    ‖WeakConnectionSobolev.curvature c hr (values hBU z) (gradients hBU z) (weak_gradients hBU z)‖≤
      ‖OpenOneFormCurvature.curvature U z h4‖ := by
  rw [curvature_eq hBU z hr h4]
  exact OpenBallRestriction.norm_map_le hBU 2 _

end
end YangMillsUniqueness.Spatial.OpenBallH1Source
