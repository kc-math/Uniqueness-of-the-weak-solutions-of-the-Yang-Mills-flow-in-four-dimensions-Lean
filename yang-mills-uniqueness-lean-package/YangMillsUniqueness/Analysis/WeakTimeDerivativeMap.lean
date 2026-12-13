import YangMillsUniqueness.Model.WeakSolution
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Literal weak time derivatives under a bounded linear map

Testing against the actual Hilbert adjoint proves the mapped weak
derivative. Interval L2 velocities are mapped as genuine Lp classes,
with their literal representatives and operator-norm estimate.
-/

namespace YangMillsUniqueness.WeakTimeDerivativeMap
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K]

theorem map [CompleteSpace H] [CompleteSpace K] (L : H →L[ℝ] K) {A v : ℝ → H} {T : ℝ}
    (hweak : Model.HasWeakTimeDerivative A v T) :
    Model.HasWeakTimeDerivative (fun t => L (A t)) (fun t => L (v t)) T := by
  intro w η hη
  simpa only [ContinuousLinearMap.adjoint_inner_right] using hweak (L.adjoint w) η hη

theorem continuousOn_map (L : H →L[ℝ] K) {A : ℝ → H} {T : ℝ}
    (hA : ContinuousOn A (Icc 0 T)) : ContinuousOn (fun t => L (A t)) (Icc 0 T) :=
  L.continuous.comp_continuousOn hA

theorem memLp_map (L : H →L[ℝ] K) {v : ℝ → H} {T : ℝ}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    MemLp (fun t => L (v t)) 2 (volume.restrict (Icc 0 T)) :=
  hv.continuousLinearMap_comp L

def velocity (L : H →L[ℝ] K) {v : ℝ → H} {T : ℝ}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) : Lp K 2 (volume.restrict (Icc 0 T)) :=
  (memLp_map L hv).toLp (fun t => L (v t))

theorem velocity_ae (L : H →L[ℝ] K) {v : ℝ → H} {T : ℝ}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    velocity L hv =ᵐ[volume.restrict (Icc 0 T)] fun t => L (v t) :=
  (memLp_map L hv).coeFn_toLp

theorem velocity_eq_compLp (L : H →L[ℝ] K) {v : ℝ → H} {T : ℝ}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    velocity L hv=L.compLpL 2 (volume.restrict (Icc 0 T)) (hv.toLp v) := by
  apply Lp.ext
  filter_upwards [velocity_ae L hv,L.coeFn_compLpL (hv.toLp v),hv.coeFn_toLp] with t hm hL hv
  rw [hm,hL,hv]

theorem norm_velocity_le (L : H →L[ℝ] K) {v : ℝ → H} {T : ℝ}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    ‖velocity L hv‖≤‖L‖*‖hv.toLp v‖ := by
  rw [velocity_eq_compLp]
  exact L.norm_compLp_le (hv.toLp v)

theorem initial_map (L : H →L[ℝ] K) {A : ℝ → H} {A₀ : H} (hA₀ : A 0=A₀) :
    (fun t => L (A t)) 0=L A₀ := congrArg L hA₀

end
end YangMillsUniqueness.WeakTimeDerivativeMap
