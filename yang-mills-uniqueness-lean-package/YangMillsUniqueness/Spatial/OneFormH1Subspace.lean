import YangMillsUniqueness.Spatial.OpenWeakGradientSubspace
import YangMillsUniqueness.Spatial.OneFormH1Space

/-! The completed H1 one-forms with values in a matrix subspace form an
actual closed complete subspace. Their derivatives automatically stay in
that subspace by the weak gradient identity and uniqueness. -/

namespace YangMillsUniqueness.Spatial.OneFormH1Subspace
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment HilbertCurvature
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ} (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
  (L : Submodule ℝ (MatrixFiber rank))

def constraint : OneFormH1Space.Space (rank := rank) U →L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  (OpenWeakGradientSubspace.project U L).comp (OneFormH1Space.value U) - OneFormH1Space.value U

def space : Submodule ℝ (OneFormH1Space.Space (rank := rank) U) := LinearMap.ker (constraint U L).toLinearMap

theorem mem_space_iff (z : OneFormH1Space.Space (rank := rank) U) : z ∈ space U L ↔
    ∀ᵐ x ∂domainMeasure U, ∀ a, OneFormH1Space.value U z x a ∈ L := by
  change OpenWeakGradientSubspace.project U L (OneFormH1Space.value U z) - OneFormH1Space.value U z = 0 ↔ _
  rw [sub_eq_zero,OpenWeakGradientSubspace.project_eq_iff]

theorem isClosed : IsClosed (space U L : Set (OneFormH1Space.Space (rank := rank) U)) :=
  ContinuousLinearMap.isClosed_ker (constraint U L)

instance complete : CompleteSpace (space U L) := (isClosed U L).completeSpace_coe

theorem derivative_mem (hU : IsOpen U) (z : OneFormH1Space.Space (rank := rank) U)
    (hz : ∀ᵐ x ∂domainMeasure U, ∀ a, OneFormH1Space.value U z x a ∈ L) :
    ∀ᵐ x ∂domainMeasure U, ∀ a i, OneFormH1Space.derivative U z x a i ∈ L := by
  have hrow (a : Fin 4) : ∀ᵐ x ∂domainMeasure U, ∀ i, OneFormH1Space.derivative U z x a i ∈ L := by
    have hq : ∀ᵐ x ∂domainMeasure U, WeakSobolevClosed.coefficientProjection U a (OneFormH1Space.value U z) x ∈ L := by
      filter_upwards [WeakSobolevClosed.coefficientProjection_ae U a (OneFormH1Space.value U z),hz] with x hx hm
      rw [hx]
      exact hm a
    have hd := OpenWeakGradientSubspace.gradient_mem U L hU _ _ (OneFormH1Space.weakGradient U z a) hq
    have hr := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) a).coeFn_compLpL
      (OneFormH1Space.derivative U z)
    filter_upwards [hd,hr] with x hd hr
    change OneFormH1Space.row U a (OneFormH1Space.derivative U z) x = _ at hr
    rwa [hr] at hd
  exact ae_all_iff.mpr hrow

end
end YangMillsUniqueness.Spatial.OneFormH1Subspace
