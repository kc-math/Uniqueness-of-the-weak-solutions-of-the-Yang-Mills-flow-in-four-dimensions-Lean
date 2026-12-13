import YangMillsUniqueness.Geometry.RadialBoundaryDiffeomorphism
import Mathlib.Topology.Compactness.Compact

/-! Actual spatial derivatives of a smooth parameter family converge
uniformly to zero on a compact set when its zero-parameter slice is zero.
Both first and second spatial derivatives are derived from joint smoothness. -/

namespace YangMillsUniqueness.Spatial.CompactParameterDerivatives
noncomputable section
open Set Metric Filter WeakCoulombAlignment
open scoped ContDiff Topology
set_option maxHeartbeats 1600000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def derivative (F : ℝ → Domain → V) (r : ℝ) (y : Domain) : Domain →L[ℝ] V :=
  fderiv ℝ (F r) y

theorem derivative_smooth_at {F : ℝ → Domain → V} {r : ℝ} {y : Domain}
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F) (r,y)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (derivative F)) (r,y) := by
  have hs : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × Domain) × Domain => F z.1.1 z.2) ((r,y),y) :=
    hF.comp ((r,y),y) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact hs.fderiv contDiffAt_snd (by simp)

theorem derivative_zero {F : ℝ → Domain → V} (h0 : ∀ y, F 0 y=0) (y : Domain) :
    derivative F 0 y=0 := by
  have he : F 0=fun _ => 0 := funext h0
  simp [derivative,he]

omit [NormedSpace ℝ V] in
theorem eventually_small {F : ℝ → Domain → V} {K : Set Domain} (hK : IsCompact K)
    (hF : ∀ y ∈ K, ContinuousAt (Function.uncurry F) (0,y))
    (h0 : ∀ y ∈ K, F 0 y=0) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ K, ‖F r y‖<ε := by
  apply hK.eventually_forall_of_forall_eventually
  intro y hy
  have he : ‖F 0 y‖<ε := by rw [h0 y hy,norm_zero]; exact hε
  exact (hF y hy).norm.eventually (gt_mem_nhds he)

theorem eventually_first_small {F : ℝ → Domain → V} {K : Set Domain} (hK : IsCompact K)
    (hF : ∀ y ∈ K, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F) (0,y))
    (h0 : ∀ y, F 0 y=0) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ K, ‖derivative F r y‖<ε :=
  eventually_small hK (fun y hy => (derivative_smooth_at (hF y hy)).continuousAt)
    (fun y _hy => derivative_zero h0 y) hε

theorem eventually_second_small {F : ℝ → Domain → V} {K : Set Domain} (hK : IsCompact K)
    (hF : ∀ y ∈ K, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F) (0,y))
    (h0 : ∀ y, F 0 y=0) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ K, ‖derivative (derivative F) r y‖<ε :=
  eventually_first_small hK (fun y hy => derivative_smooth_at (hF y hy))
    (derivative_zero h0) hε

end
end YangMillsUniqueness.Spatial.CompactParameterDerivatives
