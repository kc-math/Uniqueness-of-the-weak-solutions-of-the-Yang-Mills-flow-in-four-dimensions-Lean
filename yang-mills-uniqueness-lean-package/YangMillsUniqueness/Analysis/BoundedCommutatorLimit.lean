import YangMillsUniqueness.Analysis.BoundedMultiplierLimit

/-! Bounded weak-test values converging in measure give strong L2
commutators with a fixed L2 connection coefficient. No spatial derivative
of that coefficient or strong L-infinity convergence of the tests is used. -/

namespace YangMillsUniqueness.BoundedCommutatorLimit
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
set_option maxHeartbeats 1600000
variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedRing E]

theorem tendsto_commutator_of_inMeasure {a : X → E} (ha : MemLp a 2 μ)
    {s : ℕ → X → E} {s₀ : X → E} {C : ℝ}
    (hs : ∀ n, AEStronglyMeasurable (s n) μ) (hs₀ : AEStronglyMeasurable s₀ μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖s n x‖≤C) (hb₀ : ∀ᵐ x ∂μ, ‖s₀ x‖≤C)
    (hlim : TendstoInMeasure μ s atTop s₀) :
    Tendsto (fun n => eLpNorm
      (fun x => (a x*s n x-s n x*a x)-(a x*s₀ x-s₀ x*a x)) 2 μ) atTop (𝓝 0) := by
  let M : ℝ := max C ‖(1 : E)‖
  have hM : 0≤M := (norm_nonneg (1 : E)).trans (le_max_right _ _)
  have hsb (n : ℕ) : ∀ᵐ x ∂μ, ‖s n x‖≤M := (hb n).mono (fun _ h => h.trans (le_max_left _ _))
  have hs₀b : ∀ᵐ x ∂μ, ‖s₀ x‖≤M := hb₀.mono (fun _ h => h.trans (le_max_left _ _))
  have hone : ∀ᵐ _x : X ∂μ, ‖(1 : E)‖≤M := Eventually.of_forall (fun _ => le_max_right _ _)
  have hc : TendstoInMeasure μ (fun _n : ℕ => fun _x : X => (1 : E)) atTop (fun _ => 1) := by
    intro ε hε
    simp only [edist_self,not_le_of_gt hε,Set.ofPred_false,measure_empty]
    exact tendsto_const_nhds
  have hr : Tendsto (fun n => eLpNorm (fun x => a x*s n x-a x*s₀ x) 2 μ) atTop (𝓝 0) := by
    simpa only [one_mul] using
      BoundedMultiplierLimit.tendsto_l2_sandwich_fixed_of_inMeasure
        (q := fun _n : ℕ => fun _x : X => (1 : E)) (r := s) (q₀ := fun _ => 1) (r₀ := s₀)
        hM (fun _ => aestronglyMeasurable_const) hs aestronglyMeasurable_const hs₀ ha
        (fun _ => hone) hsb hone hs₀b hc hlim
  have hl : Tendsto (fun n => eLpNorm (fun x => s n x*a x-s₀ x*a x) 2 μ) atTop (𝓝 0) := by
    simpa only [mul_one] using
      BoundedMultiplierLimit.tendsto_l2_sandwich_fixed_of_inMeasure
        (q := s) (r := fun _n : ℕ => fun _x : X => (1 : E)) (q₀ := s₀) (r₀ := fun _ => 1)
        hM hs (fun _ => aestronglyMeasurable_const) hs₀ aestronglyMeasurable_const ha
        hsb (fun _ => hone) hs₀b hone hlim hc
  have hsum := hr.add hl
  simp only [add_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
  intro n
  dsimp only
  have heq : (fun x => (a x*s n x-s n x*a x)-(a x*s₀ x-s₀ x*a x))=
      (fun x => a x*s n x-a x*s₀ x)-(fun x => s n x*a x-s₀ x*a x) := by
    funext x
    simp only [Pi.sub_apply]
    abel
  rw [heq]
  exact eLpNorm_sub_le (by norm_num)

end
end YangMillsUniqueness.BoundedCommutatorLimit
