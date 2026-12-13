import YangMillsUniqueness.Spatial.OrthogonalConnectionTransform

/-!
# The canonical transformed connection is the weak Coulomb limit

An existing derivative of the strongly limiting gauge identifies every
constructed weak connection limit with the same explicit transformation
formula. Its Coulomb condition and norm bound therefore hold for that
canonical field, with a retained genuine weak-limit filter.
-/

namespace YangMillsUniqueness.Spatial.CanonicalCoulombLimit

noncomputable section
open MeasureTheory Geometry Filter Set WeakCoulombAlignment
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ} {ι : Type*} (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem is_coulomb_of_bounded_nodes (hU : IsOpen U) {l : Filter ι} [NeBot l]
    {S : ι → Lp (MatrixFiber rank) 2 (domainMeasure U)}
    (S₀ : OrthogonalCoefficientAction.Value (rank := rank) (μ := domainMeasure U))
    {A a : ι → Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    {A₀ D₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U)} {C M : ℝ}
    (horth : ∀ n, ∀ᵐ x ∂domainMeasure U, S n x*MatrixFiber.transpose (S n x) = 1)
    (hgrad : ∀ᶠ n in l, WeakGradient U (S n)
      (fun x => GaugeGradientBound.firstOrder (S n x) (A n x) (a n x)))
    (hC : ∀ᶠ n in l, WeakNormalCoulomb U (a n))
    (hS : Tendsto S l (𝓝 S₀.val)) (hD₀ : WeakGradient U S₀.val D₀)
    (hA : ∀ᶠ n in l, ‖A n‖ ≤ C) (ha : ∀ᶠ n in l, ‖a n‖ ≤ M)
    (hwA : ∀ Z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      Tendsto (fun n => inner ℝ (A n) Z) l (𝓝 (inner ℝ A₀ Z))) :
    WeakNormalCoulomb U (OrthogonalConnectionTransform.gauged S₀ A₀ D₀) ∧
      ‖OrthogonalConnectionTransform.gauged S₀ A₀ D₀‖ ≤ M ∧
      ∃ f : Filter ι, f.NeBot ∧ f ≤ l ∧
        ∀ Z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
          Tendsto (fun n => inner ℝ (a n) Z) f
            (𝓝 (inner ℝ (OrthogonalConnectionTransform.gauged S₀ A₀ D₀) Z)) := by
  obtain ⟨_horth₀, b, he, hCb, hb, f, hf, hle, hw⟩ :=
    WeakCoulombGaugeCompactness.exists_weak_coulomb_with_same_gradient U hU
      horth hgrad hC hS hD₀ hA ha hwA
  have hD : D₀ = OrthogonalFirstOrderLimit.firstOrder S₀ A₀ b :=
    Lp.ext (he.trans (OrthogonalFirstOrderLimit.firstOrder_ae S₀ A₀ b).symm)
  have hid : OrthogonalConnectionTransform.gauged S₀ A₀ D₀ = b := by
    rw [hD, OrthogonalConnectionTransform.gauged_firstOrder]
  rw [← hid] at hCb hb hw
  exact ⟨hCb, hb, f, hf, hle, hw⟩

end
end YangMillsUniqueness.Spatial.CanonicalCoulombLimit
