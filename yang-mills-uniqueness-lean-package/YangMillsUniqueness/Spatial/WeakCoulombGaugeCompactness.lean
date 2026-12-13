import YangMillsUniqueness.Spatial.WeakConnectionGaugeLimit
import YangMillsUniqueness.Spatial.WeakCoulombClosed

/-!
# Constructing a limiting weak Coulomb connection along a strong gauge limit

The transformed connections are only bounded in L2. Actual Hilbert weak
compactness constructs their limit and the same filter. The weak normal
Coulomb condition and literal spatial gauge equation both pass to it.
On open domains, an already constructed weak derivative of the same
gauge is retained by uniqueness; no replacement gradient is needed.
-/

namespace YangMillsUniqueness.Spatial.WeakCoulombGaugeCompactness

noncomputable section
open MeasureTheory Geometry Filter Set WeakCoulombAlignment
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ} {ι : Type*} (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem exists_weak_coulomb_limit {l : Filter ι} [NeBot l]
    {S : ι → Lp (MatrixFiber rank) 2 (domainMeasure U)} {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure U)}
    {A a : ι → Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    {A₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U)} {C M : ℝ}
    (horth : ∀ n, ∀ᵐ x ∂domainMeasure U, S n x*MatrixFiber.transpose (S n x) = 1)
    (hgrad : ∀ᶠ n in l, WeakGradient U (S n)
      (fun x => GaugeGradientBound.firstOrder (S n x) (A n x) (a n x)))
    (hC : ∀ᶠ n in l, WeakNormalCoulomb U (a n))
    (hS : Tendsto S l (𝓝 S₀))
    (hA : ∀ᶠ n in l, ‖A n‖ ≤ C) (ha : ∀ᶠ n in l, ‖a n‖ ≤ M)
    (hwA : ∀ Z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      Tendsto (fun n => inner ℝ (A n) Z) l (𝓝 (inner ℝ A₀ Z))) :
    (∀ᵐ x ∂domainMeasure U, S₀ x*MatrixFiber.transpose (S₀ x) = 1) ∧
      ∃ a₀ D₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U),
        WeakGradient U S₀ D₀ ∧
        (D₀ =ᵐ[domainMeasure U] fun x => GaugeGradientBound.firstOrder (S₀ x) (A₀ x) (a₀ x)) ∧
        WeakNormalCoulomb U a₀ ∧ ‖a₀‖ ≤ M ∧ ‖D₀‖ ≤ ‖a₀‖+‖A₀‖ ∧
        ∃ f : Filter ι, f.NeBot ∧ f ≤ l ∧
          (∀ Z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
            Tendsto (fun n => inner ℝ (a n) Z) f (𝓝 (inner ℝ a₀ Z))) ∧
          ∀ Z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
            Tendsto (fun n => inner ℝ
              (GaugeGradientBound.gradientLp (Lp.aestronglyMeasurable (S n)) (horth n) (A n) (a n)) Z)
              f (𝓝 (inner ℝ D₀ Z)) := by
  obtain ⟨a₀, ha₀, hC₀, f, hf, hle, hw⟩ := WeakCoulombClosed.exists_bounded_weak_limit U hC ha
  letI : NeBot f := hf
  obtain ⟨horth₀, D₀, hd, he, hb, hwd⟩ :=
    WeakConnectionGaugeLimit.exists_gradient_of_weak_connections U horth (hgrad.filter_mono hle)
      (hS.mono_left hle) (hA.filter_mono hle) (ha.filter_mono hle) (fun Z => (hwA Z).mono_left hle) hw
  exact ⟨horth₀, a₀, D₀, hd, he, hC₀, ha₀, hb, f, hf, hle, hw, hwd⟩

theorem exists_weak_coulomb_with_same_gradient (hU : IsOpen U)
    {l : Filter ι} [NeBot l]
    {S : ι → Lp (MatrixFiber rank) 2 (domainMeasure U)} {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure U)}
    {A a : ι → Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    {A₀ D₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U)} {C M : ℝ}
    (horth : ∀ n, ∀ᵐ x ∂domainMeasure U, S n x*MatrixFiber.transpose (S n x) = 1)
    (hgrad : ∀ᶠ n in l, WeakGradient U (S n)
      (fun x => GaugeGradientBound.firstOrder (S n x) (A n x) (a n x)))
    (hC : ∀ᶠ n in l, WeakNormalCoulomb U (a n))
    (hS : Tendsto S l (𝓝 S₀)) (hD₀ : WeakGradient U S₀ D₀)
    (hA : ∀ᶠ n in l, ‖A n‖ ≤ C) (ha : ∀ᶠ n in l, ‖a n‖ ≤ M)
    (hwA : ∀ Z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      Tendsto (fun n => inner ℝ (A n) Z) l (𝓝 (inner ℝ A₀ Z))) :
    (∀ᵐ x ∂domainMeasure U, S₀ x*MatrixFiber.transpose (S₀ x) = 1) ∧
      ∃ a₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U),
        (D₀ =ᵐ[domainMeasure U] fun x => GaugeGradientBound.firstOrder (S₀ x) (A₀ x) (a₀ x)) ∧
        WeakNormalCoulomb U a₀ ∧ ‖a₀‖ ≤ M ∧
        ∃ f : Filter ι, f.NeBot ∧ f ≤ l ∧
          ∀ Z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
            Tendsto (fun n => inner ℝ (a n) Z) f (𝓝 (inner ℝ a₀ Z)) := by
  obtain ⟨horth₀, a₀, E, hE, he, hC₀, ha₀, _hb, f, hf, hle, hw, _hwd⟩ :=
    exists_weak_coulomb_limit U horth hgrad hC hS hA ha hwA
  have hDE : D₀ = E := LocalWeakGradientUniqueness.weakGradient_unique hU S₀ D₀ E hD₀ hE
  rw [← hDE] at he
  exact ⟨horth₀, a₀, he, hC₀, ha₀, f, hf, hle, hw⟩

end
end YangMillsUniqueness.Spatial.WeakCoulombGaugeCompactness
