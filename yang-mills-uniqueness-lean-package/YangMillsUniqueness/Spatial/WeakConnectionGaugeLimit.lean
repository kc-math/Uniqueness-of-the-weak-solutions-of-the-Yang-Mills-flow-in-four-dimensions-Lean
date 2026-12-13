import YangMillsUniqueness.Spatial.OrthogonalFirstOrderLimit
import YangMillsUniqueness.Spatial.WeakGradientLimit
import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness

/-!
# Spatial gauge equations with only weak connection convergence

The gauge converges strongly in L2; both connection coefficient fields
may converge only weakly, with their actual uniform L2 bounds. The
constructed adjoint tests pass the first-order field to the same weak
limit, and actual distributional gradient closedness gives the limiting
gauge equation. No strong connection or product-limit premise is used.
-/

namespace YangMillsUniqueness.Spatial.WeakConnectionGaugeLimit

noncomputable section
open MeasureTheory Geometry Filter Set
open WeakCoulombAlignment
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ} {ι : Type*} (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem exists_gradient_of_weak_connections {l : Filter ι} [NeBot l]
    {S : ι → Lp (MatrixFiber rank) 2 (domainMeasure U)} {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure U)}
    {A a : ι → Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    {A₀ a₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U)} {C D : ℝ}
    (horth : ∀ n, ∀ᵐ x ∂domainMeasure U, S n x*MatrixFiber.transpose (S n x) = 1)
    (hgrad : ∀ᶠ n in l, WeakGradient U (S n)
      (fun x => GaugeGradientBound.firstOrder (S n x) (A n x) (a n x)))
    (hS : Tendsto S l (𝓝 S₀))
    (hA : ∀ᶠ n in l, ‖A n‖ ≤ C) (ha : ∀ᶠ n in l, ‖a n‖ ≤ D)
    (hwA : ∀ Z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      Tendsto (fun n => inner ℝ (A n) Z) l (𝓝 (inner ℝ A₀ Z)))
    (hwa : ∀ Z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      Tendsto (fun n => inner ℝ (a n) Z) l (𝓝 (inner ℝ a₀ Z))) :
    (∀ᵐ x ∂domainMeasure U, S₀ x*MatrixFiber.transpose (S₀ x) = 1) ∧
      ∃ D₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U),
        WeakGradient U S₀ D₀ ∧
        (D₀ =ᵐ[domainMeasure U] fun x => GaugeGradientBound.firstOrder (S₀ x) (A₀ x) (a₀ x)) ∧
        ‖D₀‖ ≤ ‖a₀‖+‖A₀‖ ∧
        ∀ Z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
          Tendsto (fun n => inner ℝ
            (GaugeGradientBound.gradientLp (Lp.aestronglyMeasurable (S n)) (horth n) (A n) (a n)) Z)
            l (𝓝 (inner ℝ D₀ Z)) := by
  have hclosed : IsClosed {Q : MatrixFiber rank | Q*MatrixFiber.transpose Q = 1} :=
    isClosed_eq (continuous_id.mul MatrixFiber.transposeL.continuous) continuous_const
  have horth₀ : ∀ᵐ x ∂domainMeasure U, S₀ x*MatrixFiber.transpose (S₀ x) = 1 :=
    (ClosedTargetLimit.isClosed_ae_mem hclosed).mem_of_tendsto hS (Eventually.of_forall horth)
  let Q : ι → OrthogonalCoefficientAction.Value (rank := rank) (μ := domainMeasure U) := fun n => ⟨S n, horth n⟩
  let Q₀ : OrthogonalCoefficientAction.Value (rank := rank) (μ := domainMeasure U) := ⟨S₀, horth₀⟩
  have hQ : Tendsto Q l (𝓝 Q₀) := tendsto_subtype_rng.mpr hS
  have hD := OrthogonalFirstOrderLimit.weak_firstOrder hQ hA ha hwA hwa
  have hgrad' : ∀ᶠ n in l, WeakGradient U (S n) (OrthogonalFirstOrderLimit.firstOrder (Q n) (A n) (a n)) := by
    filter_upwards [hgrad] with n hn
    exact SmoothWeakGradient.weakGradient_congr hn (EventuallyEq.refl _ _)
      (OrthogonalFirstOrderLimit.firstOrder_ae (Q n) (A n) (a n)).symm
  refine ⟨horth₀, OrthogonalFirstOrderLimit.firstOrder Q₀ A₀ a₀,
    WeakGradientLimit.weakGradient_of_strong_weak U hgrad' hS hD,
    OrthogonalFirstOrderLimit.firstOrder_ae Q₀ A₀ a₀,
    OrthogonalFirstOrderLimit.norm_firstOrder_le Q₀ A₀ a₀, ?_⟩
  intro Z
  apply (hD Z).congr'
  apply Eventually.of_forall
  intro n
  exact congrArg (fun B : Lp (CoefficientFiber rank) 2 (domainMeasure U) => inner ℝ B Z)
    (OrthogonalFirstOrderLimit.firstOrder_eq_gradientLp (Q n) (A n) (a n))

theorem weakGauge_of_weak_connections {l : Filter ι} [NeBot l]
    {S : ι → Lp (MatrixFiber rank) 2 (domainMeasure U)} {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure U)}
    {A a : ι → Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    {A₀ a₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U)} {C D : ℝ}
    (horth : ∀ n, ∀ᵐ x ∂domainMeasure U, S n x*MatrixFiber.transpose (S n x) = 1)
    (hgrad : ∀ᶠ n in l, WeakGradient U (S n)
      (fun x => GaugeGradientBound.firstOrder (S n x) (A n x) (a n x)))
    (hS : Tendsto S l (𝓝 S₀))
    (hA : ∀ᶠ n in l, ‖A n‖ ≤ C) (ha : ∀ᶠ n in l, ‖a n‖ ≤ D)
    (hwA : ∀ Z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      Tendsto (fun n => inner ℝ (A n) Z) l (𝓝 (inner ℝ A₀ Z)))
    (hwa : ∀ Z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      Tendsto (fun n => inner ℝ (a n) Z) l (𝓝 (inner ℝ a₀ Z))) :
    (∀ᵐ x ∂domainMeasure U, S₀ x*MatrixFiber.transpose (S₀ x) = 1) ∧
      WeakGradient U S₀ (fun x => GaugeGradientBound.firstOrder (S₀ x) (A₀ x) (a₀ x)) := by
  obtain ⟨horth₀, D₀, hd, he, _⟩ := exists_gradient_of_weak_connections U horth hgrad hS hA ha hwA hwa
  exact ⟨horth₀, SmoothWeakGradient.weakGradient_congr hd (EventuallyEq.refl _ _) he⟩

end
end YangMillsUniqueness.Spatial.WeakConnectionGaugeLimit
