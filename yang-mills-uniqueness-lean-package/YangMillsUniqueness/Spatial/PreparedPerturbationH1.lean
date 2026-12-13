import YangMillsUniqueness.Spatial.PreparedNeumannPath
import YangMillsUniqueness.Spatial.BoundedGaugePerturbationH1

/-!
# H1 derivatives of the actual prepared-path chart perturbation

The bounded graph difference is identified with the literal difference
of the prepared physical coefficients. Through the existing rough gauge,
its actual L4 chart coefficient therefore has constructed L2 weak
gradients. The original coefficient is not assumed to have H1 regularity.
-/

namespace YangMillsUniqueness.Spatial.PreparedPerturbationH1
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def difference (r : ℝ) (A : P → MatrixConnection rank) (t₀ t : P) : MatrixConnection rank :=
  BoundaryGaugePreparation.prepared r (A t)-BoundaryGaugePreparation.prepared r (A t₀)

theorem difference_smooth (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => A z.1 z.2 i))
    (t₀ t : P) (i : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x => difference r A t₀ t x i) :=
  (BoundaryGaugePreparation.prepared_contDiff (A t) (PreparedNeumannPath.smooth_at_parameter A hA t) i).sub
    (BoundaryGaugePreparation.prepared_contDiff (A t₀) (PreparedNeumannPath.smooth_at_parameter A hA t₀) i)

theorem data_coefficient_ae (G : ClosedMatrixGroup rank) (hr : 0 < r) (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => A z.1 z.2 i))
    (hLie : ∀ t x i, A t x i ∈ G.lie) (t : P) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
      BoundedNeumannPerturbationGraph.coefficient hr (PreparedNeumannPath.data G hr A hA hLie t).val x i =
        BoundaryGaugePreparation.prepared r (A t) x i := by
  have hc := SmoothBoundedNeumannData.coefficient_ae (r := r) (BoundaryGaugePreparation.prepared r (A t))
    (fun i => (BoundaryGaugePreparation.prepared_contDiff (A t)
      (PreparedNeumannPath.smooth_at_parameter A hA t) i).of_le (by simp))
  filter_upwards [hc] with x hx
  intro i
  exact congrArg (fun D : CoefficientFiber rank => D i) hx

theorem variation_coefficient_ae (G : ClosedMatrixGroup rank) (hr : 0 < r) (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => A z.1 z.2 i))
    (hLie : ∀ t x i, A t x i ∈ G.lie) (t₀ t : P) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
      BoundedNeumannPerturbationGraph.coefficient hr (PreparedNeumannPath.variation G hr A hA hLie t₀ t).val x i =
        difference r A t₀ t x i := by
  have he : BoundedNeumannPerturbationGraph.coefficient hr
      (PreparedNeumannPath.variation G hr A hA hLie t₀ t).val =
      BoundedNeumannPerturbationGraph.coefficient hr (PreparedNeumannPath.data G hr A hA hLie t).val -
      BoundedNeumannPerturbationGraph.coefficient hr (PreparedNeumannPath.data G hr A hA hLie t₀).val :=
    rfl
  rw [he]
  filter_upwards [Lp.coeFn_sub
      (BoundedNeumannPerturbationGraph.coefficient hr (PreparedNeumannPath.data G hr A hA hLie t).val)
      (BoundedNeumannPerturbationGraph.coefficient hr (PreparedNeumannPath.data G hr A hA hLie t₀).val),
    data_coefficient_ae G hr A hA hLie t,data_coefficient_ae G hr A hA hLie t₀] with x hs ht ht₀
  intro i
  exact (congrArg (fun D : CoefficientFiber rank => D i) hs).trans (congrArg₂ (· - ·) (ht i) (ht₀ i))

theorem coefficientFour_eq_ofNode (G : ClosedMatrixGroup rank) (hr : 0 < r)
    (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => A z.1 z.2 i))
    (hLie : ∀ t x i, A t x i ∈ G.lie) (t₀ t : P)
    (node : DiscreteRelativeGenerator.Node G (0 : Domain) r)
    (physicalFour : NeumannPerturbationGraph.Coefficient rank r)
    (hphysical : physicalFour =ᵐ[domainMeasure (ball (0 : Domain) r)] node.physical) :
    BoundedGaugePerturbationH1.coefficientFour 0 hr (BoundedCriticalGaugeField.ofNode node physicalFour hphysical)
      (difference r A t₀ t) (fun i => (difference_smooth A hA t₀ t i).of_le (by simp)) =
      NeumannPerturbationGraph.lieCoefficient G hr (BoundedGaugeConjugationLie.ofNode G hr node physicalFour hphysical
        (PreparedNeumannPath.variation G hr A hA hLie t₀ t)) :=
  BoundedGaugePerturbationH1.coefficientFour_eq_ofNode hr G node physicalFour hphysical
    (difference r A t₀ t) _ (PreparedNeumannPath.variation G hr A hA hLie t₀ t)
    (variation_coefficient_ae G hr A hA hLie t₀ t)

theorem exists_weak_gradients_ofNode (G : ClosedMatrixGroup rank) (hr : 0 < r)
    (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => A z.1 z.2 i))
    (hLie : ∀ t x i, A t x i ∈ G.lie) (t₀ t : P)
    (node : DiscreteRelativeGenerator.Node G (0 : Domain) r)
    (physicalFour : NeumannPerturbationGraph.Coefficient rank r)
    (hphysical : physicalFour =ᵐ[domainMeasure (ball (0 : Domain) r)] node.physical) :
    ∃ D : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)),
      ∀ i : Fin 4, WeakGradient (ball (0 : Domain) r)
        (fun x => NeumannPerturbationGraph.lieCoefficient G hr
          (BoundedGaugeConjugationLie.ofNode G hr node physicalFour hphysical
            (PreparedNeumannPath.variation G hr A hA hLie t₀ t)) x i) (D i) := by
  refine ⟨BoundedGaugePerturbationH1.gradients 0 hr (BoundedCriticalGaugeField.ofNode node physicalFour hphysical)
    (difference r A t₀ t) (fun i => (difference_smooth A hA t₀ t i).of_le (by simp)),?_⟩
  intro i
  rw [← coefficientFour_eq_ofNode G hr A hA hLie t₀ t node physicalFour hphysical]
  exact BoundedGaugePerturbationH1.weak_gradients_coefficientFour 0 hr _ _ _ i

end
end YangMillsUniqueness.Spatial.PreparedPerturbationH1
