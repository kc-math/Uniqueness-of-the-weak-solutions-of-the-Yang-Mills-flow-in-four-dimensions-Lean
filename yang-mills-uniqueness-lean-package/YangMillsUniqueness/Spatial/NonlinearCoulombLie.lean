import YangMillsUniqueness.Spatial.WeakDivergenceSubspace
import YangMillsUniqueness.Spatial.NonlinearCoulombNeumann
import YangMillsUniqueness.Spatial.ThirdSobolevLieExponential

/-!
# The genuine nonlinear Coulomb expression remains Lie valued

The actual group exponential and its actual logarithmic derivative
identify the same transformed connection as Lie valued almost everywhere.
Projected weak-divergence uniqueness then proves membership of the
actual L3 constraint, without assuming Lie membership of any Hessian or
of the divergence source. No elliptic inverse or local openness is used.
-/

namespace YangMillsUniqueness.Spatial.NonlinearCoulombLie
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)

theorem gaugeFlux_mem (G : ClosedMatrixGroup rank) (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (u : NonlinearCoulombGeometric.Strong rank r)
    (hu : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), value (ball (0 : Domain) r) u x ∈ G.lie) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
      NonlinearCoulombWeakConstraint.gaugeFlux hr a u x i ∈ G.lie := by
  filter_upwards [NonlinearCoulombWeakConstraint.gaugeFlux_ae hr a u,
    ThirdSobolevLieExponential.exponential_neg_mem 0 hr G u hu,
    ThirdSobolevLieExponential.exponential_neg_transpose 0 hr G u hu,
    ThirdSobolevLieExponential.logarithmicDerivative_mem_lie 0 hr G u hu,ha]
    with x hf hT hTS hD hA
  intro i
  rw [hf i]
  apply G.lie.add_mem
  · have h := G.conjugate_mem hT (hA i)
    change value (ball (0 : Domain) r) (ThirdSobolevAlgebra.exponential 0 hr (-u)) x*a x i*
      MatrixFiber.transpose (value (ball (0 : Domain) r) (ThirdSobolevAlgebra.exponential 0 hr (-u)) x) ∈ G.lie at h
    have hST : MatrixFiber.transpose (value (ball (0 : Domain) r) (ThirdSobolevAlgebra.exponential 0 hr (-u)) x) =
        value (ball (0 : Domain) r) (ThirdSobolevAlgebra.exponential 0 hr u) x := by
      rw [hTS,MatrixFiber.transpose_transpose]
    rw [hST] at h
    exact h
  · rw [hTS]
    exact hD i

theorem constraint_mem_of_normal (G : ClosedMatrixGroup rank)
    (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (u : NonlinearCoulombGeometric.Strong rank r)
    (hu : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), value (ball (0 : Domain) r) u x ∈ G.lie)
    (hS : ThirdNeumannOperator.normal hr (ThirdSobolevAlgebra.exponential 0 hr u) = 0) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), NonlinearCoulombMap.constraint 0 hr a u x ∈ G.lie := by
  let f := FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r))
    (NonlinearCoulombMap.constraint 0 hr a u)
  have hd : WeakDivergence.HasDivergence (ball (0 : Domain) r)
      (NonlinearCoulombWeakConstraint.gaugeFlux hr a u) f :=
    WeakDivergence.congr_ae (NonlinearCoulombWeakConstraint.hasDivergence_of_normal hr a ha u hS)
      (EventuallyEq.refl _ _) (FiniteMeasureThree.lower_ae _ _).symm
  have hm := WeakDivergenceSubspace.source_mem isOpen_ball G.lie
    (NonlinearCoulombWeakConstraint.gaugeFlux hr a u) f hd (gaugeFlux_mem hr G a haLie u hu)
  filter_upwards [hm,FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r))
    (NonlinearCoulombMap.constraint 0 hr a u)] with x hx he
  change f x ∈ G.lie at hx
  rw [he] at hx
  exact hx

theorem constraint_mem (G : ClosedMatrixGroup rank) (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (u : ThirdNeumannOperator.Space rank hr)
    (hu : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), value (ball (0 : Domain) r) u.val x ∈ G.lie) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), (NonlinearCoulombNeumann.constraint hr a ha u).val x ∈ G.lie :=
  constraint_mem_of_normal hr G a ha haLie u.val hu
    (ThirdSobolevNormalAlgebra.normal_exponential_neumann hr u)

end
end YangMillsUniqueness.Spatial.NonlinearCoulombLie
