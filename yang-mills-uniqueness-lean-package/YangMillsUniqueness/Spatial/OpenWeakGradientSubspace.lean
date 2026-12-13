import YangMillsUniqueness.Spatial.SubspaceConnectionApproximation
import YangMillsUniqueness.Spatial.WeakGradientLinearCalculus

/-! A weak gradient on any open finite-volume domain preserves an actual
matrix subspace. Only the value is assumed subspace-valued. -/

namespace YangMillsUniqueness.Spatial.OpenWeakGradientSubspace
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment WeakNormalBallTrace
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
  (L : Submodule ℝ (MatrixFiber rank))

def project : Lp (CoefficientFiber rank) 2 (domainMeasure U) →L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  (mapCoefficientsCLM L.starProjection).compLpL 2 (domainMeasure U)

omit [IsFiniteMeasure (domainMeasure U)] in
theorem project_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    project U L A =ᵐ[domainMeasure U] fun x => mapCoefficients L.starProjection (A x) :=
  (mapCoefficientsCLM L.starProjection).coeFn_compLpL A

omit [IsFiniteMeasure (domainMeasure U)] in
theorem project_eq_iff (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    project U L A = A ↔ ∀ᵐ x ∂domainMeasure U, ∀ i, A x i ∈ L := by
  constructor
  · intro h
    filter_upwards [project_ae U L A] with x hx
    rw [h] at hx
    intro i
    have hi := congrArg (fun v : CoefficientFiber rank => v i) hx
    exact L.starProjection_eq_self_iff.mp hi.symm
  · intro h
    apply Lp.ext
    filter_upwards [project_ae U L A,h] with x hx hm
    rw [hx]
    exact PiLp.ext fun i => L.starProjection_eq_self_iff.mpr (hm i)

theorem project_gradient_eq (hU : IsOpen U)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hD : WeakGradient U q D) (hq : ∀ᵐ x ∂domainMeasure U, q x ∈ L) : project U L D = D := by
  have hw : WeakGradient U q (project U L D) := by
    apply SmoothWeakGradient.weakGradient_congr (WeakGradientLinearCalculus.map L.starProjection hD)
    · exact hq.mono fun _ hx => L.starProjection_eq_self_iff.mpr hx
    · exact (project_ae U L D).mono fun _ hx => hx.symm
  exact LocalWeakGradientUniqueness.weakGradient_unique hU q _ _ hw hD

theorem gradient_mem (hU : IsOpen U)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hD : WeakGradient U q D) (hq : ∀ᵐ x ∂domainMeasure U, q x ∈ L) :
    ∀ᵐ x ∂domainMeasure U, ∀ i, D x i ∈ L :=
  (project_eq_iff U L D).mp (project_gradient_eq U L hU q D hD hq)

end
end YangMillsUniqueness.Spatial.OpenWeakGradientSubspace
