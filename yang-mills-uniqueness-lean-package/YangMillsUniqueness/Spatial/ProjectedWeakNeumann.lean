import YangMillsUniqueness.Spatial.SmoothBallSobolev
import YangMillsUniqueness.Spatial.WeakLinearCoulombAlignment
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Subspace preservation by the actual weak Neumann solver

Fixed matrix linear maps are transported to the actual mean-zero weak
Sobolev graph using the distributional derivative identity and the
Bochner mean. Orthogonal projection is then moved between the two slots
of the literal variational form. Commutation with the coefficient
brackets and membership of the forcing imply that projecting a solution
gives another solution. The proved uniqueness of the Neumann problem
therefore identifies the solution with its projection.

The algebraic commutation hypothesis is explicit here. Its realization
for skew-matrix Lie subalgebras is a separate finite-dimensional result.
-/

namespace YangMillsUniqueness.Spatial.ProjectedWeakNeumann

noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment WeakSobolevClosed WeakSobolevNeumann
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

variable {rank : ℕ}

/-- Componentwise projection is self-adjoint in the actual Euclidean
coefficient inner product. -/
theorem inner_mapCoefficients_starProjection (L : Submodule ℝ (MatrixFiber rank))
    (D E : CoefficientFiber rank) :
    inner ℝ (mapCoefficients L.starProjection D) E =
      inner ℝ D (mapCoefficients L.starProjection E) := by
  simp only [PiLp.inner_apply, mapCoefficients_apply]
  exact Finset.sum_congr rfl fun i _ => L.inner_starProjection_left_eq_right (D i) (E i)

variable (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]

omit [IsFiniteMeasure (domainMeasure U)] in
/-- L2 transport of the actual weak gradient, with representatives
identified by the genuine composition map. -/
theorem weakGradient_mapLp (P : MatrixFiber rank →L[ℝ] MatrixFiber rank)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hD : WeakGradient U q D) :
    WeakGradient U (P.compLpL 2 (domainMeasure U) q)
      ((mapCoefficientsCLM P).compLpL 2 (domainMeasure U) D) :=
  SmoothWeakGradient.weakGradient_congr (hD.map U P)
    (P.coeFn_compLpL q).symm ((mapCoefficientsCLM P).coeFn_compLpL D).symm

theorem integral_mapLp (P : MatrixFiber rank →L[ℝ] MatrixFiber rank)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U)) :
    (∫ x, P.compLpL 2 (domainMeasure U) q x ∂domainMeasure U) =
      P (∫ x, q x ∂domainMeasure U) := by
  rw [integral_congr_ae (P.coeFn_compLpL q)]
  exact P.integral_comp_comm ((Lp.memLp q).integrable (by norm_num))

/-- The fixed linear map acts on the concrete mean-zero graph. -/
def mapGraph (P : MatrixFiber rank →L[ℝ] MatrixFiber rank)
    (z : MeanZeroSpace (rank := rank) U) : MeanZeroSpace (rank := rank) U :=
  ofWeakGradient U (P.compLpL 2 (domainMeasure U) (value U z))
    ((mapCoefficientsCLM P).compLpL 2 (domainMeasure U) (gradient U z))
    (weakGradient_mapLp U P _ _ ((mem_meanZeroGraph_iff U z.val).mp z.property).1)
    (by rw [integral_mapLp, value_apply,
      ((mem_meanZeroGraph_iff U z.val).mp z.property).2, map_zero])

theorem value_mapGraph_ae (P : MatrixFiber rank →L[ℝ] MatrixFiber rank)
    (z : MeanZeroSpace (rank := rank) U) :
    value U (mapGraph U P z) =ᵐ[domainMeasure U] fun x => P (value U z x) :=
  P.coeFn_compLpL (value U z)

theorem gradient_mapGraph_ae (P : MatrixFiber rank →L[ℝ] MatrixFiber rank)
    (z : MeanZeroSpace (rank := rank) U) :
    gradient U (mapGraph U P z) =ᵐ[domainMeasure U]
      fun x => mapCoefficients P (gradient U z x) :=
  (mapCoefficientsCLM P).coeFn_compLpL (gradient U z)

/-- The exact Neumann form commutes with the actual fibre projection,
under precisely the displayed coefficient bracket commutation. -/
theorem form_mapGraph_left (L : Submodule ℝ (MatrixFiber rank))
    (hcomm : ∀ a ∈ L, ∀ v, L.starProjection ⁅a, v⁆ = ⁅a, L.starProjection v⁆)
    {C : ℝ} (hPS : StrongCriticalBound (rank := rank) U C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (ha : ∀ᵐ x ∂domainMeasure U, ∀ i, a x i ∈ L)
    (z w : MeanZeroSpace (rank := rank) U) :
    form U hPS hC a (mapGraph U L.starProjection z) w =
      form U hPS hC a z (mapGraph U L.starProjection w) := by
  rw [form_eq_integrals, form_eq_integrals]
  congr 1
  · apply integral_congr_ae
    filter_upwards [gradient_mapGraph_ae U L.starProjection z,
      gradient_mapGraph_ae U L.starProjection w] with x hz hw
    rw [hz, hw]
    exact inner_mapCoefficients_starProjection L _ _
  · apply integral_congr_ae
    filter_upwards [value_mapGraph_ae U L.starProjection z,
      gradient_mapGraph_ae U L.starProjection w, ha] with x hz hw hax
    rw [hz, hw]
    have hb : WeakNeumannSolver.coefficientBracket (a x) (L.starProjection (value U z x)) =
        mapCoefficients L.starProjection
          (WeakNeumannSolver.coefficientBracket (a x) (value U z x)) := by
      ext i
      exact (hcomm (a x i) (hax i) (value U z x)).symm
    rw [hb]
    exact inner_mapCoefficients_starProjection L _ _

/-- The forcing functional is unchanged when its test is projected,
because every forcing coefficient already lies in the subspace. -/
theorem forcing_mapGraph (L : Submodule ℝ (MatrixFiber rank))
    (B : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hB : ∀ᵐ x ∂domainMeasure U, ∀ i, B x i ∈ L)
    (w : MeanZeroSpace (rank := rank) U) :
    inner ℝ B (gradient U (mapGraph U L.starProjection w)) =
      inner ℝ B (gradient U w) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gradient_mapGraph_ae U L.starProjection w, hB] with x hw hx
  rw [hw, ← inner_mapCoefficients_starProjection]
  have hb : mapCoefficients L.starProjection (B x) = B x := by
    ext i
    exact L.starProjection_eq_self_iff.mpr (hx i)
  rw [hb]

/-- Projecting an actual solution preserves its full variational equation. -/
theorem mapGraph_is_solution (L : Submodule ℝ (MatrixFiber rank))
    (hcomm : ∀ a ∈ L, ∀ v, L.starProjection ⁅a, v⁆ = ⁅a, L.starProjection v⁆)
    {C : ℝ} (hPS : StrongCriticalBound (rank := rank) U C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (ha : ∀ᵐ x ∂domainMeasure U, ∀ i, a x i ∈ L)
    (B : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hB : ∀ᵐ x ∂domainMeasure U, ∀ i, B x i ∈ L)
    (z : MeanZeroSpace (rank := rank) U)
    (hz : ∀ w, form U hPS hC a z w = -inner ℝ B (gradient U w)) :
    ∀ w, form U hPS hC a (mapGraph U L.starProjection z) w =
      -inner ℝ B (gradient U w) := by
  intro w
  rw [form_mapGraph_left U L hcomm hPS hC a ha, hz, forcing_mapGraph U L B hB]

/-- The actual Neumann solution and all its spatial gradient coefficients
lie in the subspace. The fixed-point conclusion is derived from the proved
graph solver's uniqueness, rather than assumed. -/
theorem solution_ae_mem (L : Submodule ℝ (MatrixFiber rank))
    (hcomm : ∀ a ∈ L, ∀ v, L.starProjection ⁅a, v⁆ = ⁅a, L.starProjection v⁆)
    {P C : ℝ} (hP : MeanZeroPoincare (rank := rank) U P) (hP0 : 0 ≤ P)
    (hPS : StrongCriticalBound (rank := rank) U C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (hsmall : 2 * C * ‖a‖ < 1)
    (ha : ∀ᵐ x ∂domainMeasure U, ∀ i, a x i ∈ L)
    (B : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hB : ∀ᵐ x ∂domainMeasure U, ∀ i, B x i ∈ L)
    (z : MeanZeroSpace (rank := rank) U)
    (hz : ∀ w, form U hPS hC a z w = -inner ℝ B (gradient U w)) :
    (∀ᵐ x ∂domainMeasure U, value U z x ∈ L) ∧
      (∀ᵐ x ∂domainMeasure U, ∀ i, gradient U z x i ∈ L) := by
  obtain ⟨z₀, _hz₀, huniq⟩ := exists_graph_solution U hP hP0 hPS hC a hsmall B
  have he : mapGraph U L.starProjection z = z :=
    (huniq _ (mapGraph_is_solution U L hcomm hPS hC a ha B hB z hz)).trans
      (huniq z hz).symm
  constructor
  · have hv := value_mapGraph_ae U L.starProjection z
    rw [he] at hv
    filter_upwards [hv] with x hx
    rw [hx]
    exact L.starProjection_apply_mem _
  · have hd := gradient_mapGraph_ae U L.starProjection z
    rw [he] at hd
    filter_upwards [hd] with x hx
    intro i
    rw [hx, mapCoefficients_apply]
    exact L.starProjection_apply_mem _

private instance finite_ball (x₀ : Domain) (R : ℝ) :
    IsFiniteMeasure (domainMeasure (Metric.ball x₀ R)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

omit [IsFiniteMeasure (domainMeasure U)] in
/-- On a Euclidean ball, the actual proved domain inequalities give the
unique subspace-valued graph solution. Only coefficient smallness and the
displayed finite-dimensional algebraic condition remain as hypotheses. -/
theorem exists_graph_solution_ball (x₀ : Domain) {R : ℝ} (hR : 0 < R)
    (L : Submodule ℝ (MatrixFiber rank))
    (hcomm : ∀ a ∈ L, ∀ v, L.starProjection ⁅a, v⁆ = ⁅a, L.starProjection v⁆)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (Metric.ball x₀ R)))
    (hsmall : 34 * (SmoothBallSobolev.smoothConstant : ℝ) * ‖a‖ < 1)
    (ha : ∀ᵐ x ∂domainMeasure (Metric.ball x₀ R), ∀ i, a x i ∈ L)
    (B : Lp (CoefficientFiber rank) 2 (domainMeasure (Metric.ball x₀ R)))
    (hB : ∀ᵐ x ∂domainMeasure (Metric.ball x₀ R), ∀ i, B x i ∈ L) :
    ∃! z : MeanZeroSpace (rank := rank) (Metric.ball x₀ R),
      (∀ w, form (Metric.ball x₀ R) (SmoothBallSobolev.strongCriticalBound_ball rank x₀ hR)
        (by positivity) a z w = -inner ℝ B (gradient (Metric.ball x₀ R) w)) ∧
      (∀ᵐ x ∂domainMeasure (Metric.ball x₀ R), value (Metric.ball x₀ R) z x ∈ L) ∧
      (∀ᵐ x ∂domainMeasure (Metric.ball x₀ R), ∀ i,
        gradient (Metric.ball x₀ R) z x i ∈ L) := by
  obtain ⟨z, hz, huniq⟩ := SmoothBallSobolev.exists_unique_graph_solution x₀ hR a hsmall B
  have hmem := solution_ae_mem (Metric.ball x₀ R) L hcomm
    (WeakBallPoincare.meanZeroPoincare_ball x₀ hR) (by positivity)
    (SmoothBallSobolev.strongCriticalBound_ball rank x₀ hR) (by positivity)
    a (by nlinarith [hsmall]) ha B hB z hz
  exact ⟨z, ⟨hz, hmem⟩, fun w hw => huniq w hw.1⟩

end
end YangMillsUniqueness.Spatial.ProjectedWeakNeumann
