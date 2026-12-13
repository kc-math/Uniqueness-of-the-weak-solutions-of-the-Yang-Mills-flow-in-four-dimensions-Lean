import YangMillsUniqueness.Spatial.WeakCurvatureLie
import YangMillsUniqueness.Spatial.WeakNeumannSolver
import YangMillsUniqueness.Spatial.WeakLinearCoulombAlignment
import YangMillsUniqueness.Analysis.UnboundedSpatialGradientMeasurability

/-! Genuine spatial weak derivatives of a field valued in the actual
closed matrix Lie algebra remain in that Lie algebra. Projection to the
orthogonal complement gives a zero value; weak-gradient uniqueness forces
its actual projected derivative to vanish. Adding the actual covariant
commutator preserves the same proper Lie algebra. -/

namespace YangMillsUniqueness.Spatial.WeakGradientLie
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment WeakSobolevClosed
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (G : ClosedMatrixGroup rank) (U : Set Domain)
  [IsFiniteMeasure (domainMeasure U)]

theorem gradient_mem (hU : IsOpen U) (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hq : ∀ᵐ x ∂domainMeasure U,q x∈G.lie) (hw : WeakGradient U q D) :
    ∀ᵐ x ∂domainMeasure U,∀ i,D x i∈G.lie := by
  let Q : MatrixFiber rank →L[ℝ] MatrixFiber rank := WeakCurvatureLie.complement G
  let v := Q.compLpL 2 (domainMeasure U) q
  let E := (mapCoefficientsCLM Q).compLpL 2 (domainMeasure U) D
  have hv : v=0 := by
    apply Lp.ext
    filter_upwards [Q.coeFn_compLpL q,hq,Lp.coeFn_zero (MatrixFiber rank) 2 (domainMeasure U)] with x hx hq hz
    rw [hx,hz]
    exact WeakCurvatureLie.complement_lie_zero G hq
  have he : WeakGradient U v E := SmoothWeakGradient.weakGradient_congr (hw.map U Q)
    (Q.coeFn_compLpL q).symm ((mapCoefficientsCLM Q).coeFn_compLpL D).symm
  rw [hv] at he
  have hzero : WeakGradient U (0 : Lp (MatrixFiber rank) 2 (domainMeasure U))
      (0 : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :=
    (mem_weakGraph_iff U (0 : Ambient (rank := rank) U)).mp (weakGraph U).zero_mem
  have hE : E=0 := LocalWeakGradientUniqueness.weakGradient_unique hU _ E 0 he hzero
  filter_upwards [(mapCoefficientsCLM Q).coeFn_compLpL D,
    Lp.coeFn_zero (CoefficientFiber rank) 2 (domainMeasure U)] with x hx hz
  have hval : (mapCoefficientsCLM Q) (D x)=0 := by
    have hxE : E x=(mapCoefficientsCLM Q) (D x) := hx
    rw [hE,hz] at hxE
    exact hxE.symm
  intro i
  exact (WeakCurvatureLie.complement_eq_zero_iff G (D x i)).mp (congrArg (fun z : CoefficientFiber rank => z i) hval)

theorem covariant_mem (hU : IsOpen U)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U)) (q₄ : Lp (MatrixFiber rank) 4 (domainMeasure U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (ha : ∀ᵐ x ∂domainMeasure U,∀ i,a x i∈G.lie)
    (hq : ∀ᵐ x ∂domainMeasure U,q x∈G.lie) (hc : q₄ =ᵐ[domainMeasure U] q)
    (hw : WeakGradient U q D) : ∀ᵐ x ∂domainMeasure U,∀ i,
      (D+WeakNeumannSolver.bracketL (domainMeasure U) a q₄ : Lp (CoefficientFiber rank) 2 (domainMeasure U)) x i∈G.lie := by
  filter_upwards [gradient_mem G U hU q D hq hw,Lp.coeFn_add D (WeakNeumannSolver.bracketL (domainMeasure U) a q₄),
    WeakNeumannSolver.bracketL_ae (domainMeasure U) a q₄,ha,hq,hc] with x hD hs hb ha hq hc
  intro i
  rw [hs]
  change D x i+WeakNeumannSolver.bracketL (domainMeasure U) a q₄ x i∈G.lie
  rw [hb,WeakNeumannSolver.coefficientBracket_apply,hc]
  exact G.lie.add_mem (hD i) (G.bracket_mem (ha i) hq)

end
end YangMillsUniqueness.Spatial.WeakGradientLie
