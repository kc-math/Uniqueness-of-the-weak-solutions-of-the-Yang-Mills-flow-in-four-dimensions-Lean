import YangMillsUniqueness.Geometry.ClosedGroupSmoothProjection
import YangMillsUniqueness.Spatial.WeakChainRule

/-!
# Actual weak derivatives are tangent to any closed matrix subgroup

A constructed bounded-derivative ambient projection fixes the group and
has the genuine tangent derivative there. The proved C1 weak chain rule
and uniqueness of actual L2 gradients therefore identify dS with that
tangent projection. Thus S-transpose dS is in the constructed group Lie
algebra for every genuine W1,2 group-valued map.
-/

namespace YangMillsUniqueness.Spatial.WeakClosedGroupTangent

noncomputable section
open MeasureTheory Geometry Filter Set Metric WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {r : ℝ}

theorem logarithmicDerivative_mem_lie (G : ClosedMatrixGroup rank) (hr : 0 < r)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) S D)
    (hG : ∀ᵐ x ∂domainMeasure (ball c r), S x ∈ G.carrier) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, MatrixFiber.transpose (S x)*D x i ∈ G.lie := by
  obtain ⟨F, K, hF, _hcompact, hB, hpoint⟩ := G.exists_projection_extension
  let E := WeakChainData.gradient F hF K hB S D
  have heq : (fun x => F (S x)) =ᵐ[domainMeasure (ball c r)] S := by
    filter_upwards [hG] with x hx
    exact (hpoint (⟨S x, hx⟩ : G.Point)).1
  have hE : WeakGradient (ball c r) S E := SmoothWeakGradient.weakGradient_congr
    (WeakChainRule.weakGradient_comp hr F hF K hB S D hw) heq (WeakChainData.gradient_ae F hF K hB S D).symm
  have hDE : D = E := LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball S D E hw hE
  have heqD : D =ᵐ[domainMeasure (ball c r)] E :=
    Eventually.of_forall (fun x => congrArg (fun V : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) => V x) hDE)
  filter_upwards [hG, heqD, WeakChainData.gradient_ae F hF K hB S D] with x hx hdx hgrad
  let u : G.Point := ⟨S x, hx⟩
  have hdf : fderiv ℝ F (S x) = G.projectionDerivative u := (hpoint u).2.fderiv
  intro i
  have hi : D x i = G.projectionDerivative u (D x i) := by
    have h := congrArg (fun V : CoefficientFiber rank => V i) (hdx.trans hgrad)
    change D x i = fderiv ℝ F (S x) (D x i) at h
    rw [hdf] at h
    exact h
  have ht := G.projectionDerivative_mem_lie u (D x i)
  rw [← hi] at ht
  exact ht

end
end YangMillsUniqueness.Spatial.WeakClosedGroupTangent
