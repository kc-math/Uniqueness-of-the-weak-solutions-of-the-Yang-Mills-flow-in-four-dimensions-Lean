import YangMillsUniqueness.Spatial.NeumannBoundaryH2Trace
import YangMillsUniqueness.Spatial.WeakLinearCoulombAlignment
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Weak divergence retains an actual matrix subspace

Continuous linear maps commute with the genuine compact-test Bochner
divergence identity. Orthogonal projection fixes a subspace-valued flux,
and uniqueness of the actual L2 weak divergence consequently fixes the
source. Every matrix subspace is finite dimensional and closed, so no
projection-commutation or source-membership hypothesis is required.
-/

namespace YangMillsUniqueness.Spatial.WeakDivergenceSubspace
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain}

theorem map {A : Domain → CoefficientFiber rank} {f : Domain → MatrixFiber rank}
    (h : WeakDivergence.HasDivergence U A f) (P : MatrixFiber rank →L[ℝ] MatrixFiber rank) :
    WeakDivergence.HasDivergence U (fun x => mapCoefficients P (A x)) (fun x => P (f x)) := by
  intro φ hφ hs hu
  obtain ⟨hi,hf,he⟩ := h φ hφ hs hu
  refine ⟨?_,?_,?_⟩
  · intro i
    simpa only [map_smul,mapCoefficients_apply] using P.integrable_comp (hi i)
  · simpa only [map_smul] using P.integrable_comp hf
  · calc
      (∑ i : Fin 4, ∫ x, testDerivative φ x i • mapCoefficients P (A x) i ∂domainMeasure U) =
          P (∑ i : Fin 4, ∫ x, testDerivative φ x i • A x i ∂domainMeasure U) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        simpa only [map_smul,mapCoefficients_apply] using P.integral_comp_comm (hi i)
      _ = P (-(∫ x, φ x • f x ∂domainMeasure U)) := congrArg P he
      _ = -(∫ x, φ x • P (f x) ∂domainMeasure U) := by
        rw [map_neg]
        congr 1
        symm
        simpa only [map_smul] using P.integral_comp_comm hf

theorem source_mem [IsFiniteMeasure (domainMeasure U)] (hU : IsOpen U)
    (L : Submodule ℝ (MatrixFiber rank)) (A : Domain → CoefficientFiber rank)
    (f : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (h : WeakDivergence.HasDivergence U A f)
    (hA : ∀ᵐ x ∂domainMeasure U, ∀ i : Fin 4, A x i ∈ L) :
    ∀ᵐ x ∂domainMeasure U, f x ∈ L := by
  let g := L.starProjection.compLpL 2 (domainMeasure U) f
  have hg : WeakDivergence.HasDivergence U A g := by
    apply WeakDivergence.congr_ae (map h L.starProjection)
    · filter_upwards [hA] with x hx
      apply PiLp.ext
      intro i
      exact L.starProjection_eq_self_iff.mpr (hx i)
    · exact (L.starProjection.coeFn_compLpL f).symm
  have he : f = g := NeumannBoundaryH2Trace.divergence_unique hU A f g h hg
  filter_upwards [L.starProjection.coeFn_compLpL f] with x hx
  change g x = L.starProjection (f x) at hx
  rw [← he] at hx
  rw [hx]
  exact L.starProjection_apply_mem _

end
end YangMillsUniqueness.Spatial.WeakDivergenceSubspace
