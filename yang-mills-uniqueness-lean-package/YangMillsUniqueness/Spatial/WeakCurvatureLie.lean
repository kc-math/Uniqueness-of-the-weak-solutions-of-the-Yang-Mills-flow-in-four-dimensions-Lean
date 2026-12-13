import YangMillsUniqueness.Spatial.OpenWeakCurvatureUniqueness
import YangMillsUniqueness.Geometry.ClosedMatrixLie
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Genuine weak L2 curvature of an L2 Lie-valued connection remains
in the same actual closed Lie algebra. Projection of every compact
smooth test equation eliminates the derivative and bracket terms.
No full weak gradient or H1 regularity of the connection is required. -/

namespace YangMillsUniqueness.Spatial.WeakCurvatureLie
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (G : ClosedMatrixGroup rank)

def complement : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  ContinuousLinearMap.id ℝ _-G.lie.starProjection

theorem complement_eq_zero_iff (u : MatrixFiber rank) : complement G u=0 ↔ u∈G.lie := by
  change u-G.lie.starProjection u=0 ↔ u∈G.lie
  constructor
  · intro h
    exact G.lie.starProjection_eq_self_iff.mp (sub_eq_zero.mp h).symm
  · intro h
    exact sub_eq_zero.mpr (G.lie.starProjection_eq_self_iff.mpr h).symm

theorem complement_lie_zero {u : MatrixFiber rank} (hu : u∈G.lie) : complement G u=0 :=
  (complement_eq_zero_iff G u).mpr hu

theorem curvature_mem (U : Set Domain) (hU : IsOpen U) [IsFiniteMeasure (domainMeasure U)]
    (a : Domain → CoefficientFiber rank)
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U))
    (hLie : ∀ᵐ x ∂domainMeasure U, ∀ i : Fin 4, a x i∈G.lie)
    (hF : WeakExterior.WeakCurvature U a F) :
    ∀ᵐ x ∂domainMeasure U, ∀ i j : Fin 4, F x i j∈G.lie := by
  let Q := complement G
  have hij (i j : Fin 4) : ∀ᵐ x ∂domainMeasure U, Q (F x i j)=0 := by
    let P := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).comp
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i)
    have hInt : Integrable (fun x => Q (F x i j)) (domainMeasure U) :=
      ((Q.comp P).comp_memLp' (Lp.memLp F)).integrable (by norm_num)
    have hz : ∀ᵐ x ∂domainMeasure U, x∈U → Q (F x i j)=0 := by
      apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hInt.locallyIntegrable.locallyIntegrableOn U)
      intro φ hφ hs hu
      obtain ⟨h₁,h₂,h₃,he⟩ := hF φ hφ hs hu i j
      have hq₁ : Q (∫ x, testDerivative φ x i • a x j ∂domainMeasure U)=0 := by
        rw [← Q.integral_comp_comm h₁]
        apply integral_eq_zero_of_ae
        filter_upwards [hLie] with x hx
        rw [map_smul,show Q (a x j)=0 from complement_lie_zero G (hx j),smul_zero]
        rfl
      have hq₂ : Q (∫ x, testDerivative φ x j • a x i ∂domainMeasure U)=0 := by
        rw [← Q.integral_comp_comm h₂]
        apply integral_eq_zero_of_ae
        filter_upwards [hLie] with x hx
        rw [map_smul,show Q (a x i)=0 from complement_lie_zero G (hx i),smul_zero]
        rfl
      have hq₃ : Q (∫ x, φ x • (F x-HilbertCurvature.bracketFiber (a x) (a x)) i j ∂domainMeasure U)=0 := by
        have hq := congrArg Q he
        rw [map_sub,map_neg,hq₁,hq₂,sub_self] at hq
        exact neg_eq_zero.mp hq.symm
      calc
        _ = ∫ x, Q (φ x • (F x-HilbertCurvature.bracketFiber (a x) (a x)) i j) ∂domainMeasure U := by
          apply integral_congr_ae
          filter_upwards [hLie] with x hx
          rw [map_smul]
          change φ x • Q (F x i j)=φ x • Q (F x i j-⁅a x i,a x j⁆)
          rw [map_sub,show Q ⁅a x i,a x j⁆=0 from complement_lie_zero G (G.bracket_mem (hx i) (hx j)),sub_zero]
        _ = Q (∫ x, φ x • (F x-HilbertCurvature.bracketFiber (a x) (a x)) i j ∂domainMeasure U) :=
          Q.integral_comp_comm h₃
        _ = 0 := hq₃
    filter_upwards [hz,ae_restrict_mem hU.measurableSet] with x hx hu
    exact hx hu
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hij i))] with x hx
  intro i j
  exact (complement_eq_zero_iff G (F x i j)).mp (hx i j)

end
end YangMillsUniqueness.Spatial.WeakCurvatureLie
