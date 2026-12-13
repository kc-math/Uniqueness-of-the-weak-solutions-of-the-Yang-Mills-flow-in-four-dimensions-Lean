import YangMillsUniqueness.Spatial.HilbertArrayLp
import YangMillsUniqueness.Analysis.L2ZeroExtension

/-! Restricting the actual assembled finite Lp array agrees with
assembling its restrictions. In particular, the zero-extended local
array returns the original array when restricted back to its domain. -/

namespace YangMillsUniqueness.Spatial.HilbertArrayRestriction
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
set_option maxSynthPendingDepth 2
variable {ι X V : Type*} [Fintype ι] [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : Set X)

theorem restrict_assemble (q : ι → Lp V p μ) :
    LpToLpRestrictCLM X (HilbertArrayLp.Array ι V) ℝ μ p U (HilbertArrayLp.assemble μ p q) =
      HilbertArrayLp.assemble (μ.restrict U) p (fun i => LpToLpRestrictCLM X V ℝ μ p U (q i)) := by
  apply Lp.ext
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ U (HilbertArrayLp.assemble μ p q),
    ae_restrict_of_ae (HilbertArrayLp.assemble_ae μ p q),
    HilbertArrayLp.assemble_ae (μ.restrict U) p (fun i => LpToLpRestrictCLM X V ℝ μ p U (q i)),
    ae_all_iff.mpr (fun i => LpToLpRestrictCLM_coeFn ℝ U (q i))] with x hx ha hb hi
  rw [hx, ha, hb]
  apply PiLp.ext
  intro i
  exact (hi i).symm

theorem restrict_assemble_extend (hU : MeasurableSet U) (q : ι → Lp V 2 (μ.restrict U)) :
    LpToLpRestrictCLM X (HilbertArrayLp.Array ι V) ℝ μ 2 U
      (HilbertArrayLp.assemble μ 2 (fun i => L2ZeroExtension.extend μ U hU (q i))) =
      HilbertArrayLp.assemble (μ.restrict U) 2 q := by
  rw [restrict_assemble]
  simp_rw [L2ZeroExtension.restrict_extend]

end
end YangMillsUniqueness.Spatial.HilbertArrayRestriction
