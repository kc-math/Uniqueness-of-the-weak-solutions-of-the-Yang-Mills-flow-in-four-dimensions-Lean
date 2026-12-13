import YangMillsUniqueness.Spatial.SmoothChartCutoffH1
import YangMillsUniqueness.Spatial.SmoothChartTwoFormCoefficients
import YangMillsUniqueness.Spatial.TwoTensorLinearPullback

/-! The SAME two-Jacobian curvature action, with a compact physical
cutoff, acts boundedly on actual global H1 component fields and their
actual Bochner L2 time classes. Both index derivative terms are retained
by the scalar chart operators. -/
namespace YangMillsUniqueness.Spatial.TwoFormCutoffH1Operator
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment C2ChartCoefficients SmoothChartTwoFormCoefficients
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
abbrev Pair := Fin 4 × Fin 4
abbrev Fields (rank : ℕ) := Pair → GlobalSobolevGraph.Space rank
variable {rank : ℕ} (w : Window2) (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
  {b : Domain} (φ : ContDiffBump b) (hφU : tsupport φ⊆w.U)

def scalarOperator (i k : Fin 4) (z : Pair) :
    GlobalSobolevGraph.Space rank →L[ℝ] GlobalSobolevGraph.Space rank :=
  SmoothChartCutoffH1.operator (rank := rank) w.toWindow (coefficient w i k z.1 z.2)
    (coefficient_smooth w hSmooth i k z.1 z.2) φ hφU

def component (i k : Fin 4) (z : Pair) : Fields rank →L[ℝ] GlobalSobolevGraph.Space rank :=
  (scalarOperator w hSmooth φ hφU i k z).comp (ContinuousLinearMap.proj z)

def operator (i k : Fin 4) : Fields rank →L[ℝ] GlobalSobolevGraph.Space rank :=
  ∑ z : Pair,component w hSmooth φ hφU i k z

theorem operator_apply (i k : Fin 4) (Z : Fields rank) : operator w hSmooth φ hφU i k Z=
    ∑ z : Pair,scalarOperator w hSmooth φ hφU i k z (Z z) := by
  simp only [operator,component,sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

theorem value_ae (i k : Fin 4) (Z : Fields rank) :
    GlobalSobolevGraph.value (operator w hSmooth φ hφU i k Z) =ᵐ[volume] fun x =>
      φ x • (∑ z : Pair,coefficient w i k z.1 z.2 x •
        GlobalSobolevGraph.value (Z z) (NonlinearChartMeasure.point w.chart x)) := by
  rw [operator_apply,map_sum]
  filter_upwards [HilbertArrayLp.lp_sum_ae volume 2 Finset.univ
    (fun z : Pair => GlobalSobolevGraph.value (scalarOperator w hSmooth φ hφU i k z (Z z))),
    ae_all_iff.mpr (fun z : Pair => SmoothChartCutoffH1.value_ae w.toWindow
      (coefficient w i k z.1 z.2) (coefficient_smooth w hSmooth i k z.1 z.2) φ hφU (Z z))] with x hs hz
  rw [hs,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun z _ => hz z)

def scalarBound (i k : Fin 4) (z : Pair) : ℝ := ‖scalarOperator (rank := rank) w hSmooth φ hφU i k z‖

theorem scalarBound_nonneg (i k : Fin 4) (z : Pair) :
    0≤scalarBound (rank := rank) w hSmooth φ hφU i k z := norm_nonneg _

theorem norm_operator_apply_le (i k : Fin 4) (Z : Fields rank) :
    ‖operator w hSmooth φ hφU i k Z‖≤∑ z : Pair,scalarBound (rank := rank) w hSmooth φ hφU i k z*‖Z z‖ := by
  rw [operator_apply]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun z _ => (scalarOperator w hSmooth φ hφU i k z).le_opNorm (Z z))

variable {J : Type*} [MeasurableSpace J] (ν : Measure J)

def timeClass (i k : Fin 4) (Q : Pair → Lp (GlobalSobolevGraph.Space rank) 2 ν) :
    Lp (GlobalSobolevGraph.Space rank) 2 ν :=
  ∑ z : Pair,(scalarOperator (rank := rank) w hSmooth φ hφU i k z).compLpL 2 ν (Q z)

theorem timeClass_ae (i k : Fin 4) (Q : Pair → Lp (GlobalSobolevGraph.Space rank) 2 ν)
    (Z : J → Fields rank) (hQ : ∀ z,Q z =ᵐ[ν] fun t => Z t z) :
    timeClass w hSmooth φ hφU ν i k Q =ᵐ[ν] fun t => operator w hSmooth φ hφU i k (Z t) := by
  filter_upwards [HilbertArrayLp.lp_sum_ae ν 2 Finset.univ
    (fun z : Pair => (scalarOperator (rank := rank) w hSmooth φ hφU i k z).compLpL 2 ν (Q z)),
    ae_all_iff.mpr (fun z : Pair => ((scalarOperator (rank := rank) w hSmooth φ hφU i k z).coeFn_compLpL (Q z)).trans
      ((hQ z).fun_comp (scalarOperator (rank := rank) w hSmooth φ hφU i k z)))] with t hs hz
  change timeClass w hSmooth φ hφU ν i k Q t=_ at hs
  exact hs.trans ((Finset.sum_congr rfl (fun z _ => hz z)).trans
    (operator_apply w hSmooth φ hφU i k (Z t)).symm)

theorem norm_timeClass_le (i k : Fin 4) (Q : Pair → Lp (GlobalSobolevGraph.Space rank) 2 ν) :
    ‖timeClass w hSmooth φ hφU ν i k Q‖≤
      ∑ z : Pair,scalarBound (rank := rank) w hSmooth φ hφU i k z*‖Q z‖ := by
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun z _ =>
    (scalarOperator (rank := rank) w hSmooth φ hφU i k z).norm_compLp_le (Q z))

end
end YangMillsUniqueness.Spatial.TwoFormCutoffH1Operator
