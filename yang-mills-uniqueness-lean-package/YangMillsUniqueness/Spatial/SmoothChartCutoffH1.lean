import YangMillsUniqueness.Spatial.CompactSobolevGraphOperator
import YangMillsUniqueness.Spatial.GlobalSobolevChartPull
import YangMillsUniqueness.Spatial.CompactScalarGradient

/-! Genuine bounded compact scalar-weighted chart transport on the
completed global H1 graph, retaining chart, scalar and cutoff derivatives. -/
namespace YangMillsUniqueness.Spatial.SmoothChartCutoffH1
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment NonlinearChartMeasure GlobalWeakGradientLimit
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (w : Window) (f : Domain → ℝ)
  (hf : ContDiffOn ℝ (⊤ : ℕ∞) f w.chart.source)

def localValueL : GlobalSobolevGraph.Space rank →L[ℝ] Lp (MatrixFiber rank) 2 w.sourceMeasure :=
  (CompactScalarGradient.multiply w f hf.continuousOn 2).comp (GlobalSobolevChartPull.valueL w)

def localGradientL : GlobalSobolevGraph.Space rank →L[ℝ] Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  ∑ j : Fin 4,((HilbertArrayLp.single j).compLpL 2 w.sourceMeasure).comp
    ((CompactScalarGradient.multiply w (fun x => testDerivative f x j)
      (CompactScalarGradient.derivative_continuousOn w f hf j) 2).comp (GlobalSobolevChartPull.valueL w)+
      (CompactScalarGradient.multiply w f hf.continuousOn 2).comp
        ((CompactScalarGradient.project w j).comp (GlobalSobolevChartPull.gradientL w)))

theorem localGradientL_eq (z : GlobalSobolevGraph.Space rank) : localGradientL w f hf z=
    CompactScalarGradient.gradient w f hf (GlobalSobolevChartPull.valueL w z)
      (GlobalSobolevChartPull.gradientL w z) := by
  rw [CompactScalarGradient.gradient,HilbertArrayLp.assemble_eq_sum]
  simp only [localGradientL,sum_apply,ContinuousLinearMap.comp_apply,
    add_apply,map_add]

theorem local_weakGradient (z : GlobalSobolevGraph.Space rank) :
    WeakGradient w.U (localValueL w f hf z) (localGradientL w f hf z) := by
  rw [localGradientL_eq]
  exact CompactScalarGradient.weakGradient w f hf _ _ (GlobalSobolevChartPull.weakGradient w z)

theorem local_value_ae (z : GlobalSobolevGraph.Space rank) : localValueL w f hf z =ᵐ[w.sourceMeasure]
    fun x => f x • GlobalSobolevGraph.value z (point w.chart x) := by
  filter_upwards [CompactScalarGradient.multiply_ae w f hf.continuousOn 2 (GlobalSobolevChartPull.valueL w z),
    GlobalSobolevChartPull.value_ae w z] with x hv hp
  exact hv.trans (congrArg (fun v : MatrixFiber rank => f x • v) hp)

theorem local_gradient_ae (z : GlobalSobolevGraph.Space rank) : localGradientL w f hf z =ᵐ[w.sourceMeasure]
    fun x => WithLp.toLp 2 (fun j : Fin 4 =>
      testDerivative f x j • GlobalSobolevGraph.value z (point w.chart x)+
      f x • NonlinearChartDifferential.action (fderiv ℝ w.chart x)
        (GlobalSobolevGraph.gradient z (point w.chart x)) j) := by
  rw [localGradientL_eq]
  filter_upwards [CompactScalarGradient.gradient_ae w f hf
    (GlobalSobolevChartPull.valueL w z) (GlobalSobolevChartPull.gradientL w z),
    GlobalSobolevChartPull.value_ae w z,GlobalSobolevChartPull.gradient_ae w z] with x hd hq hD
  rw [hd]
  apply PiLp.ext
  intro j
  simp only [WeakCutoff.cutoffGradient_apply,PiLp.toLp_apply,hq,hD]

variable {b : Domain} (φ : ContDiffBump b) (hφU : tsupport φ⊆w.U)
local instance source_finite : IsFiniteMeasure (domainMeasure w.U) := w.source_finite

def operator : GlobalSobolevGraph.Space rank →L[ℝ] GlobalSobolevGraph.Space rank :=
  CompactSobolevGraphOperator.operator w.open_patch.measurableSet φ hφU
    (localValueL w f hf) (localGradientL w f hf) (local_weakGradient w f hf)

theorem value_ae (z : GlobalSobolevGraph.Space rank) :
    GlobalSobolevGraph.value (operator (rank := rank) w f hf φ hφU z) =ᵐ[volume]
      fun x => φ x • (f x • GlobalSobolevGraph.value z (point w.chart x)) := by
  have hloc := (ae_restrict_iff' w.open_patch.measurableSet).mp (local_value_ae w f hf z)
  filter_upwards [CompactSobolevGraphOperator.value_ae w.open_patch.measurableSet φ hφU
    (localValueL w f hf) z,hloc] with x hv hq
  change GlobalSobolevGraph.value (operator (rank := rank) w f hf φ hφU z) x=_ at hv
  rw [hv]
  by_cases hx : x∈w.U
  · exact congrArg (fun v : MatrixFiber rank => φ x • v) (hq hx)
  · have hz : φ x=0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hφU ht))
    change φ x • localValueL w f hf z x=φ x • (f x • GlobalSobolevGraph.value z (point w.chart x))
    simp only [hz,zero_smul]

theorem gradient_ae (z : GlobalSobolevGraph.Space rank) :
    GlobalSobolevGraph.gradient (operator (rank := rank) w f hf φ hφU z) =ᵐ[volume]
      fun x => WithLp.toLp 2 (fun j : Fin 4 =>
        testDerivative φ x j • (f x • GlobalSobolevGraph.value z (point w.chart x))+
        φ x • (testDerivative f x j • GlobalSobolevGraph.value z (point w.chart x)+
          f x • NonlinearChartDifferential.action (fderiv ℝ w.chart x)
            (GlobalSobolevGraph.gradient z (point w.chart x)) j)) := by
  have hq := (ae_restrict_iff' w.open_patch.measurableSet).mp (local_value_ae w f hf z)
  have hD := (ae_restrict_iff' w.open_patch.measurableSet).mp (local_gradient_ae w f hf z)
  filter_upwards [CompactSobolevGraphOperator.gradient_ae w.open_patch.measurableSet φ hφU
    (localValueL w f hf) (localGradientL w f hf) z,hq,hD] with x hg hqx hDx
  change GlobalSobolevGraph.gradient (operator (rank := rank) w f hf φ hφU z) x=_ at hg
  rw [hg]
  apply PiLp.ext
  intro j
  by_cases hx : x∈w.U
  · simp only [WeakCutoff.cutoffGradient_apply,PiLp.toLp_apply]
    exact congrArg₂ (fun (a : MatrixFiber rank) (d : CoefficientFiber rank) =>
      testDerivative φ x j • a+φ x • d j) (hqx hx) (hDx hx)
  · have hn : x∉tsupport φ := fun ht => hx (hφU ht)
    simp only [WeakCutoff.cutoffGradient_apply,PiLp.toLp_apply,testDerivative,
      fderiv_of_notMem_tsupport ℝ hn,zero_apply,
      image_eq_zero_of_notMem_tsupport hn,zero_smul,zero_add]

def bound : ℝ := ‖operator (rank := rank) w f hf φ hφU‖

theorem bound_nonneg : 0≤bound (rank := rank) w f hf φ hφU := norm_nonneg _

theorem norm_operator_apply_le (z : GlobalSobolevGraph.Space rank) :
    ‖operator (rank := rank) w f hf φ hφU z‖≤bound (rank := rank) w f hf φ hφU*‖z‖ :=
  (operator (rank := rank) w f hf φ hφU).le_opNorm z

variable {J : Type*} [MeasurableSpace J] (ν : Measure J)

def timeClass (Q : Lp (GlobalSobolevGraph.Space rank) 2 ν) : Lp (GlobalSobolevGraph.Space rank) 2 ν :=
  (operator (rank := rank) w f hf φ hφU).compLpL 2 ν Q

theorem timeClass_ae (Q : Lp (GlobalSobolevGraph.Space rank) 2 ν)
    (q : J → GlobalSobolevGraph.Space rank) (hQ : Q =ᵐ[ν] q) :
    timeClass (rank := rank) w f hf φ hφU ν Q =ᵐ[ν] fun t => operator (rank := rank) w f hf φ hφU (q t) :=
  ((operator (rank := rank) w f hf φ hφU).coeFn_compLpL Q).trans (hQ.fun_comp (operator (rank := rank) w f hf φ hφU))

theorem norm_timeClass_le (Q : Lp (GlobalSobolevGraph.Space rank) 2 ν) :
    ‖timeClass (rank := rank) w f hf φ hφU ν Q‖≤bound (rank := rank) w f hf φ hφU*‖Q‖ :=
  (operator (rank := rank) w f hf φ hφU).norm_compLp_le Q

end
end YangMillsUniqueness.Spatial.SmoothChartCutoffH1
