import YangMillsUniqueness.Spatial.GlobalSobolevGraph
import YangMillsUniqueness.Spatial.BumpScalarProductData
import YangMillsUniqueness.Analysis.LpZeroExtensionLinear

/-! A genuine bounded map into the complete global H1 graph from actual
local value/gradient operators satisfying the weak derivative identity.
Only the compact cutoff product is extended; all cutoff derivatives remain. -/
namespace YangMillsUniqueness.Spatial.CompactSobolevGraphOperator
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment GlobalWeakGradientLimit
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {rank : ℕ} {U : Set Domain} (hU : MeasurableSet U)
  {b : Domain} (φ : ContDiffBump b) (hφU : tsupport φ⊆U)
  (Q : E →L[ℝ] Lp (MatrixFiber rank) 2 (domainMeasure U))
  (D : E →L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure U))
local notation "d" => BumpScalarProductData.data φ

def extendedValue : E →L[ℝ] GlobalSobolevGraph.Value rank :=
  (LpZeroExtensionLinear.map volume U hU 2).comp Q

def extendedGradient : E →L[ℝ] GlobalSobolevGraph.Gradient rank :=
  (LpZeroExtensionLinear.map volume U hU 2).comp D

def valueL : E →L[ℝ] GlobalSobolevGraph.Value rank :=
  (GlobalSmoothScalarProduct.value d).comp (extendedValue hU Q)

def gradientL : E →L[ℝ] GlobalSobolevGraph.Gradient rank :=
  ∑ i : Fin 4,((HilbertArrayLp.single i).compLpL 2 (volume : Measure Domain)).comp
    ((BoundedScalarLpOperator.operator ((d).derivative i) 2).comp (extendedValue hU Q)+
      (GlobalSmoothScalarProduct.value d).comp ((projection i).comp (extendedGradient hU D)))

theorem gradientL_eq (z : E) : gradientL hU φ Q D z=
    GlobalSmoothScalarProduct.gradient d (extendedValue hU Q z) (extendedGradient hU D z) := by
  rw [GlobalSmoothScalarProduct.gradient,HilbertArrayLp.assemble_eq_sum]
  simp only [gradientL,sum_apply,ContinuousLinearMap.comp_apply,
    add_apply,map_add]

include hφU in
theorem value_ae (z : E) : valueL hU φ Q z =ᵐ[volume] fun x => φ x • Q z x := by
  filter_upwards [GlobalSmoothScalarProduct.value_ae d (extendedValue hU Q z),
    LpZeroExtensionLinear.map_ae volume U hU 2 (Q z)] with x hv hq
  change valueL hU φ Q z x=_ at hv
  change extendedValue hU Q z x=_ at hq
  rw [hv,hq]
  by_cases hx : x∈U
  · rw [indicator_of_mem hx _]
    rfl
  · have hz : φ x=0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hφU ht))
    change φ x • U.indicator (Q z) x=φ x • Q z x
    rw [hz,zero_smul,zero_smul]

include hφU in
theorem gradient_ae (z : E) : gradientL hU φ Q D z =ᵐ[volume]
    WeakCutoff.cutoffGradient φ (Q z) (D z) := by
  rw [gradientL_eq]
  filter_upwards [GlobalSmoothScalarProduct.gradient_ae d (extendedValue hU Q z) (extendedGradient hU D z),
    LpZeroExtensionLinear.map_ae volume U hU 2 (Q z),
    LpZeroExtensionLinear.map_ae volume U hU 2 (D z)] with x hg hq hD
  change extendedValue hU Q z x=_ at hq
  change extendedGradient hU D z x=_ at hD
  rw [hg]
  change WeakCutoff.cutoffGradient φ (extendedValue hU Q z) (extendedGradient hU D z) x=_
  by_cases hx : x∈U
  · apply PiLp.ext
    intro i
    simp only [WeakCutoff.cutoffGradient_apply,hq,hD,indicator_of_mem hx]
  · have hn : x∉tsupport φ := fun ht => hx (hφU ht)
    rw [WeakCutoff.cutoffGradient_eq_zero_of_notMem hn,
      WeakCutoff.cutoffGradient_eq_zero_of_notMem hn]

variable [IsFiniteMeasure (domainMeasure U)]
  (hw : ∀ z : E,WeakGradient U (Q z) (D z))

include hφU hw in
theorem weakGradient (z : E) : WeakGradient univ (valueL hU φ Q z) (gradientL hU φ Q D z) := by
  apply SmoothWeakGradient.weakGradient_congr
    (WeakCutoff.weakGradient_cutoff (show ContDiff ℝ (⊤ : ℕ∞) φ from φ.contDiff)
      φ.hasCompactSupport hφU (Lp.memLp (Q z)) (Lp.memLp (D z)) (hw z))
  · change (fun x => φ x • Q z x) =ᵐ[domainMeasure univ] valueL hU φ Q z
    simpa only [domainMeasure,Measure.restrict_univ] using
      (value_ae hU φ hφU Q z).symm
  · simpa only [domainMeasure,Measure.restrict_univ] using
      (gradient_ae hU φ hφU Q D z).symm

def ambientL : E →L[ℝ] GlobalSobolevGraph.Ambient rank :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (GlobalSobolevGraph.Value rank)
    (GlobalSobolevGraph.Gradient rank)).symm.toContinuousLinearMap.comp
      ((valueL hU φ Q).prod (gradientL hU φ Q D))

def operator : E →L[ℝ] GlobalSobolevGraph.Space rank :=
  (ambientL hU φ Q D).codRestrict GlobalSobolevGraph.graph (fun z => by
    apply (GlobalSobolevGraph.mem_graph_iff _).mpr
    exact weakGradient hU φ hφU Q D hw z)

theorem value_operator (z : E) : GlobalSobolevGraph.value (operator hU φ hφU Q D hw z)=
    valueL hU φ Q z := rfl

theorem gradient_operator (z : E) : GlobalSobolevGraph.gradient (operator hU φ hφU Q D hw z)=
    gradientL hU φ Q D z := rfl

theorem norm_operator_apply_le (z : E) : ‖operator hU φ hφU Q D hw z‖≤
    (‖valueL hU φ Q‖+‖gradientL hU φ Q D‖)*‖z‖ := by
  have hs := GlobalSobolevGraph.norm_sq (operator hU φ hφU Q D hw z)
  rw [value_operator,gradient_operator] at hs
  have hsum : ‖operator hU φ hφU Q D hw z‖≤‖valueL hU φ Q z‖+‖gradientL hU φ Q D z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    nlinarith [mul_nonneg (norm_nonneg (valueL hU φ Q z)) (norm_nonneg (gradientL hU φ Q D z))]
  exact hsum.trans ((add_le_add ((valueL hU φ Q).le_opNorm z) ((gradientL hU φ Q D).le_opNorm z)).trans_eq
    (add_mul _ _ _).symm)

theorem norm_operator_le : ‖operator hU φ hφU Q D hw‖≤‖valueL hU φ Q‖+‖gradientL hU φ Q D‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (norm_operator_apply_le hU φ hφU Q D hw)

end
end YangMillsUniqueness.Spatial.CompactSobolevGraphOperator
