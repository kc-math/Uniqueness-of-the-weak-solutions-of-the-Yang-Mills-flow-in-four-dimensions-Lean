import YangMillsUniqueness.Spatial.WeakGradientOpenLocalization
import YangMillsUniqueness.Spatial.NonlinearChartRestriction

/-! Restriction of the full ambient matrix H1 graph to a smaller open
domain is a constructed contractive linear map. This includes actual
original-atlas restriction to compactly contained source balls. -/
namespace YangMillsUniqueness.Spatial.MatrixH1Restriction
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment WeakSobolevClosed
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private theorem clm_cauchy {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E→L[ℝ] F) {z : ℕ→E} (hz : CauchySeq z) :
    CauchySeq (fun n=>L (z n)) := L.uniformContinuous.comp_cauchySeq hz

variable {rank : ℕ} (U V : Set Domain)
  [IsFiniteMeasure (domainMeasure U)] [IsFiniteMeasure (domainMeasure V)] (hVU : V⊆U)

def value : weakGraph (rank := rank) U→L[ℝ] Lp (MatrixFiber rank) 2 (domainMeasure U) :=
  (valueProjection U).comp (weakGraph (rank := rank) U).subtypeL

def gradient : weakGraph (rank := rank) U→L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  (gradientProjection U).comp (weakGraph (rank := rank) U).subtypeL

theorem weak_gradient (z : weakGraph (rank := rank) U) : WeakGradient U (value U z) (gradient U z) :=
  (mem_weakGraph_iff U z.val).mp z.property

local notation "hμ" => Measure.restrict_mono hVU le_rfl

def restrictedValue : weakGraph (rank := rank) U→L[ℝ] Lp (MatrixFiber rank) 2 (domainMeasure V) :=
  (NonlinearChartRestriction.restrictL hμ 2).comp (value U)

def restrictedGradient : weakGraph (rank := rank) U→L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure V) :=
  (NonlinearChartRestriction.restrictL hμ 2).comp (gradient U)

omit [IsFiniteMeasure (domainMeasure V)] in
theorem restricted_weak (z : weakGraph (rank := rank) U) :
    WeakGradient V (restrictedValue U V hVU z) (restrictedGradient U V hVU z) :=
  SmoothWeakGradient.weakGradient_congr
    (WeakGradientOpenLocalization.restrict (weak_gradient U z) hVU)
    (NonlinearChartRestriction.restrictL_ae hμ 2 (value U z)).symm
    (NonlinearChartRestriction.restrictL_ae hμ 2 (gradient U z)).symm

def operator : weakGraph (rank := rank) U→L[ℝ] weakGraph (rank := rank) V :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap).comp
    ((restrictedValue U V hVU).prod (restrictedGradient U V hVU))).codRestrict
      (weakGraph V) (fun z=>(mem_weakGraph_iff V _).mpr (restricted_weak U V hVU z))

theorem value_ae (z : weakGraph (rank := rank) U) :
    value V (operator U V hVU z)=ᵐ[domainMeasure V] value U z :=
  NonlinearChartRestriction.restrictL_ae hμ 2 (value U z)

theorem gradient_ae (z : weakGraph (rank := rank) U) :
    gradient V (operator U V hVU z)=ᵐ[domainMeasure V] gradient U z :=
  NonlinearChartRestriction.restrictL_ae hμ 2 (gradient U z)

theorem graph_norm_sq (z : weakGraph (rank := rank) U) :
    ‖z‖^2=‖value U z‖^2+‖gradient U z‖^2 := WithLp.prod_norm_sq_eq_of_L2 z.val

theorem norm_operator_le (z : weakGraph (rank := rank) U) : ‖operator U V hVU z‖≤‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [graph_norm_sq,graph_norm_sq]
  apply add_le_add
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (NonlinearChartRestriction.norm_restrict_le hμ 2 (value U z))
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (NonlinearChartRestriction.norm_restrict_le hμ 2 (gradient U z))

theorem operator_tendsto {z : ℕ→weakGraph (rank := rank) U} {v : weakGraph (rank := rank) U}
    (hz : Tendsto z atTop (𝓝 v)) : Tendsto (fun n=>operator U V hVU (z n)) atTop
      (𝓝 (operator U V hVU v)) := ((operator U V hVU).continuous.tendsto v).comp hz

theorem operator_cauchy {z : ℕ→weakGraph (rank := rank) U} (hz : CauchySeq z) :
    CauchySeq (fun n=>operator U V hVU (z n)) := clm_cauchy (operator (rank := rank) U V hVU) hz

end
end YangMillsUniqueness.Spatial.MatrixH1Restriction
