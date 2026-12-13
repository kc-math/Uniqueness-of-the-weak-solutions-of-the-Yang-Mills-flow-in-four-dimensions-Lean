import YangMillsUniqueness.Geometry.GeometricRelativeCovariantCurvatureOverlap
import YangMillsUniqueness.Geometry.GeometricWeightedCurvatureOverlap

/-! Genuine scalar localization of the relative covariant Lp comparison.
The SAME scalar remains on both relative derivative classes. Only the
three lower error terms are contracted after applying the actual identity. -/
namespace YangMillsUniqueness.Geometry.WeightedRelativeLpComparison
noncomputable section
open MeasureTheory Spatial Gauge Set WeakCoulombAlignment
open scoped ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (w : C2ChartCoefficients.Window2) {a : Domain} (χ : ContDiffBump a)
local notation "μ" => w.sourceMeasure

def coefficientField (x : Domain) : CoefficientFiber rank→L[ℝ] CoefficientFiber rank :=
  χ (w.chart x) • ContinuousLinearMap.id ℝ (CoefficientFiber rank)

theorem coefficientField_continuousOn :
    ContinuousOn (coefficientField (rank := rank) w χ) w.chart.source :=
  (χ.continuous.continuousOn.comp w.chart.continuousOn (fun _ _=>mem_univ _)).smul continuousOn_const

def multiply : Lp (CoefficientFiber rank) 2 μ→L[ℝ] Lp (CoefficientFiber rank) 2 μ :=
  CompactChartOperator.multiplyL w.toWindow (coefficientField w χ) (coefficientField_continuousOn w χ) 2

theorem multiply_ae (C : Lp (CoefficientFiber rank) 2 μ) :
    multiply w χ C=ᵐ[μ] fun x=>χ (w.chart x) • C x :=
  CompactChartOperator.multiply_ae w.toWindow (coefficientField w χ) (coefficientField_continuousOn w χ) 2 C

local notation "Mχ" => multiply w χ
local notation "Nχ" => GeometricWeightedCurvatureOverlap.multiply w χ 4

theorem multiply_conjugate (Q : Lp (MatrixFiber rank) 2 μ)
    (hQ : ∀ᵐ x ∂μ,Q x*MatrixFiber.transpose (Q x)=1) (C : Lp (CoefficientFiber rank) 2 μ) :
    Mχ (FixedOrthogonalConjugation.coefficient Q hQ C)=
      FixedOrthogonalConjugation.coefficient Q hQ (Mχ C) := by
  apply Lp.ext
  filter_upwards [multiply_ae w χ (FixedOrthogonalConjugation.coefficient Q hQ C),
    FixedOrthogonalConjugation.coefficient_ae Q hQ C,
    FixedOrthogonalConjugation.coefficient_ae Q hQ (Mχ C),multiply_ae w χ C] with x hl hc hr hm
  rw [hl,hr,hc,hm]
  apply PiLp.ext
  intro k
  simp only [GaugeForcing.action_apply,PiLp.smul_apply,mul_smul_comm,smul_mul_assoc]

theorem multiply_bracket (b : Lp (CoefficientFiber rank) 4 μ) (F : Lp (MatrixFiber rank) 4 μ) :
    Mχ (WeakNeumannSolver.bracketL μ b F)=WeakNeumannSolver.bracketL μ b (Nχ F) := by
  apply Lp.ext
  filter_upwards [multiply_ae w χ (WeakNeumannSolver.bracketL μ b F),
    WeakNeumannSolver.bracketL_ae μ b F,WeakNeumannSolver.bracketL_ae μ b (Nχ F),
    GeometricWeightedCurvatureOverlap.multiply_ae w χ 4 F] with x hs hB hW hF
  rw [hs,hB,hW,hF]
  exact ((WeakNeumannSolver.coefficientBracketBilin (b x)).map_smul (χ (w.chart x)) (F x)).symm

theorem component_compat (C : Lp (CoefficientFiber rank) 2 μ)
    (F : Fin 4→Lp (MatrixFiber rank) 4 μ)
    (hF : ∀ k,F k=ᵐ[μ] GeometricRelativeCovariantCurvatureOverlap.coefficientComponent k C) (k : Fin 4) :
    Nχ (F k)=ᵐ[μ] GeometricRelativeCovariantCurvatureOverlap.coefficientComponent k (Mχ C) := by
  filter_upwards [GeometricWeightedCurvatureOverlap.multiply_ae w χ 4 (F k),hF k,
    GeometricRelativeCovariantCurvatureOverlap.coefficientComponent_ae k C,
    GeometricRelativeCovariantCurvatureOverlap.coefficientComponent_ae k (Mχ C),multiply_ae w χ C]
    with x hm hf hc hw hC
  rw [hm,hf,hc,hw,hC]
  rfl




private theorem error_sum_le
    (bL bR : Lp (CoefficientFiber rank) 4 μ)
    (FL FR H : Lp (MatrixFiber rank) 4 μ) (Cfour : Fin 4→Lp (MatrixFiber rank) 4 μ)
    (D : Lp (CoefficientFiber rank) 2 μ) :
    4*‖D‖^2+16*‖H‖^2*(∑ k : Fin 4,‖Nχ (Cfour k)‖^2)+
      16*‖bL‖^2*‖Nχ FL‖^2+16*‖bR‖^2*‖Nχ FR‖^2≤
    4*‖D‖^2+16*‖H‖^2*(∑ k : Fin 4,‖Cfour k‖^2)+
      16*‖bL‖^2*‖FL‖^2+16*‖bR‖^2*‖FR‖^2 := by
  have hsum : (∑ k : Fin 4,‖Nχ (Cfour k)‖^2)≤∑ k : Fin 4,‖Cfour k‖^2 :=
    Finset.sum_le_sum (fun k _=>pow_le_pow_left₀ (norm_nonneg _)
      (GeometricWeightedCurvatureOverlap.norm_multiply_le w χ 4 (Cfour k)) 2)
  have hs := mul_le_mul_of_nonneg_left hsum (show 0≤16*‖H‖^2 by positivity)
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (GeometricWeightedCurvatureOverlap.norm_multiply_le w χ 4 FL) 2)
    (show 0≤16*‖bL‖^2 by positivity)
  have hr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (GeometricWeightedCurvatureOverlap.norm_multiply_le w χ 4 FR) 2)
    (show 0≤16*‖bR‖^2 by positivity)
  linarith only [hs,hl,hr]

theorem norm_relative_sq_le
  (Q₀ Q₁ : Lp (MatrixFiber rank) 2 μ)
  (hQ₀ : ∀ᵐ x ∂μ,Q₀ x*MatrixFiber.transpose (Q₀ x)=1)
  (hQ₁ : ∀ᵐ x ∂μ,Q₁ x*MatrixFiber.transpose (Q₁ x)=1)
  (L₀ L₁ R₀ R₁ RL RR : Lp (CoefficientFiber rank) 2 μ)
  (bL bR : Lp (CoefficientFiber rank) 4 μ)
  (FL FR H : Lp (MatrixFiber rank) 4 μ) (Cfour : Fin 4→Lp (MatrixFiber rank) 4 μ)
    (hH : H=ᵐ[μ] fun x=>Q₁ x-Q₀ x)
    (hC : ∀ k,Cfour k=ᵐ[μ] GeometricRelativeCovariantCurvatureOverlap.coefficientComponent k L₁)
    (hR₀ : R₀=FixedOrthogonalConjugation.coefficient Q₀ hQ₀ L₀)
    (hR₁ : R₁=FixedOrthogonalConjugation.coefficient Q₁ hQ₁ L₁)
    (hL : L₀-L₁=RL+WeakNeumannSolver.bracketL μ bL FL)
    (hR : R₀-R₁=RR+WeakNeumannSolver.bracketL μ bR FR) :
    ‖Mχ RR‖^2≤4*‖Mχ RL‖^2+16*‖H‖^2*(∑ k : Fin 4,‖Cfour k‖^2)+
      16*‖bL‖^2*‖FL‖^2+16*‖bR‖^2*‖FR‖^2 :=
  (GeometricRelativeCovariantCurvatureOverlap.norm_relative_sq_le Q₀ Q₁ hQ₀ hQ₁
    (Mχ L₀) (Mχ L₁) (Mχ R₀) (Mχ R₁) (Mχ RL) (Mχ RR)
    bL bR (Nχ FL) (Nχ FR) H (fun k=>Nχ (Cfour k)) hH
    (component_compat w χ L₁ Cfour hC)
    ((congrArg Mχ hR₀).trans (multiply_conjugate w χ Q₀ hQ₀ L₀))
    ((congrArg Mχ hR₁).trans (multiply_conjugate w χ Q₁ hQ₁ L₁))
    (by rw [←map_sub,hL,map_add,multiply_bracket w χ])
    (by rw [←map_sub,hR,map_add,multiply_bracket w χ])).trans
      (error_sum_le w χ bL bR FL FR H Cfour (Mχ RL))

end
end YangMillsUniqueness.Geometry.WeightedRelativeLpComparison
