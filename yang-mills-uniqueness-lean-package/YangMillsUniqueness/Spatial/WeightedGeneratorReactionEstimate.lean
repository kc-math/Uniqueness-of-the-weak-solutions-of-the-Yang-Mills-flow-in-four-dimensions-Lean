import YangMillsUniqueness.Spatial.CurvatureGeneratorResidualEstimate

/-! A genuine compact scalar weight gives the cross-component generator
reaction an L4/L4/L2 bound and Young estimate. Only weighted agreement of
the second curvature is required, so a larger cutoff supplies its L4
class without presuming a full-ball temporal regularity estimate. -/
namespace YangMillsUniqueness.Spatial.WeightedGeneratorReactionEstimate
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (b : Domain) (r : ℝ) {a : Domain} (χ : ContDiffBump a)
  (w : GlobalSmoothScalarProduct.Data)
local notation "μ" => domainMeasure (ball b r)

def nativeData : BoundedScalarLpOperator.Data μ where
  value := w.scalar.value
  measurable := w.scalar.measurable.mono_measure Measure.restrict_le_self
  bound := w.scalar.bound
  nonneg := w.scalar.nonneg
  bounded := ae_restrict_of_ae w.scalar.bounded

def weighted (Y : Lp (MatrixFiber rank) 2 μ) : Lp (MatrixFiber rank) 2 μ :=
  BoundedScalarLpOperator.operator (nativeData b r w) 2 Y

theorem weighted_ae (Y : Lp (MatrixFiber rank) 2 μ) : weighted b r w Y =ᵐ[μ]
    fun x => w.scalar.value x • Y x := BoundedScalarLpOperator.operator_ae (nativeData b r w) 2 Y

theorem norm_weighted_le (Y : Lp (MatrixFiber rank) 2 μ) : ‖weighted b r w Y‖≤w.scalar.bound*‖Y‖ :=
  BoundedScalarLpOperator.norm_multiply_le (nativeData b r w) 2 Y

theorem weighted_pair (H K σ X : MatrixFiber rank) (c w : ℝ) (hK : c • K=c • H) :
    inner ℝ ⁅K,σ⁆ (c • (w • (c • X)))=c^2*w*inner ℝ ⁅H,σ⁆ X := by
  have he := congrArg (fun p : MatrixFiber rank => inner ℝ ⁅p,σ⁆ X) hK
  have hscaled (a b : MatrixFiber rank) : ⁅c • a,b⁆ = c • ⁅a,b⁆ := by
    simp only [Ring.lie_def,Reuse.real_smul_mul,Reuse.mul_real_smul,smul_sub]
  simp only [hscaled,real_inner_smul_left] at he
  simp only [real_inner_smul_right]
  calc
    _ = (c*w)*(c*inner ℝ ⁅K,σ⁆ X) := by ring
    _ = (c*w)*(c*inner ℝ ⁅H,σ⁆ X) := congrArg (fun y : ℝ => (c*w)*y) he
    _ = _ := by ring

variable (H Y : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
  (K s t : Lp (MatrixFiber rank) 4 (domainMeasure (ball b r)))
  (X : Domain → MatrixFiber rank)
  (hY : Y =ᵐ[domainMeasure (ball b r)] fun x => χ x • X x)
  (hK : (fun x => χ x • K x) =ᵐ[domainMeasure (ball b r)] fun x => χ x • H x)

def integrand (x : Domain) : ℝ := χ x^2*w.scalar.value x*inner ℝ ⁅H x,s x-t x⁆ (X x)

include hY hK in
theorem integrand_ae : (fun x => inner ℝ (CurvatureGeneratorResidualEstimate.bracket b r K (s-t) x)
    (SmoothBallMultiplier.multiply b r χ χ.continuous (weighted b r w Y) x)) =ᵐ[μ]
      integrand b r χ w H s t X := by
  filter_upwards [CurvatureGeneratorResidualEstimate.bracket_ae b r K (s-t),Lp.coeFn_sub s t,
    SmoothBallMultiplier.multiply_ae b r χ χ.continuous (weighted b r w Y),
    weighted_ae b r w Y,hY,hK] with x hb hσ hc hw hy hk
  rw [hb,hσ,hc,hw,hy]
  exact weighted_pair (H x) (K x) (s x-t x) (X x) (χ x) (w.scalar.value x) hk

include hY hK in
theorem integrable : Integrable (integrand b r χ w H s t X) μ :=
  (L2.integrable_inner (𝕜 := ℝ) (CurvatureGeneratorResidualEstimate.bracket b r K (s-t))
    (SmoothBallMultiplier.multiply b r χ χ.continuous (weighted b r w Y))).congr
      (integrand_ae b r χ w H Y K s t X hY hK)

include hY hK in
theorem integral_eq_inner : (∫ x,integrand b r χ w H s t X x ∂μ)=
    inner ℝ (CurvatureGeneratorResidualEstimate.bracket b r K (s-t))
      (SmoothBallMultiplier.multiply b r χ χ.continuous (weighted b r w Y)) :=
  (integral_congr_ae (EventuallyEq.symm (integrand_ae b r χ w H Y K s t X hY hK))).trans
    (L2.inner_def _ _).symm

include hY hK in
theorem norm_integral_le : ‖∫ x,integrand b r χ w H s t X x ∂μ‖≤
    2*w.scalar.bound*‖K‖*‖s-t‖*‖Y‖ := by
  rw [integral_eq_inner b r χ w H Y K s t X hY hK]
  apply (norm_inner_le_norm _ _).trans
  apply (mul_le_mul (CurvatureGeneratorResidualEstimate.norm_bracket_le b r K (s-t))
    ((CurvatureGeneratorResidualEstimate.norm_cutoff_le b r χ (weighted b r w Y)).trans
      (norm_weighted_le b r w Y)) (norm_nonneg _) (by positivity)).trans_eq
  ring

include hY hK in
theorem reaction_young {ε C : ℝ} (hε : 0<ε) (D : Lp (CoefficientFiber rank) 2 μ)
    (hσ : ‖s-t‖≤C*‖D‖) : ‖∫ x,integrand b r χ w H s t X x ∂μ‖≤
    ε*‖D‖^2+((w.scalar.bound*C)^2/ε)*‖K‖^2*‖Y‖^2 := by
  have hb := norm_integral_le b r χ w H Y K s t X hY hK
  calc
    _ ≤ (2*w.scalar.bound*C*‖K‖)*‖D‖*‖Y‖ := hb.trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ
        (mul_nonneg (mul_nonneg (by norm_num) w.scalar.nonneg) (norm_nonneg K)))
          (norm_nonneg Y)).trans_eq (by ring))
    _ ≤ ε*‖D‖^2+((2*w.scalar.bound*C*‖K‖)^2/(4*ε))*‖Y‖^2 := QuadraticAbsorption.young hε _ _ _
    _ = _ := by field_simp [ne_of_gt hε];ring

end
end YangMillsUniqueness.Spatial.WeightedGeneratorReactionEstimate
