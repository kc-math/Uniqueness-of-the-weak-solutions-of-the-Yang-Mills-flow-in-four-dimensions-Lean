import YangMillsUniqueness.Spatial.CurvatureGeneratorCancellation
import YangMillsUniqueness.Spatial.SmoothBallMultiplier
import YangMillsUniqueness.Analysis.QuadraticAbsorption
import YangMillsUniqueness.Spatial.BumpScalarProductData

/-! Actual critical L4/L4/L2 control of the remaining generator-energy
term. Only the weighted curvature representative must agree, allowing a
genuine larger cutoff to supply its local L4 time norm. -/
namespace YangMillsUniqueness.Spatial.CurvatureGeneratorResidualEstimate
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  convert Reuse.LpCommutator.holderTriple_double 2 using 1 <;> norm_num
variable {rank : ℕ} (b : Domain) (r : ℝ) {a : Domain} (φ : ContDiffBump a)

def bracket (K σ : Lp (MatrixFiber rank) 4 (domainMeasure (ball b r))) : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)) :=
  (Reuse.realCommutator (V := MatrixFiber rank)).holderL (domainMeasure (ball b r)) 4 4 2 K σ

theorem bracket_ae (K σ : Lp (MatrixFiber rank) 4 (domainMeasure (ball b r))) : bracket (rank := rank) b r K σ =ᵐ[(domainMeasure (ball b r))] fun x => ⁅K x,σ x⁆ :=
  (Reuse.realCommutator (V := MatrixFiber rank)).coeFn_holder K σ

theorem norm_bracket_le (K σ : Lp (MatrixFiber rank) 4 (domainMeasure (ball b r))) : ‖bracket (rank := rank) b r K σ‖≤2*‖K‖*‖σ‖ := by
  have hB : ‖Reuse.realCommutator (V := MatrixFiber rank)‖≤2 :=
    ContinuousLinearMap.opNorm_le_bound₂ _ (by norm_num) Reuse.LpCommutator.norm_commutator_le
  exact ((Reuse.realCommutator (V := MatrixFiber rank)).norm_holder_apply_apply_le (r := (2 : ℝ≥0∞)) K σ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (norm_nonneg K)) (norm_nonneg σ))

theorem norm_cutoff_le (Y : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))) : ‖SmoothBallMultiplier.multiply (V := MatrixFiber rank) b r φ φ.continuous Y‖≤‖Y‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [SmoothBallMultiplier.multiply_ae (V := MatrixFiber rank) b r φ φ.continuous Y] with x hx
  rw [hx,norm_smul]
  exact (mul_le_mul_of_nonneg_right (BumpScalarProductData.scalar_le φ x) (norm_nonneg _)).trans_eq (one_mul _)

theorem weighted_pair (F H K s t : MatrixFiber rank) (c : ℝ) (hK : c • K=c • H) :
    inner ℝ ⁅K,s-t⁆ (c • (c • (F-H)))=c^2*inner ℝ ⁅H,s-t⁆ (F-H) := by
  have he := congrArg (fun p : MatrixFiber rank => inner ℝ ⁅p,s-t⁆ (F-H)) hK
  have hscaled (a b : MatrixFiber rank) : ⁅c • a,b⁆ = c • ⁅a,b⁆ := by
    simp only [Ring.lie_def,Reuse.real_smul_mul,Reuse.mul_real_smul,smul_sub]
  simp only [hscaled,real_inner_smul_left] at he
  simp only [smul_smul,real_inner_smul_right]
  calc
    _ = c*(c*inner ℝ ⁅K,s-t⁆ (F-H)) := by ring
    _ = c*(c*inner ℝ ⁅H,s-t⁆ (F-H)) := congrArg (fun x : ℝ => c*x) he
    _ = _ := by ring

variable (F H Y : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))) (s t K : Lp (MatrixFiber rank) 4 (domainMeasure (ball b r)))
  (hY : Y =ᵐ[(domainMeasure (ball b r))] fun x => φ x • (F x-H x))
  (hK : (fun x => φ x • K x) =ᵐ[(domainMeasure (ball b r))] fun x => φ x • H x)

include hY hK in
theorem integrand_ae :
    (fun x : Domain => inner ℝ (bracket (rank := rank) b r K (s-t) x) (SmoothBallMultiplier.multiply (V := MatrixFiber rank) b r φ φ.continuous Y x)) =ᵐ[(domainMeasure (ball b r))]
      CurvatureGeneratorCancellation.residual (rank := rank) b r (BumpScalarProductData.data φ) F H s t := by
  filter_upwards [bracket_ae b r K (s-t),Lp.coeFn_sub s t,
    SmoothBallMultiplier.multiply_ae (V := MatrixFiber rank) b r φ φ.continuous Y,hY,hK] with x hb hσ hc hy hk
  exact (congrArg₂ (fun p q : MatrixFiber rank => inner ℝ p q)
    (hb.trans (congrArg (fun q : MatrixFiber rank => ⁅K x,q⁆) hσ))
    (hc.trans (congrArg (fun q : MatrixFiber rank => φ x • q) hy))).trans
      (weighted_pair (F x) (H x) (K x) (s x) (t x) (φ x) hk)

include hY hK in
theorem residual_integrable :
    Integrable (CurvatureGeneratorCancellation.residual (rank := rank) b r (BumpScalarProductData.data φ) F H s t) (domainMeasure (ball b r)) :=
  (L2.integrable_inner (𝕜 := ℝ) (bracket (rank := rank) b r K (s-t)) (SmoothBallMultiplier.multiply (V := MatrixFiber rank) b r φ φ.continuous Y)).congr
    (integrand_ae b r φ F H Y s t K hY hK)

include hY hK in
theorem residual_eq_inner :
    (∫ x,CurvatureGeneratorCancellation.residual (rank := rank) b r (BumpScalarProductData.data φ) F H s t x ∂(domainMeasure (ball b r)))=
      inner ℝ (bracket (rank := rank) b r K (s-t)) (SmoothBallMultiplier.multiply (V := MatrixFiber rank) b r φ φ.continuous Y) :=
  (integral_congr_ae (EventuallyEq.symm (integrand_ae b r φ F H Y s t K hY hK))).trans (L2.inner_def _ _).symm

include hY hK in
theorem norm_residual_le :
    ‖∫ x,CurvatureGeneratorCancellation.residual (rank := rank) b r (BumpScalarProductData.data φ) F H s t x ∂(domainMeasure (ball b r))‖≤
      2*‖K‖*‖s-t‖*‖Y‖ := by
  rw [residual_eq_inner b r φ F H Y s t K hY hK]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (norm_bracket_le b r K (s-t)) (norm_cutoff_le b r φ Y)
    (norm_nonneg _) (by positivity))

include hY hK in
theorem residual_young {ε C : ℝ} (hε : 0<ε) (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
    (hσ : ‖s-t‖≤C*‖D‖) :
    ‖∫ x,CurvatureGeneratorCancellation.residual (rank := rank) b r (BumpScalarProductData.data φ) F H s t x ∂(domainMeasure (ball b r))‖≤
      ε*‖D‖^2+(C^2/ε)*‖K‖^2*‖Y‖^2 := by
  have hb := norm_residual_le b r φ F H Y s t K hY hK
  calc
    _ ≤ (2*C*‖K‖)*‖D‖*‖Y‖ := hb.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hσ (by positivity)) (norm_nonneg Y)).trans_eq (by ring))
    _ ≤ ε*‖D‖^2+((2*C*‖K‖)^2/(4*ε))*‖Y‖^2 := QuadraticAbsorption.young hε _ _ _
    _ = _ := by field_simp [ne_of_gt hε];ring

end
end YangMillsUniqueness.Spatial.CurvatureGeneratorResidualEstimate
