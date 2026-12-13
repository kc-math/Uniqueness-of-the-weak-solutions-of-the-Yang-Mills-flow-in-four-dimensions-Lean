import YangMillsUniqueness.Gauge.CurvatureTransfer
import YangMillsUniqueness.Gauge.ContinuousCurvatureTransfer
import YangMillsUniqueness.Spatial.CriticalMatrixProducts

/-! Genuine L2 curvature transfer from an L4 overlap discrepancy and
an actual L4 representative of the second curvature coefficient. The
orthogonal conjugations are the constructed L2 classes, and Holder
bounds preserve the exact difference and overlap error. -/
namespace YangMillsUniqueness.Gauge.LpCurvatureOverlapEstimate
noncomputable section
open MeasureTheory Geometry Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  convert Reuse.LpCommutator.holderTriple_double 2 using 1 <;> norm_num
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {rank : ℕ}

private def normClass {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1≤p)]
    (F : Lp E p μ) : Lp ℝ p μ := (Lp.memLp F).norm.toLp (fun x => ‖F x‖)

private theorem normClass_ae {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1≤p)]
    (F : Lp E p μ) : normClass F =ᵐ[μ] fun x => ‖F x‖ := MemLp.coeFn_toLp _

private theorem norm_normClass {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1≤p)]
    (F : Lp E p μ) : ‖normClass F‖=‖F‖ := by
  rw [normClass,Lp.norm_toLp,eLpNorm_norm F (Lp.aestronglyMeasurable F),Lp.norm_def]

private def normProduct (H F : Lp (MatrixFiber rank) 4 μ) : Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2 (normClass H) (normClass F)

private theorem normProduct_ae (H F : Lp (MatrixFiber rank) 4 μ) :
    normProduct H F =ᵐ[μ] fun x => ‖H x‖*‖F x‖ := by
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (normClass H) (normClass F),
    normClass_ae H,normClass_ae F] with x hp hh hf
  change normProduct H F x=_ at hp
  rw [hp,hh,hf]
  rfl

private theorem norm_normProduct_le (H F : Lp (MatrixFiber rank) 4 μ) :
    ‖normProduct H F‖≤‖H‖*‖F‖ := by
  have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (by norm_num)
    intro a b
    change ‖a*b‖ ≤ 1*‖a‖*‖b‖
    simpa only [one_mul] using norm_mul_le a b
  have he := (ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le (r := 2) (normClass H) (normClass F)
  rw [norm_normClass,norm_normClass] at he
  exact he.trans (by nlinarith [mul_nonneg (norm_nonneg H) (norm_nonneg F)])

variable (Q₁ Q₂ F₁ F₂ : Lp (MatrixFiber rank) 2 μ)
  (hQ₁ : ∀ᵐ x ∂μ,Q₁ x*MatrixFiber.transpose (Q₁ x)=1)
  (hQ₂ : ∀ᵐ x ∂μ,Q₂ x*MatrixFiber.transpose (Q₂ x)=1)
  (H Ffour : Lp (MatrixFiber rank) 4 μ)
  (hH : H =ᵐ[μ] fun x => Q₂ x-Q₁ x) (hF : Ffour =ᵐ[μ] F₂)

include hH hF in
theorem norm_curvature_difference_le :
    ‖ContinuousCurvatureTransfer.curvatureL2 Q₂ F₂ hQ₂-
      ContinuousCurvatureTransfer.curvatureL2 Q₁ F₁ hQ₁‖≤‖F₂-F₁‖+2*‖H‖*‖Ffour‖ := by
  let D := F₂-F₁
  let B : Lp ℝ 2 μ := normClass D+(2 : ℝ) • normProduct H Ffour
  have hpoint : ∀ᵐ x ∂μ,
      ‖(ContinuousCurvatureTransfer.curvatureL2 Q₂ F₂ hQ₂-
        ContinuousCurvatureTransfer.curvatureL2 Q₁ F₁ hQ₁ : Lp (MatrixFiber rank) 2 μ) x‖≤‖B x‖ := by
    filter_upwards [ContinuousCurvatureTransfer.curvatureL2_ae Q₁ F₁ hQ₁,
      ContinuousCurvatureTransfer.curvatureL2_ae Q₂ F₂ hQ₂,
      Lp.coeFn_sub (ContinuousCurvatureTransfer.curvatureL2 Q₂ F₂ hQ₂)
        (ContinuousCurvatureTransfer.curvatureL2 Q₁ F₁ hQ₁),
      hQ₁,hQ₂,hH,hF,Lp.coeFn_sub F₂ F₁,normClass_ae D,normProduct_ae H Ffour,
      Lp.coeFn_add (normClass D) ((2 : ℝ) • normProduct H Ffour),
      Lp.coeFn_smul (2 : ℝ) (normProduct H Ffour)] with x hc₁ hc₂ hz ho₁ ho₂ hh hf hd hD hP hB hs
    have hb : B x=‖F₂ x-F₁ x‖+2*(‖Q₂ x-Q₁ x‖*‖F₂ x‖) := by
      change (normClass D+(2 : ℝ) • normProduct H Ffour) x=_
      rw [hB]
      change normClass D x+((2 : ℝ) • normProduct H Ffour) x=_
      rw [hs]
      change normClass D x+2*normProduct H Ffour x=_
      rw [hD,hP,hh,hf]
      change ‖D x‖+2*(‖Q₂ x-Q₁ x‖*‖F₂ x‖)=_
      rw [hd]
      rfl
    rw [hz]
    change ‖ContinuousCurvatureTransfer.curvatureL2 Q₂ F₂ hQ₂ x-
      ContinuousCurvatureTransfer.curvatureL2 Q₁ F₁ hQ₁ x‖≤‖B x‖
    rw [hc₁,hc₂,hb,Real.norm_of_nonneg (by positivity)]
    simpa only [mul_assoc] using Gauge.norm_curvature_transfer_le (F₁ x) (F₂ x) (Q₁ x) (Q₂ x) ho₁ ho₂
  have he := Lp.norm_le_norm_of_ae_le hpoint
  calc
    _ ≤ ‖B‖ := he
    _ ≤ ‖normClass D‖+‖(2 : ℝ) • normProduct H Ffour‖ := norm_add_le _ _
    _ = ‖D‖+2*‖normProduct H Ffour‖ := by rw [norm_normClass,norm_smul];norm_num
    _ ≤ ‖F₂-F₁‖+2*‖H‖*‖Ffour‖ := by
      have hp := norm_normProduct_le H Ffour
      change ‖F₂-F₁‖+2*‖normProduct H Ffour‖≤_
      nlinarith

include hH hF in
theorem norm_sq_curvature_difference_le :
    ‖ContinuousCurvatureTransfer.curvatureL2 Q₂ F₂ hQ₂-
      ContinuousCurvatureTransfer.curvatureL2 Q₁ F₁ hQ₁‖^2≤2*‖F₂-F₁‖^2+8*‖H‖^2*‖Ffour‖^2 := by
  have hn := norm_curvature_difference_le Q₁ Q₂ F₁ F₂ hQ₁ hQ₂ H Ffour hH hF
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg (‖F₂-F₁‖-2*‖H‖*‖Ffour‖)]

end
end YangMillsUniqueness.Gauge.LpCurvatureOverlapEstimate
