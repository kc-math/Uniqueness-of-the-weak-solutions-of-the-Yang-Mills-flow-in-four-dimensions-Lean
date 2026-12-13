import YangMillsUniqueness.Spatial.NativeCurvatureGeneratorDual
import YangMillsUniqueness.Spatial.NativeCurvatureScalarDual
import YangMillsUniqueness.Spatial.SupportedScalarTestTotality

/-! A literal weak covariant curl identity identifies the actual native
H1-dual rate with the bounded curvature-generator commutator. Compact
scalar tests, genuine integrabilities and actual supported H1 density
justify the full test class. -/
namespace YangMillsUniqueness.Spatial.WeakCovariantCurlDual
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open NativeCurvatureDualPairing
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (b : Domain) (r : ℝ)
local notation "μ" => domainMeasure (ball b r)

def curlValue (a : NativeOne rank b r) (F : NativeCurvature rank b r)
    (s : Lp (MatrixFiber rank) 2 μ) (X : NativeOne rank b r) (x : Domain) : HilbertCurvature.TensorFiber rank :=
  WithLp.toLp 2 (fun i : Fin 4 => WithLp.toLp 2 (fun j : Fin 4 =>
    ⁅F x i j,s x⁆-⁅a x i,X x j⁆+⁅a x j,X x i⁆))

theorem commutator (hr : 0<r) (a₄ : NativeFour rank b r) (a : NativeOne rank b r)
    (F : NativeCurvature rank b r) (s : Lp (MatrixFiber rank) 2 μ) (s₄ : Lp (MatrixFiber rank) 4 μ)
    (X : NativeOne rank b r) (ha : a₄ =ᵐ[μ] a) (hs : s₄ =ᵐ[μ] s)
    (hskew : ∀ᵐ x ∂μ,∀ k,MatrixFiber.transpose (a₄ x k)= -a₄ x k)
    (hc : WeakExterior.WeakCurl (ball b r) X (curlValue b r a F s X)) (i j : Fin 4) :
    NativeCurvatureDualPairing.rateL b r a₄ i j X=
      NativeCurvatureGeneratorDual.native b r (CurvatureScalarTestForms.tensorCoefficient b r i j F) s₄ := by
  refine SupportedScalarTestTotality.eq_of_scalar b r _ _ ?_ hr
  intro τ M hτ
  have hC := hc τ.fn τ.smooth τ.compact hτ i j
  have h₃ := CurvatureScalarTestForms.quadratic_integrable b r τ.fn τ.smooth.continuous i j X a
  have h₄ := CurvatureScalarTestForms.quadratic_integrable b r τ.fn τ.smooth.continuous i j a X
  have hF : Integrable (fun x => τ.fn x • ⁅F x i j,s x⁆) μ := by
    apply (CurvatureScalarTestForms.matrixBracket_integrable b r τ.fn τ.smooth.continuous
      (CurvatureScalarTestForms.tensorCoefficient b r i j F) s).congr
    filter_upwards [CurvatureScalarTestForms.tensorCoefficient_ae b r i j F] with x hx
    exact congrArg (fun f : MatrixFiber rank => τ.fn x • ⁅f,s x⁆) hx
  have heC : (∫ x,τ.fn x • curlValue b r a F s X x i j ∂μ)=
      (∫ x,τ.fn x • ⁅F x i j,s x⁆ ∂μ)-(∫ x,τ.fn x • ⁅a x i,X x j⁆ ∂μ)-
        ∫ x,τ.fn x • ⁅X x i,a x j⁆ ∂μ := by
    have he : (fun x => τ.fn x • curlValue b r a F s X x i j) =ᵐ[μ]
        fun x => (τ.fn x • ⁅F x i j,s x⁆-τ.fn x • ⁅a x i,X x j⁆)-τ.fn x • ⁅X x i,a x j⁆ := by
      exact Eventually.of_forall fun x => by
        have hsk : ⁅a x j,X x i⁆= -⁅X x i,a x j⁆ := by
          simp only [Ring.lie_def]
          abel
        simp only [curlValue,PiLp.toLp_apply,smul_add,smul_sub]
        rw [hsk,smul_neg]
        abel
    exact (integral_congr_ae he).trans ((integral_sub (hF.sub h₄) h₃).trans
      (congrArg (fun x : MatrixFiber rank => x-∫ y,τ.fn y • ⁅X y i,a y j⁆ ∂μ) (integral_sub hF h₄)))
  have he : NativeCurvatureScalarDual.formula b r τ a X i j=∫ x,τ.fn x • ⁅F x i j,s x⁆ ∂μ := by
    change ((∫ x,testDerivative τ.fn x j • X x i ∂μ)-(∫ x,testDerivative τ.fn x i • X x j ∂μ))+
      ((∫ x,τ.fn x • ⁅X x i,a x j⁆ ∂μ)+(∫ x,τ.fn x • ⁅a x i,X x j⁆ ∂μ))=_
    calc
      _ = -((∫ x,testDerivative τ.fn x i • X x j ∂μ)-(∫ x,testDerivative τ.fn x j • X x i ∂μ))+
        ((∫ x,τ.fn x • ⁅X x i,a x j⁆ ∂μ)+(∫ x,τ.fn x • ⁅a x i,X x j⁆ ∂μ)) := by abel
      _ = (∫ x,τ.fn x • curlValue b r a F s X x i j ∂μ)+
        ((∫ x,τ.fn x • ⁅X x i,a x j⁆ ∂μ)+(∫ x,τ.fn x • ⁅a x i,X x j⁆ ∂μ)) := by
        rw [hC.2.2.2,neg_neg]
      _ = _ := by rw [heC]; abel
  calc
    _ = inner ℝ (NativeCurvatureScalarDual.formula b r τ a X i j) M :=
      NativeCurvatureScalarDual.rate_scalar b r τ M hτ a₄ a X ha hskew i j
    _ = inner ℝ (∫ x,τ.fn x • ⁅F x i j,s x⁆ ∂μ) M := congrArg (fun f : MatrixFiber rank => inner ℝ f M) he
    _ = ∫ x,τ.fn x*inner ℝ ⁅F x i j,s x⁆ M ∂μ := by
      rw [CovariantCompactScalarTesting.inner_integral _ hF M]
      simp only [real_inner_smul_left]
    _ = _ := by
      rw [NativeCurvatureGeneratorDual.native_scalar]
      apply integral_congr_ae
      filter_upwards [CurvatureScalarTestForms.tensorCoefficient_ae b r i j F,hs] with x hF hs
      rw [hF,hs]

end
end YangMillsUniqueness.Spatial.WeakCovariantCurlDual
