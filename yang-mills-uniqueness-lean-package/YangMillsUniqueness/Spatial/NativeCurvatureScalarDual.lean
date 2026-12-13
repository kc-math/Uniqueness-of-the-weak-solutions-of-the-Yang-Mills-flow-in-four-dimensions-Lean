import YangMillsUniqueness.Spatial.NativeCurvatureDualPairing
import YangMillsUniqueness.Spatial.SupportedScalarTestGraph
import YangMillsUniqueness.Spatial.CovariantCompactScalarTesting
import YangMillsUniqueness.Spatial.WeakCurvatureTestPolynomial

/-! Exact scalar-test formulas for the actual native curvature and
covariant exterior rate in the supported H1 dual. Actual skewness gives
the correct commutator sign, and all spatial integrals are genuine. -/

namespace YangMillsUniqueness.Spatial.NativeCurvatureScalarDual
noncomputable section
open MeasureTheory Geometry Set Metric Filter WithLp
open WeakCoulombAlignment NativeCurvatureDualPairing
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem pointwise (a X : CoefficientFiber rank) (M : MatrixFiber rank)
    (h : ℝ) (d : Fin 4 → ℝ) (ha : ∀ m,MatrixFiber.transpose (a m)= -a m) (i j : Fin 4) :
    inner ℝ (rotationFiber i j X)
      (toLp 2 (fun m => d m • M)+WeakNeumannSolver.coefficientBracket a (h • M))=
      inner ℝ ((d j • X i-d i • X j)+(h • ⁅X i,a j⁆+h • ⁅a i,X j⁆)) M := by
  rw [rotationFiber_inner]
  change inner ℝ (X i) (d j • M+⁅a j,h • M⁆)-inner ℝ (X j) (d i • M+⁅a i,h • M⁆)=_
  rw [CovariantCompactScalarTesting.algebra _ _ _ _ _ (ha j),
    CovariantCompactScalarTesting.algebra _ _ _ _ _ (ha i)]
  have hs : ⁅X i,a j⁆= -⁅a j,X i⁆ := by
    simp only [Ring.lie_def]
    abel
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left,hs,inner_neg_left]
  ring

variable (b : Domain) (r : ℝ) (τ : GlobalSobolevGraph.Test) (M : MatrixFiber rank)
  (hs : tsupport τ.fn⊆ball b r)
local notation "μ" => domainMeasure (ball b r)
local notation "z" => SupportedScalarTestGraph.test τ M b r hs

theorem value_scalar (i j : Fin 4) (F : NativeCurvature rank b r) :
    valueL (rank := rank) b r i j F z=inner ℝ
      (CurvatureScalarTestForms.curvatureTest b r τ.fn τ.smooth.continuous i j F) M := by
  rw [valueL_apply,inner_extend,CurvatureScalarTestForms.curvatureTest_apply,
    CovariantCompactScalarTesting.inner_integral _
      (CurvatureScalarTestForms.curvatureTest_integrable b r τ.fn τ.smooth.continuous i j F) M]
  apply integral_congr_ae
  filter_upwards [CurvatureScalarTestForms.tensorCoefficient_ae b r i j F,
    ae_restrict_of_ae (SupportedScalarTestGraph.value_ae τ M b r hs)] with x hF hz
  rw [hF,hz,real_inner_smul_right,real_inner_smul_left]

def formula (a X : NativeOne rank b r) (i j : Fin 4) : MatrixFiber rank :=
  ((∫ x,testDerivative τ.fn x j • X x i ∂μ)-(∫ x,testDerivative τ.fn x i • X x j ∂μ))+
    ((∫ x,τ.fn x • ⁅X x i,a x j⁆ ∂μ)+(∫ x,τ.fn x • ⁅a x i,X x j⁆ ∂μ))

theorem rate_scalar (a : NativeFour rank b r) (a₂ X : NativeOne rank b r)
    (ha : a =ᵐ[μ] a₂) (hskew : ∀ᵐ x ∂μ,∀ m,MatrixFiber.transpose (a x m)= -a x m)
    (i j : Fin 4) : rateL b r a i j X z=inner ℝ (formula b r τ a₂ X i j) M := by
  let f := fun x => (testDerivative τ.fn x j • X x i-testDerivative τ.fn x i • X x j)+
    (τ.fn x • ⁅X x i,a₂ x j⁆+τ.fn x • ⁅a₂ x i,X x j⁆)
  have h₁ := CurvatureScalarTestForms.oneTest_integrable b r _
    (WeakCurvatureTestPolynomial.derivative_continuous τ.fn τ.smooth j) i X
  have h₂ := CurvatureScalarTestForms.oneTest_integrable b r _
    (WeakCurvatureTestPolynomial.derivative_continuous τ.fn τ.smooth i) j X
  have h₃ := CurvatureScalarTestForms.quadratic_integrable b r τ.fn τ.smooth.continuous i j X a₂
  have h₄ := CurvatureScalarTestForms.quadratic_integrable b r τ.fn τ.smooth.continuous i j a₂ X
  have hf : Integrable f μ := (h₁.sub h₂).add (h₃.add h₄)
  have hA : ∀ᵐ x ∂volume,x∈ball b r → a x=a₂ x := (ae_restrict_iff' measurableSet_ball).mp ha
  have hS : ∀ᵐ x ∂volume,x∈ball b r → ∀ m,MatrixFiber.transpose (a x m)= -a x m :=
    (ae_restrict_iff' measurableSet_ball).mp hskew
  rw [rateL_apply,L2.inner_def]
  have he : (fun x => inner ℝ (rotation i j (extend2 b r X) x)
      (GlobalCovariantTestDual.testL (extend4 b r a) (z).val x)) =ᵐ[volume]
      (ball b r).indicator (fun x => inner ℝ (f x) M) := by
    filter_upwards [rotation_ae i j (extend2 b r X),
      LpZeroExtensionLinear.map_ae volume (ball b r) measurableSet_ball 2 X,
      LpZeroExtensionLinear.map_ae volume (ball b r) measurableSet_ball 4 a,
      GlobalCovariantTestDual.testL_ae (extend4 b r a) (z).val,
      SupportedScalarTestGraph.value_ae τ M b r hs,
      SupportedScalarTestGraph.gradient_ae τ M b r hs,hA,hS] with x hR hX ha' hD hz hg hA hS
    change extend2 b r X x=_ at hX
    change extend4 b r a x=_ at ha'
    rw [hR,hX]
    by_cases hx : x∈ball b r
    · rw [indicator_of_mem hx _,indicator_of_mem hx _,hD]
      change inner ℝ (rotationFiber i j (X x))
        (SupportedGlobalSobolevGraph.gradient b r z x+
          WeakNeumannSolver.coefficientBracket (extend4 b r a x) (SupportedGlobalSobolevGraph.value b r z x))=_
      rw [ha',indicator_of_mem hx _,hz,hg]
      have hp := pointwise (a x) (X x) M (τ.fn x) (fun m => testDerivative τ.fn x m) (hS hx) i j
      rw [hA hx] at hp
      rw [hA hx]
      exact hp
    · rw [indicator_of_notMem hx _,map_zero,inner_zero_left,indicator_of_notMem hx _]
  rw [integral_congr_ae he,integral_indicator measurableSet_ball]
  change (∫ x,inner ℝ (f x) M ∂μ)=inner ℝ (formula b r τ a₂ X i j) M
  rw [←CovariantCompactScalarTesting.inner_integral f hf M]
  congr 1
  exact (integral_add (h₁.sub h₂) (h₃.add h₄)).trans
    (congrArg₂ (·+·) (integral_sub h₁ h₂) (integral_add h₃ h₄))

end
end YangMillsUniqueness.Spatial.NativeCurvatureScalarDual
