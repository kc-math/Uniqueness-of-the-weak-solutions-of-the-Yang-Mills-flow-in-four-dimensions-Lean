import YangMillsUniqueness.Spatial.LocalizedNativeRateComparison

/-! Literal native integral and genuine integrability of the actual
localized covariant curl rate against EVERY global H1 test. The forcing
is only L2; all derivatives remain on the actual H1 test. -/
namespace YangMillsUniqueness.Spatial.NativeCurvatureRateIntegral
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment NativeCurvatureDualPairing
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (b : Domain) (r : ℝ)

theorem rotation_extend_ae (i j : Fin 4) (X : NativeOne rank b r) :
    rotation i j (extend2 b r X) =ᵐ[domainMeasure (ball b r)] fun x => rotationFiber i j (X x) := by
  filter_upwards [ae_restrict_of_ae (rotation_ae i j (extend2 b r X)),
    LpZeroExtension.extend_ae_restrict volume (ball b r) measurableSet_ball 2 X] with x hR hX
  exact hR.trans (congrArg (rotationFiber i j) hX)

theorem rotation_integrable (i j : Fin 4) (X : NativeOne rank b r)
    (Z : GlobalSobolevGraph.Gradient rank) :
    Integrable (fun x => inner ℝ (X x i) (Z x j)-inner ℝ (X x j) (Z x i)) (domainMeasure (ball b r)) := by
  apply ((L2.integrable_inner (𝕜 := ℝ) (rotation i j (extend2 b r X)) Z).mono_measure Measure.restrict_le_self).congr
  filter_upwards [rotation_extend_ae b r i j X] with x hx
  exact (congrArg (fun q : CoefficientFiber rank => inner ℝ q (Z x)) hx).trans
    (rotationFiber_inner i j (X x) (Z x))

theorem rotation_integral (i j : Fin 4) (X : NativeOne rank b r)
    (Z : GlobalSobolevGraph.Gradient rank) :
    inner ℝ (rotation i j (extend2 b r X)) Z=
      ∫ x,(inner ℝ (X x i) (Z x j)-inner ℝ (X x j) (Z x i)) ∂domainMeasure (ball b r) := by
  rw [L2.inner_def]
  have he : (fun x => inner ℝ (rotation i j (extend2 b r X) x) (Z x)) =ᵐ[volume]
      (ball b r).indicator (fun x => inner ℝ (X x i) (Z x j)-inner ℝ (X x j) (Z x i)) := by
    filter_upwards [rotation_ae i j (extend2 b r X),
      LpZeroExtensionLinear.map_ae volume (ball b r) measurableSet_ball 2 X] with x hR hX
    change extend2 b r X x=_ at hX
    rw [hR,hX]
    by_cases hx : x∈ball b r
    · rw [indicator_of_mem hx _,indicator_of_mem hx _]
      exact rotationFiber_inner i j (X x) (Z x)
    · rw [indicator_of_notMem hx _,indicator_of_notMem hx _,map_zero,inner_zero_left]
  rw [integral_congr_ae he,integral_indicator measurableSet_ball]
  rfl

variable (d : GlobalSmoothScalarProduct.Data) (a : NativeFour rank b r)

def test (z : GlobalSobolevGraph.Space rank) : GlobalSobolevGraph.Gradient rank :=
  GlobalCovariantTestDual.testL (extend4 b r a) (GlobalSobolevScalarOperator.operator d z)

theorem rate_integrable (i j : Fin 4) (X : NativeOne rank b r) (z : GlobalSobolevGraph.Space rank) :
    Integrable (fun x => inner ℝ (X x i) (test b r d a z x j)-inner ℝ (X x j) (test b r d a z x i))
      (domainMeasure (ball b r)) := rotation_integrable b r i j X _

theorem rate_integral (i j : Fin 4) (X : NativeOne rank b r) (z : GlobalSobolevGraph.Space rank) :
    LocalizedNativeRateComparison.rateL b r d a i j X z=
      ∫ x,(inner ℝ (X x i) (test b r d a z x j)-inner ℝ (X x j) (test b r d a z x i))
        ∂domainMeasure (ball b r) := rotation_integral b r i j X _

end
end YangMillsUniqueness.Spatial.NativeCurvatureRateIntegral
