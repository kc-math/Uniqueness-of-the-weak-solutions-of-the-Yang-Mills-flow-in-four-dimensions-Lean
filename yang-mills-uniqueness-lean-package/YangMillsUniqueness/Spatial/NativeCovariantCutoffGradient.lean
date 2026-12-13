import YangMillsUniqueness.Spatial.CompactNativeSobolevGraph
import YangMillsUniqueness.Spatial.NativeCurvatureDualPairing

/-! The actual supported H1 test has its SAME native covariant cutoff
gradient. The ordinary gradient is identified by weak uniqueness; only
the actual native L4 connection is zero extended as an Lp value. -/
namespace YangMillsUniqueness.Spatial.NativeCovariantCutoffGradient
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (b : Domain) (r : ℝ) {a : Domain} (φ : ContDiffBump a)
  (hφ : tsupport φ⊆ball b r)
  (A : Lp (CoefficientFiber rank) 4 (domainMeasure (ball b r)))
  (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
  (D C : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
  (hw : WeakGradient (ball b r) q D)
  (hC : C =ᵐ[domainMeasure (ball b r)] fun x => D x+WeakNeumannSolver.coefficientBracket (A x) (q x))
  (z : GlobalSobolevGraph.Space rank) (hz : GlobalSobolevGraph.value z =ᵐ[volume] fun x => φ x • q x)

include hφ hw hC hz in
theorem test_ae :
    GlobalCovariantTestDual.testL (NativeCurvatureDualPairing.extend4 b r A) z =ᵐ[
      domainMeasure (ball b r)] WeakCutoff.cutoffGradient φ q C := by
  have hD := CompactNativeSobolevGraph.gradient_of_value_ae φ hφ measurableSet_ball q D hw z hz
  filter_upwards [ae_restrict_of_ae (GlobalCovariantTestDual.testL_ae (NativeCurvatureDualPairing.extend4 b r A) z),
    ae_restrict_of_ae hD,ae_restrict_of_ae hz,
    LpZeroExtension.extend_ae_restrict volume (ball b r) measurableSet_ball 4 A,hC] with x ht hd hv ha hc
  change NativeCurvatureDualPairing.extend4 b r A x=A x at ha
  rw [ht,hd,hv,ha]
  apply PiLp.ext
  intro i
  simp only [PiLp.add_apply,WeakCutoff.cutoffGradient_apply,WeakNeumannSolver.coefficientBracket_apply,lie_smul]
  rw [hc]
  simp only [PiLp.add_apply,WeakNeumannSolver.coefficientBracket_apply,Ring.lie_def,
    Reuse.mul_real_smul,Reuse.real_smul_mul,smul_sub,smul_add]
  abel

end
end YangMillsUniqueness.Spatial.NativeCovariantCutoffGradient
