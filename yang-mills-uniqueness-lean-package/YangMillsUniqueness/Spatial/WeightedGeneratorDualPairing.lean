import YangMillsUniqueness.Spatial.NativeCurvatureGeneratorDual
import YangMillsUniqueness.Spatial.LocalizedCurvatureDualPairing

/-! The actual weighted H1 test identifies each cross-component
generator pairing with a genuine native integral. Both cutoff factors
are derived from its value; no smoothness or time derivative of the
constructed gauge, and no skewness premise, is needed here. -/
namespace YangMillsUniqueness.Spatial.WeightedGeneratorDualPairing
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open NativeCurvatureDualPairing
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (b : Domain) (r : ℝ)
  (d w : GlobalSmoothScalarProduct.Data) (hd : tsupport d.scalar.value⊆ball b r)
  (F H : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
  (s t : Lp (MatrixFiber rank) 4 (domainMeasure (ball b r)))
  (X : Domain → MatrixFiber rank) (z : GlobalSobolevGraph.Space rank)
  (hz : GlobalSobolevGraph.value z =ᵐ[domainMeasure (ball b r)] fun x => d.scalar.value x • X x)
local notation "μ" => domainMeasure (ball b r)
local notation "z₁" => GlobalSobolevScalarOperator.operator (rank := rank) w z
local notation "z₂" => GlobalSobolevScalarOperator.supportedOperator (rank := rank) d b r (hd.trans ball_subset_closedBall) z₁

def integrand (x : Domain) : ℝ := d.scalar.value x^2*w.scalar.value x*
  (inner ℝ ⁅F x,s x⁆ (X x)-inner ℝ ⁅H x,t x⁆ (X x))

def pairing : ℝ :=
  (LocalizedCurvatureDualPairing.localization (rank := rank) b r d hd (NativeCurvatureGeneratorDual.native b r F s)-
    LocalizedCurvatureDualPairing.localization (rank := rank) b r d hd (NativeCurvatureGeneratorDual.native b r H t)) z₁

include hz in
theorem test_value : GlobalSobolevGraph.value (z₂).val =ᵐ[μ]
    fun x => (d.scalar.value x^2*w.scalar.value x) • X x := by
  filter_upwards [ae_restrict_of_ae (GlobalSobolevScalarOperator.value_ae d z₁),
    ae_restrict_of_ae (GlobalSobolevScalarOperator.value_ae w z),hz] with x ho hi hv
  change GlobalSobolevGraph.value (GlobalSobolevScalarOperator.operator d z₁) x=_
  change GlobalSobolevGraph.value (GlobalSobolevScalarOperator.operator d z₁) x=_ at ho
  rw [ho,hi,hv,smul_smul,smul_smul]
  congr 1
  ring

def singleIntegrand (x : Domain) : ℝ := d.scalar.value x^2*w.scalar.value x*inner ℝ ⁅F x,s x⁆ (X x)

def singlePairing : ℝ :=
  LocalizedCurvatureDualPairing.localization (rank := rank) b r d hd (NativeCurvatureGeneratorDual.native b r F s) z₁

include hz in
theorem single_ae : (fun x => inner ℝ (F x)
    ⁅GlobalSobolevGraph.value (z₂).val x,MatrixFiber.transpose (s x)⁆) =ᵐ[μ]
      singleIntegrand b r d w F s X := by
  filter_upwards [test_value b r d w hd X z hz] with x hv
  rw [hv,←CoulombDriftPairing.inner_commutator_test,real_inner_smul_right]
  rfl

include hd hz in
theorem single_integrable : Integrable (singleIntegrand b r d w F s X) μ :=
  (NativeCurvatureGeneratorDual.native_integrable b r F s z₂).congr
    (single_ae b r d w hd F s X z hz)

include hz in
theorem single_eq_integral : singlePairing b r d w hd F s z=
    ∫ x,singleIntegrand b r d w F s X x ∂μ :=
  (NativeCurvatureGeneratorDual.native_integral b r F s z₂).trans
    (integral_congr_ae (single_ae b r d w hd F s X z hz))

include hz in
theorem integrand_ae : (fun x =>
    inner ℝ (F x) ⁅GlobalSobolevGraph.value (z₂).val x,MatrixFiber.transpose (s x)⁆-
      inner ℝ (H x) ⁅GlobalSobolevGraph.value (z₂).val x,MatrixFiber.transpose (t x)⁆) =ᵐ[μ]
        integrand b r d w F H s t X := by
  filter_upwards [test_value b r d w hd X z hz] with x hv
  rw [hv,←CoulombDriftPairing.inner_commutator_test,←CoulombDriftPairing.inner_commutator_test]
  simp only [real_inner_smul_right,integrand]
  ring

include hd hz in
theorem integrable : Integrable (integrand b r d w F H s t X) μ :=
  ((NativeCurvatureGeneratorDual.native_integrable b r F s z₂).sub
    (NativeCurvatureGeneratorDual.native_integrable b r H t z₂)).congr
      (integrand_ae b r d w hd F H s t X z hz)

include hz in
theorem pairing_eq_integral : pairing b r d w hd F H s t z=
    ∫ x,integrand b r d w F H s t X x ∂μ := by
  change NativeCurvatureGeneratorDual.native b r F s z₂-NativeCurvatureGeneratorDual.native b r H t z₂=_
  exact (congrArg₂ (fun a b : ℝ => a-b)
    (NativeCurvatureGeneratorDual.native_integral b r F s z₂)
    (NativeCurvatureGeneratorDual.native_integral b r H t z₂)).trans
      ((integral_sub (NativeCurvatureGeneratorDual.native_integrable b r F s z₂)
        (NativeCurvatureGeneratorDual.native_integrable b r H t z₂)).symm.trans
          (integral_congr_ae (integrand_ae b r d w hd F H s t X z hz)))

end
end YangMillsUniqueness.Spatial.WeightedGeneratorDualPairing
