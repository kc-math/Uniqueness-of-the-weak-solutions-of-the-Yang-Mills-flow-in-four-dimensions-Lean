import YangMillsUniqueness.Geometry.MetricWeightedCutoffDerivative
import YangMillsUniqueness.Spatial.NativeCovariantCutoffGradient
import YangMillsUniqueness.Spatial.LocalizedCurvatureDualPairing
import YangMillsUniqueness.Geometry.MetricPatchSubdomain

/-! Literal native covariant derivative of the actual metric H1 energy
test. Both cutoff factors and every derivative of the two inverse-metric
coefficients are retained. The selected H1 gradient is identified, not
assumed, from its actual native weak gradient and cutoff value. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureEnergyTest
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (parent : IntrinsicMetricPatch.Patch p) {b : Domain} {r : ℝ}
  (hBU : ball b r⊆parent.U) {a : Domain} (χ η : ContDiffBump a)
  (hχ : tsupport χ⊆ball b r) (hη : tsupport η⊆(chartAt Domain p).target)
  (hone : ∀ x∈tsupport χ,η x=1)

theorem operator_transpose (i k j l : Fin 4) (z : GlobalSobolevGraph.Space rank) :
    GlobalSobolevScalarOperator.operator (MetricCurvatureCoefficientData.data p η hη i k j l) z=
      GlobalSobolevScalarOperator.operator (MetricCurvatureCoefficientData.data p η hη j l i k) z := by
  apply CompactNativeSobolevGraph.global_eq_of_value_eq
  apply Lp.ext
  filter_upwards [GlobalSobolevScalarOperator.value_ae (MetricCurvatureCoefficientData.data p η hη i k j l) z,
    GlobalSobolevScalarOperator.value_ae (MetricCurvatureCoefficientData.data p η hη j l i k) z] with x h₁ h₂
  exact h₁.trans ((congrArg (fun c : ℝ => c • GlobalSobolevGraph.value z x)
    (MetricCurvatureCoefficientData.transpose_pairs p η hη i k j l x)).trans h₂.symm)

variable (A : Lp (CoefficientFiber rank) 4 (domainMeasure (ball b r)))
  (F : Fin 4 → Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
  (D C : Fin 4 → Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
  (hw : ∀ i k,WeakGradient (ball b r) (F i k) (D i k))
  (hC : ∀ i k,C i k =ᵐ[domainMeasure (ball b r)] fun x => D i k x+WeakNeumannSolver.coefficientBracket (A x) (F i k x))
  (Z : Fin 4 → Fin 4 → GlobalSobolevGraph.Space rank)
  (hZ : ∀ i k,GlobalSobolevGraph.value (Z i k) =ᵐ[volume] fun x => χ x • F i k x)

def weightedTest (i k j l : Fin 4) : GlobalSobolevGraph.Space rank :=
  GlobalSobolevScalarOperator.operator (MetricCurvatureCoefficientData.data p η hη i k j l) (Z i k)

include hBU hχ hone hw hC hZ in
theorem covariant_test_ae (i k j l : Fin 4) :
    GlobalCovariantTestDual.testL (NativeCurvatureDualPairing.extend4 b r A)
      (GlobalSobolevScalarOperator.operator (BumpScalarProductData.data χ) (weightedTest η hη Z i k j l)) =ᵐ[
        domainMeasure (ball b r)] fun x => WithLp.toLp 2 (fun m : Fin 4 =>
      (2*χ x*testDerivative χ x m) • (MetricCurvatureFluxCoefficients.coefficient p i k j l x • F i k x)+
        χ x^2 • (MetricCurvatureFluxCoefficients.derivative p i k j l m x • F i k x+
          MetricCurvatureFluxCoefficients.coefficient p i k j l x • C i k x m)) := by
  let w := MetricCurvatureCoefficientData.data p η hη i k j l
  let aG := NativeCurvatureDualPairing.extend4 b r A
  let z₁ := GlobalSobolevScalarOperator.operator (rank := rank) w (Z i k)
  have hb := NativeCovariantCutoffGradient.test_ae b r χ hχ A (F i k) (D i k) (C i k)
    (hw i k) (hC i k) (Z i k) (hZ i k)
  filter_upwards [ae_restrict_of_ae (LocalizedCurvatureDualPairing.test_product_ae (BumpScalarProductData.data χ) aG z₁),
    ae_restrict_of_ae (LocalizedCurvatureDualPairing.test_product_ae w aG (Z i k)),
    ae_restrict_of_ae (GlobalSobolevScalarOperator.value_ae w (Z i k)),
    ae_restrict_of_ae (hZ i k),hb,self_mem_ae_restrict measurableSet_ball] with x ho hi hv hz hb hx
  change GlobalCovariantTestDual.testL aG (GlobalSobolevScalarOperator.operator (BumpScalarProductData.data χ) z₁) x=_
  rw [ho]
  apply PiLp.ext
  intro m
  simp only [WeakCutoff.cutoffGradient_apply,PiLp.toLp_apply]
  rw [hv,hi]
  simp only [WeakCutoff.cutoffGradient_apply]
  rw [hz,hb]
  simp only [WeakCutoff.cutoffGradient_apply]
  exact MetricWeightedCutoffDerivative.square_product_algebra (F i k x) (C i k x m)
    (χ x) (testDerivative χ x m)
    (MetricCurvatureCoefficientData.field p η i k j l x)
    (testDerivative (MetricCurvatureCoefficientData.field p η i k j l) x m)
    (MetricCurvatureFluxCoefficients.coefficient p i k j l x)
    (MetricCurvatureFluxCoefficients.derivative p i k j l m x)
    (MetricCurvatureCoefficientData.weighted_value p η χ hone i k j l x)
    (MetricWeightedCutoffDerivative.weighted_derivative p χ η hη hone (parent.patch_target (hBU hx)) i k j l m)

end
end YangMillsUniqueness.Geometry.MetricCurvatureEnergyTest
