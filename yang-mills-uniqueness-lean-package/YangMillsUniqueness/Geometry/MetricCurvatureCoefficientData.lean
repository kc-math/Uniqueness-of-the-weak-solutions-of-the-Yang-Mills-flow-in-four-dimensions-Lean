import YangMillsUniqueness.Geometry.MetricCurvatureFluxCoefficients
import YangMillsUniqueness.Spatial.CompactSmoothScalarData
import YangMillsUniqueness.Spatial.LocalSmoothScalarMultiplier
import YangMillsUniqueness.Spatial.GlobalSobolevScalarOperator

/-! A genuine compact cutoff constructs globally smooth bounded
representatives of the actual volume-weighted double inverse metric.
All differentiated coefficient terms and pair symmetries are retained. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureCoefficientData
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) {a : Domain} (η : ContDiffBump a) (hη : tsupport η⊆(chartAt Domain p).target)

def field (i k j l : Fin 4) (x : Domain) : ℝ := η x*MetricCurvatureFluxCoefficients.coefficient p i k j l x

include hη in
theorem smooth (i k j l : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (field p η i k j l) :=
  LocalSmoothScalarMultiplier.smooth_smul_on_support (chartAt Domain p).open_target η.contDiff
    (MetricCurvatureFluxCoefficients.smooth p i k j l) hη

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem compact (i k j l : Fin 4) : HasCompactSupport (field p η i k j l) := η.hasCompactSupport.mul_right

def data (i k j l : Fin 4) : GlobalSmoothScalarProduct.Data :=
  CompactSmoothScalarData.data (field p η i k j l) (smooth p η hη i k j l) (compact p η i k j l)

theorem data_value (i k j l : Fin 4) : (data p η hη i k j l).scalar.value=field p η i k j l := rfl

theorem data_derivative {x : Domain} (hx : x∈(chartAt Domain p).target) (i k j l m : Fin 4) :
    ((data p η hη i k j l).derivative m).value x=
      testDerivative η x m*MetricCurvatureFluxCoefficients.coefficient p i k j l x+
        η x*MetricCurvatureFluxCoefficients.derivative p i k j l m x :=
  LocalSmoothScalarMultiplier.testDerivative_product (chartAt Domain p).open_target η.contDiff
    (MetricCurvatureFluxCoefficients.smooth p i k j l) hx m

include hη in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem transpose_pairs (i k j l : Fin 4) (x : Domain) : field p η i k j l x=field p η j l i k x := by
  by_cases hx : η x=0
  · simp only [field,hx,zero_mul]
  · have hxt : x∈tsupport η := subset_closure hx
    exact congrArg (fun c : ℝ => η x*c) (MetricCurvatureFluxCoefficients.transpose_pairs p (hη hxt) i k j l)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem pair_swap (i k j l : Fin 4) (x : Domain) : field p η i k j l x=field p η k i l j x :=
  congrArg (fun c : ℝ => η x*c) (MetricCurvatureFluxCoefficients.pair_swap p i k j l x)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem weighted_value {b : Domain} (χ : ContDiffBump b)
    (hχ : ∀ x∈tsupport χ,η x=1) (i k j l : Fin 4) (x : Domain) :
    χ x*field p η i k j l x=χ x*MetricCurvatureFluxCoefficients.coefficient p i k j l x := by
  by_cases hx : χ x=0
  · simp only [hx,zero_mul]
  · rw [field,hχ x (subset_closure hx),one_mul]

end
end YangMillsUniqueness.Geometry.MetricCurvatureCoefficientData
