import YangMillsUniqueness.Geometry.MetricCurvatureEnergyTest
import YangMillsUniqueness.Geometry.MetricCurvatureFlux
import YangMillsUniqueness.Spatial.NativeCurvatureRateIntegral

/-! The actual finite H1 metric energy test differentiates to the SAME
metric flux gradient and the exact cutoff term. Its actual curl rate is
a genuine native integral with only L2 forcing. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureEnergyFlux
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

variable (A : Lp (CoefficientFiber rank) 4 (domainMeasure (ball b r)))
  (F : Fin 4 → Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
  (D C : Fin 4 → Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
  (hw : ∀ i k,WeakGradient (ball b r) (F i k) (D i k))
  (hC : ∀ i k,C i k =ᵐ[domainMeasure (ball b r)] fun x => D i k x+WeakNeumannSolver.coefficientBracket (A x) (F i k x))
  (Z : Fin 4 → Fin 4 → GlobalSobolevGraph.Space rank)
  (hZ : ∀ i k,GlobalSobolevGraph.value (Z i k) =ᵐ[volume] fun x => χ x • F i k x)

local notation "s" => MetricPatchSubdomain.patch parent isOpen_ball hBU
abbrev Pair := Fin 4×Fin 4

def energyTest (j l : Fin 4) : GlobalSobolevGraph.Space rank :=
  ∑ z : Pair,MetricCurvatureEnergyTest.weightedTest η hη Z z.1 z.2 j l

def covariantTest (j l : Fin 4) : GlobalSobolevGraph.Gradient rank :=
  NativeCurvatureRateIntegral.test b r (BumpScalarProductData.data χ) A (energyTest η hη Z j l)

include hχ hone hw hC hZ in
theorem covariant_test_ae (j l : Fin 4) : covariantTest χ η hη A Z j l =ᵐ[
    domainMeasure (ball b r)] fun x => WithLp.toLp 2 (fun m : Fin 4 =>
      (2*χ x*testDerivative χ x m) • MetricCurvatureFlux.flux s F j l x+
        χ x^2 • MetricCurvatureFlux.fluxGradient s F C j l x m) := by
  let L := (GlobalCovariantTestDual.testL (NativeCurvatureDualPairing.extend4 b r A)).comp
    (GlobalSobolevScalarOperator.operator (rank := rank) (BumpScalarProductData.data χ))
  let z₁ := fun z : Pair => MetricCurvatureEnergyTest.weightedTest η hη Z z.1 z.2 j l
  have hsum : covariantTest χ η hη A Z j l=∑ z : Pair,L (z₁ z) := map_sum L _ _
  rw [hsum]
  filter_upwards [ae_restrict_of_ae (HilbertArrayLp.lp_sum_ae (volume : Measure Domain) 2 Finset.univ (fun z : Pair => L (z₁ z))),
    ae_all_iff.mpr (fun z : Pair => MetricCurvatureEnergyTest.covariant_test_ae parent hBU χ η hχ hη hone A F D C hw hC Z hZ z.1 z.2 j l),
    MetricCurvatureFlux.flux_ae s F j l,MetricCurvatureFlux.fluxGradient_ae s F C j l] with x hs hz hF hC
  rw [hs]
  apply PiLp.ext
  intro m
  have hp : (∑ z : Pair,L (z₁ z) x) m=∑ z : Pair,L (z₁ z) x m :=
    map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) m) (fun z => L (z₁ z) x) Finset.univ
  rw [hp]
  calc
    _ = ∑ z : Pair,((2*χ x*testDerivative χ x m) •
        (MetricCurvatureFluxCoefficients.coefficient p z.1 z.2 j l x • F z.1 z.2 x)+
      χ x^2 • (MetricCurvatureFluxCoefficients.derivative p z.1 z.2 j l m x • F z.1 z.2 x+
        MetricCurvatureFluxCoefficients.coefficient p z.1 z.2 j l x • C z.1 z.2 x m)) :=
      Finset.sum_congr rfl (fun z _ => congrArg (fun C : CoefficientFiber rank => C m) (hz z))
    _ = (2*χ x*testDerivative χ x m) • MetricCurvatureFlux.flux s F j l x+
        χ x^2 • MetricCurvatureFlux.fluxGradient s F C j l x m := by
      rw [hF,hC m,Finset.smul_sum,Finset.smul_sum,←Finset.sum_add_distrib]
    _ = _ := rfl

variable (X : NativeCurvatureDualPairing.NativeOne rank b r)

def pairedRate : ℝ := ∑ z : Pair,LocalizedNativeRateComparison.rateL b r (BumpScalarProductData.data χ) A z.1 z.2 X
  (energyTest η hη Z z.1 z.2)

def integrand (x : Domain) : ℝ := ∑ z : Pair,
  (inner ℝ (X x z.1) (covariantTest χ η hη A Z z.1 z.2 x z.2)-
    inner ℝ (X x z.2) (covariantTest χ η hη A Z z.1 z.2 x z.1))

theorem integrand_integrable : Integrable (integrand χ η hη A Z X) (domainMeasure (ball b r)) :=
  integrable_finsetSum Finset.univ (fun z _ => NativeCurvatureRateIntegral.rate_integrable b r (BumpScalarProductData.data χ)
    A z.1 z.2 X (energyTest η hη Z z.1 z.2))

theorem pairedRate_eq_integral : pairedRate χ η hη A Z X=∫ x,integrand χ η hη A Z X x ∂domainMeasure (ball b r) := by
  calc
    _ = ∑ z : Pair,∫ x,(inner ℝ (X x z.1) (covariantTest χ η hη A Z z.1 z.2 x z.2)-
        inner ℝ (X x z.2) (covariantTest χ η hη A Z z.1 z.2 x z.1)) ∂domainMeasure (ball b r) :=
      Finset.sum_congr rfl (fun z _ => NativeCurvatureRateIntegral.rate_integral b r (BumpScalarProductData.data χ)
        A z.1 z.2 X (energyTest η hη Z z.1 z.2))
    _ = _ := (integral_finsetSum _ (fun z _ => NativeCurvatureRateIntegral.rate_integrable b r (BumpScalarProductData.data χ)
      A z.1 z.2 X (energyTest η hη Z z.1 z.2))).symm

end
end YangMillsUniqueness.Geometry.MetricCurvatureEnergyFlux
