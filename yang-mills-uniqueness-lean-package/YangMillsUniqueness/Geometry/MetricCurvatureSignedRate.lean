import YangMillsUniqueness.Geometry.MetricCurvatureEnergyFlux
import YangMillsUniqueness.Geometry.MetricCurvatureFluxSkew
import YangMillsUniqueness.Geometry.CovariantFluxEnergyAlgebra
import YangMillsUniqueness.Geometry.MetricFluxScalarTesting
import YangMillsUniqueness.Spatial.WeakCurvatureTestPolynomial

/-! The actual metric energy test gives the negative twice-divergence
pairing and the exact differentiated-cutoff remainder. All integrals
are separately integrable with only L2 forcing; no forcing derivative
or desired energy identity is a premise. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureSignedRate
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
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
  (A : Lp (CoefficientFiber rank) 4 (domainMeasure (ball b r)))
  (F : Fin 4 → Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
  (D C : Fin 4 → Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
  (hw : ∀ i k,WeakGradient (ball b r) (F i k) (D i k))
  (hC : ∀ i k,C i k =ᵐ[domainMeasure (ball b r)] fun x => D i k x+WeakNeumannSolver.coefficientBracket (A x) (F i k x))
  (hFskew : ∀ᵐ x ∂domainMeasure (ball b r),∀ i k,F i k x= -F k i x)
  (hCskew : ∀ᵐ x ∂domainMeasure (ball b r),∀ i k m,C i k x m= -C k i x m)
  (Z : Fin 4 → Fin 4 → GlobalSobolevGraph.Space rank)
  (hZ : ∀ i k,GlobalSobolevGraph.value (Z i k) =ᵐ[volume] fun x => χ x • F i k x)
  (X : NativeCurvatureDualPairing.NativeOne rank b r)
local notation "s" => MetricPatchSubdomain.patch parent isOpen_ball hBU
local notation "μ" => domainMeasure (ball b r)

def main (x : Domain) : ℝ := χ x^2*inner ℝ (X x) (MetricCurvatureFlux.divergence s F C x)

def cutoff (x : Domain) : ℝ := χ x*(∑ l : Fin 4,∑ j : Fin 4,
  testDerivative χ x j*inner ℝ (X x l) (MetricCurvatureFlux.flux s F j l x))

theorem main_integrable : Integrable (main parent hBU χ F C X) μ := by
  let Y := MetricCurvatureFlux.divergence s F C
  have hm := SmoothBallMultiplier.multiply_ae b r (fun x => χ x^2) (χ.continuous.pow 2) Y
  apply (L2.integrable_inner (𝕜 := ℝ) X (SmoothBallMultiplier.multiply b r (fun x => χ x^2) (χ.continuous.pow 2) Y)).congr
  filter_upwards [hm] with x hx
  rw [hx,real_inner_smul_right]
  rfl

theorem cutoff_integrable : Integrable (cutoff parent hBU χ F X) μ := by
  have hi (l j : Fin 4) : Integrable (fun x => (χ x*testDerivative χ x j)*
      inner ℝ (X x l) (MetricCurvatureFlux.flux s F j l x)) μ := by
    let pr := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) l
    let f := fun x => χ x*testDerivative χ x j
    have hf : Continuous f := χ.continuous.mul (WeakCurvatureTestPolynomial.derivative_continuous χ χ.contDiff j)
    apply (L2.integrable_inner (𝕜 := ℝ) (pr.compLpL 2 μ X)
      (SmoothBallMultiplier.multiply b r f hf (MetricCurvatureFlux.flux s F j l))).congr
    filter_upwards [pr.coeFn_compLpL X,
      SmoothBallMultiplier.multiply_ae b r f hf (MetricCurvatureFlux.flux s F j l)] with x hp hm
    rw [hp,hm,real_inner_smul_right]
    rfl
  change Integrable (fun x => χ x*(∑ l : Fin 4,∑ j : Fin 4,
    testDerivative χ x j*inner ℝ (X x l) (MetricCurvatureFlux.flux s F j l x))) μ
  simpa only [Finset.mul_sum,mul_assoc] using
    integrable_finsetSum Finset.univ (fun l _ => integrable_finsetSum Finset.univ (fun j _ => hi l j))

include hχ hone hw hC hFskew hCskew hZ in
theorem integrand_ae : MetricCurvatureEnergyFlux.integrand χ η hη A Z X =ᵐ[μ]
    fun x => -2*main parent hBU χ F C X x-4*cutoff parent hBU χ F X x := by
  filter_upwards [ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 =>
      MetricCurvatureEnergyFlux.covariant_test_ae parent hBU χ η hχ hη hone A F D C hw hC Z hZ i j)),
    MetricCurvatureFluxSkew.flux_skew_ae s F hFskew,
    MetricCurvatureFluxSkew.fluxGradient_skew_ae s F C hFskew hCskew,
    HilbertArrayLp.assemble_ae μ 2 (MetricCurvatureFlux.divergenceComponent s F C),
    ae_all_iff.mpr (MetricFluxScalarTesting.divergenceComponent_ae_gradient s F C)] with x ht hF hC hd hcomp
  have hi : inner ℝ (X x) (MetricCurvatureFlux.divergence s F C x)=
      ∑ l : Fin 4,inner ℝ (X x l)
        (CovariantFluxEnergyAlgebra.divergence (fun i j m => MetricCurvatureFlux.fluxGradient s F C i j x m) l) := by
    change MetricCurvatureFlux.divergence s F C x=_ at hd
    rw [hd,PiLp.inner_apply]
    exact Finset.sum_congr rfl (fun l _ => congrArg (inner ℝ (X x l)) (hcomp l))
  have he := CovariantFluxEnergyAlgebra.cutoff_curl_pairing (fun l => X x l)
    (fun i j => MetricCurvatureFlux.flux s F i j x)
    (fun i j m => MetricCurvatureFlux.fluxGradient s F C i j x m) hF hC (χ x) (testDerivative χ x)
  calc
    _ = ∑ i : Fin 4,∑ j : Fin 4,
        (inner ℝ (X x i) ((2*χ x*testDerivative χ x j) • MetricCurvatureFlux.flux s F i j x+
          χ x^2 • MetricCurvatureFlux.fluxGradient s F C i j x j)-
        inner ℝ (X x j) ((2*χ x*testDerivative χ x i) • MetricCurvatureFlux.flux s F i j x+
          χ x^2 • MetricCurvatureFlux.fluxGradient s F C i j x i)) := by
      dsimp only [MetricCurvatureEnergyFlux.integrand]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [ht i j]
    _ = _ := he.trans (by rw [←hi]; dsimp only [main,cutoff]; ring)

include hχ hone hw hC hFskew hCskew hZ in
theorem pairedRate_eq_negative_divergence :
    MetricCurvatureEnergyFlux.pairedRate χ η hη A Z X=
      -2*(∫ x,main parent hBU χ F C X x ∂μ)-
        4*(∫ x,cutoff parent hBU χ F X x ∂μ) := by
  rw [MetricCurvatureEnergyFlux.pairedRate_eq_integral]
  rw [integral_congr_ae (integrand_ae parent hBU χ η hχ hη hone A F D C hw hC hFskew hCskew Z hZ X)]
  rw [integral_sub ((main_integrable parent hBU χ F C X).const_mul (-2))
    ((cutoff_integrable parent hBU χ F X).const_mul 4),integral_const_mul,integral_const_mul]

end
end YangMillsUniqueness.Geometry.MetricCurvatureSignedRate
