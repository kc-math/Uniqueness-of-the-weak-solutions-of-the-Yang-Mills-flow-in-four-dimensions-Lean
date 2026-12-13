import YangMillsUniqueness.Geometry.MetricCurvatureCoefficientData

/-! Removing the larger cutoff from a metric energy test also requires
its DERIVATIVE identity. It follows by differentiating the proved global
weighted equality; no unproved vanishing derivative is substituted. -/
namespace YangMillsUniqueness.Geometry.MetricWeightedCutoffDerivative
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

theorem square_product_algebra {rank : ℕ} (q C : MatrixFiber rank) (c dc w dw β dβ : ℝ)
    (hw : c*w=c*β) (hd : dc*w+c*dw=dc*β+c*dβ) :
    dc • (w • (c • q))+c • (dw • (c • q)+w • (dc • q+c • C))=
      (2*c*dc) • (β • q)+c^2 • (dβ • q+β • C) := by
  have h₀ : c^2*w=c^2*β := by linear_combination c*hw
  have h₁ : 2*c*dc*w+c^2*dw=2*c*dc*β+c^2*dβ := by linear_combination c*hd+dc*hw
  calc
    _ = (2*c*dc*w+c^2*dw) • q+(c^2*w) • C := by module
    _ = (2*c*dc*β+c^2*dβ) • q+(c^2*β) • C := congrArg₂ (fun x y : ℝ => x • q+y • C) h₁ h₀
    _ = _ := by module

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) {a : Domain} (χ η : ContDiffBump a) (hη : tsupport η⊆(chartAt Domain p).target)
  (hone : ∀ x∈tsupport χ,η x=1)

include hη hone in
theorem weighted_derivative {x : Domain} (hx : x∈(chartAt Domain p).target) (i k j l m : Fin 4) :
    testDerivative χ x m*MetricCurvatureCoefficientData.field p η i k j l x+
        χ x*testDerivative (MetricCurvatureCoefficientData.field p η i k j l) x m=
      testDerivative χ x m*MetricCurvatureFluxCoefficients.coefficient p i k j l x+
        χ x*MetricCurvatureFluxCoefficients.derivative p i k j l m x := by
  have he : (fun y => χ y*MetricCurvatureCoefficientData.field p η i k j l y)=
      fun y => χ y*MetricCurvatureFluxCoefficients.coefficient p i k j l y :=
    funext (MetricCurvatureCoefficientData.weighted_value p η χ hone i k j l)
  have hd := congrArg (fun f : Domain → ℝ => testDerivative f x m) he
  rw [WeakCutoff.testDerivative_mul (show ContDiff ℝ (⊤ : ℕ∞) χ from χ.contDiff)
      (MetricCurvatureCoefficientData.smooth p η hη i k j l),
    LocalSmoothScalarMultiplier.testDerivative_product (chartAt Domain p).open_target χ.contDiff
      (MetricCurvatureFluxCoefficients.smooth p i k j l) hx m] at hd
  dsimp only [MetricCurvatureFluxCoefficients.derivative]
  nlinarith [hd]

include hη hone in
theorem square_coefficient {x : Domain} (hx : x∈(chartAt Domain p).target) (i k j l m : Fin 4) :
    2*χ x*testDerivative χ x m*MetricCurvatureCoefficientData.field p η i k j l x+
        χ x^2*testDerivative (MetricCurvatureCoefficientData.field p η i k j l) x m=
      2*χ x*testDerivative χ x m*MetricCurvatureFluxCoefficients.coefficient p i k j l x+
        χ x^2*MetricCurvatureFluxCoefficients.derivative p i k j l m x := by
  have hw := MetricCurvatureCoefficientData.weighted_value p η χ hone i k j l x
  have hd := weighted_derivative p χ η hη hone hx i k j l m
  linear_combination χ x*hd+testDerivative χ x m*hw

end
end YangMillsUniqueness.Geometry.MetricWeightedCutoffDerivative
