import YangMillsUniqueness.Geometry.MetricCurvatureFlux
import YangMillsUniqueness.Geometry.MetricFluxAlgebra

/-! Actual metric two-form flux AND its selected covariant gradient
retain antisymmetry. The differentiated metric coefficients are kept;
their pair symmetry is proved by differentiating a literal equality. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureFluxSkew
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]

theorem derivative_pair_swap (p : M) (i k j l m : Fin 4) (x : Domain) :
    MetricCurvatureFluxCoefficients.derivative p i k j l m x=
      MetricCurvatureFluxCoefficients.derivative p k i l j m x :=
  congrArg (fun f : Domain → ℝ => testDerivative f x m)
    (funext (MetricCurvatureFluxCoefficients.pair_swap p i k j l))

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)
  (F : MetricCurvatureFlux.Values (rank := rank) s) (C : MetricCurvatureFlux.Derivatives (rank := rank) s)

theorem flux_skew
    (hF : ∀ᵐ x ∂domainMeasure s.U,∀ i k,F i k x= -F k i x) (j l : Fin 4) :
    MetricCurvatureFlux.flux s F j l= -MetricCurvatureFlux.flux s F l j := by
  apply Lp.ext
  filter_upwards [MetricCurvatureFlux.flux_ae s F j l,MetricCurvatureFlux.flux_ae s F l j,hF,
    Lp.coeFn_neg (MetricCurvatureFlux.flux s F l j)] with x hj hl hF hn
  rw [hn]
  simp only [Pi.neg_apply]
  rw [hj,hl]
  exact MetricFluxAlgebra.flux_skew
    (fun i k j l => MetricCurvatureFluxCoefficients.coefficient p i k j l x)
    (fun i k => F i k x) (fun i k j l => MetricCurvatureFluxCoefficients.pair_swap p i k j l x) hF l j

theorem fluxGradient_skew
    (hF : ∀ᵐ x ∂domainMeasure s.U,∀ i k,F i k x= -F k i x)
    (hC : ∀ᵐ x ∂domainMeasure s.U,∀ i k m,C i k x m= -C k i x m) (j l : Fin 4) :
    MetricCurvatureFlux.fluxGradient s F C j l= -MetricCurvatureFlux.fluxGradient s F C l j := by
  apply Lp.ext
  filter_upwards [MetricCurvatureFlux.fluxGradient_ae s F C j l,
    MetricCurvatureFlux.fluxGradient_ae s F C l j,hF,hC,
    Lp.coeFn_neg (MetricCurvatureFlux.fluxGradient s F C l j)] with x hj hl hF hC hn
  rw [hn]
  apply PiLp.ext
  intro m
  simp only [Pi.neg_apply,PiLp.neg_apply]
  rw [hj m,hl m]
  have hD := MetricFluxAlgebra.flux_skew
    (fun i k j l => MetricCurvatureFluxCoefficients.derivative p i k j l m x)
    (fun i k => F i k x) (fun i k j l => derivative_pair_swap p i k j l m x) hF l j
  have hV := MetricFluxAlgebra.flux_skew
    (fun i k j l => MetricCurvatureFluxCoefficients.coefficient p i k j l x)
    (fun i k => C i k x m) (fun i k j l => MetricCurvatureFluxCoefficients.pair_swap p i k j l x)
    (fun i k => hC i k m) l j
  simp only [MetricFluxAlgebra.flux] at hD hV
  simpa only [Finset.sum_add_distrib,neg_add] using congrArg₂ (fun a b : MatrixFiber rank => a+b) hD hV

theorem flux_skew_ae (hF : ∀ᵐ x ∂domainMeasure s.U,∀ i k,F i k x= -F k i x) :
    ∀ᵐ x ∂domainMeasure s.U,∀ j l,MetricCurvatureFlux.flux s F j l x= -MetricCurvatureFlux.flux s F l j x := by
  filter_upwards [ae_all_iff.mpr (fun j : Fin 4 => ae_all_iff.mpr (fun l : Fin 4 =>
    Lp.ext_iff.mp (flux_skew s F hF j l))),
    ae_all_iff.mpr (fun j : Fin 4 => ae_all_iff.mpr (fun l : Fin 4 =>
      Lp.coeFn_neg (MetricCurvatureFlux.flux s F l j)))] with x he hn
  intro j l
  simpa only [Pi.neg_apply] using (he j l).trans (hn j l)

theorem fluxGradient_skew_ae
    (hF : ∀ᵐ x ∂domainMeasure s.U,∀ i k,F i k x= -F k i x)
    (hC : ∀ᵐ x ∂domainMeasure s.U,∀ i k m,C i k x m= -C k i x m) :
    ∀ᵐ x ∂domainMeasure s.U,∀ j l m,MetricCurvatureFlux.fluxGradient s F C j l x m=
      -MetricCurvatureFlux.fluxGradient s F C l j x m := by
  filter_upwards [ae_all_iff.mpr (fun j : Fin 4 => ae_all_iff.mpr (fun l : Fin 4 =>
    Lp.ext_iff.mp (fluxGradient_skew s F C hF hC j l))),
    ae_all_iff.mpr (fun j : Fin 4 => ae_all_iff.mpr (fun l : Fin 4 =>
      Lp.coeFn_neg (MetricCurvatureFlux.fluxGradient s F C l j)))] with x he hn
  intro j l m
  simpa only [Pi.neg_apply,PiLp.neg_apply] using congrArg (fun C : CoefficientFiber rank => C m)
    ((he j l).trans (hn j l))

end
end YangMillsUniqueness.Geometry.MetricCurvatureFluxSkew
