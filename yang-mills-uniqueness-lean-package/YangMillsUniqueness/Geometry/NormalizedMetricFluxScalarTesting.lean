import YangMillsUniqueness.Geometry.NormalizedMetricFluxDivergence
import YangMillsUniqueness.Geometry.NormalizedMetricPointwisePairing
import YangMillsUniqueness.Geometry.MetricFluxScalarTesting
import YangMillsUniqueness.Spatial.LocalChartSingleTest

/-! Genuine integration by parts for the actual normalized metric
curvature flux against compact single-coefficient Lie tests. Skewness
proves the exact cancellation of the ordered two-form half factor. -/

namespace YangMillsUniqueness.Geometry.NormalizedMetricFluxScalarTesting
noncomputable section
open Bundle Manifold MeasureTheory Set Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open SmoothChartTwoFormH1 NormalizedMetricFluxDivergence
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
variable {rank : ℕ}

theorem point_flux_skew (G : MetricDensityPullback.Mat) (F : TwoFormPiolaAlgebra.Form (MatrixFiber rank))
    (hF : ∀ i k,F i k= -F k i) (j l : Fin 4) :
    TwoFormPiolaAlgebra.flux G F j l= -TwoFormPiolaAlgebra.flux G F l j := by
  rw [TwoFormPiolaAlgebra.flux_apply,TwoFormPiolaAlgebra.flux_apply]
  exact MetricFluxAlgebra.flux_skew _ _ (fun i k j l => by ring) hF l j

theorem point_pair_half (G : MetricDensityPullback.Mat) (F D : TwoFormPiolaAlgebra.Form (MatrixFiber rank))
    (a ψ : CoefficientFiber rank) (hF : ∀ i k,F i k= -F k i) :
    NormalizedMetricPointwisePairing.two G F (fun j l => D l j-D j l+⁅a j,ψ l⁆-⁅a l,ψ j⁆)=
      ∑ z : Fin 4×Fin 4,inner ℝ (TwoFormPiolaAlgebra.flux G F z.1 z.2) (D z.2 z.1+⁅a z.1,ψ z.2⁆) := by
  let P := fun j l => D l j+⁅a j,ψ l⁆
  have he (j l : Fin 4) : D l j-D j l+⁅a j,ψ l⁆-⁅a l,ψ j⁆=P j l-P l j := by dsimp only [P]; abel
  have h := MetricFluxAlgebra.half_alternating (TwoFormPiolaAlgebra.flux G F) P (point_flux_skew G F hF)
  unfold NormalizedMetricPointwisePairing.two TwoFormPiolaAlgebra.pairing
  simp only [Fintype.sum_prod_type,he]
  exact h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p q : M} {b : Domain} {r : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)
local notation "w" => NormalizedChartTransitionWindow.window d

def pairIntegrand (F : Fields rank 2 (w).U) (D : Lp (HilbertCurvature.TensorFiber rank) 2 (w).sourceMeasure)
    (a : Lp (CoefficientFiber rank) 2 (w).sourceMeasure) (ψ : Lp (CoefficientFiber rank) (⊤ : ℝ≥0∞) (w).sourceMeasure)
    (y : Domain) : ℝ :=
  NormalizedMetricPointwisePairing.two (NormalizedChartMetric.metric q y) (fun i k => F i k y)
    (fun j l => BoundedTestCovariantTensor.full (w).sourceMeasure D a ψ y j l)

def pair (F : Fields rank 2 (w).U) (D : Lp (HilbertCurvature.TensorFiber rank) 2 (w).sourceMeasure)
    (a : Lp (CoefficientFiber rank) 2 (w).sourceMeasure) (ψ : Lp (CoefficientFiber rank) (⊤ : ℝ≥0∞) (w).sourceMeasure) : ℝ :=
  ∫ y,pairIntegrand d F D a ψ y ∂(w).sourceMeasure

theorem pair_tested (a : Lp (CoefficientFiber rank) 2 (NormalizedChartTransitionWindow.window d).sourceMeasure)
    (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U)
    (D C : Gradients rank (NormalizedChartTransitionWindow.window d).U)
    (hw : ∀ i k,WeakGradient (NormalizedChartTransitionWindow.window d).U (F i k) (D i k))
    (hC : ∀ i k,C i k =ᵐ[(NormalizedChartTransitionWindow.window d).sourceMeasure]
      fun y => D i k y+WeakNeumannSolver.coefficientBracket (a y) (F i k y))
    (ha : ∀ᵐ y ∂(NormalizedChartTransitionWindow.window d).sourceMeasure,∀ j,MatrixFiber.transpose (a y j)= -a y j)
    (hF : ∀ᵐ y ∂(NormalizedChartTransitionWindow.window d).sourceMeasure,∀ i k,F i k y= -F k i y)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (hu : tsupport φ⊆(w).U)
    (l : Fin 4) (v : MatrixFiber rank) :
    Integrable (pairIntegrand d F (CompactSingleLieOneForm.derivative φ l v hφ hc (w).sourceMeasure) a
      (CompactSingleLieOneForm.value φ l v hφ hc (w).sourceMeasure (⊤ : ℝ≥0∞))) (w).sourceMeasure ∧
    Integrable (fun y => φ y*inner ℝ (component d F C l y) v) (w).sourceMeasure ∧
    pair d F (CompactSingleLieOneForm.derivative φ l v hφ hc (w).sourceMeasure) a
      (CompactSingleLieOneForm.value φ l v hφ hc (w).sourceMeasure (⊤ : ℝ≥0∞))=
      -(∫ y,φ y*inner ℝ (component d F C l y) v ∂(w).sourceMeasure) := by
  letI : IsFiniteMeasure (domainMeasure (w).U) := (w).toWindow.source_finite
  have ht (j : Fin 4) := CovariantCompactScalarTesting.tested a (NormalizedWindowTwoFormFlux.flux d F j l)
    (NormalizedWindowTwoFormFlux.fluxGradient d F C j l)
    (NormalizedWindowTwoFormFlux.covariantGradient d a F D C hw hC j l) ha φ hφ hc hu j v
  have hdiv : (fun y => φ y*inner ℝ (component d F C l y) v) =ᵐ[(w).sourceMeasure]
      fun y => ∑ j : Fin 4,φ y*inner ℝ (NormalizedWindowTwoFormFlux.fluxGradient d F C j l y j) v := by
    filter_upwards [component_ae d F C l] with y he
    rw [he,sum_inner,Finset.mul_sum]
  have hi : Integrable (fun y => φ y*inner ℝ (component d F C l y) v) (w).sourceMeasure :=
    (integrable_finsetSum Finset.univ (fun j _ => (ht j).2.1)).congr hdiv.symm
  have hdivI : (∫ y,φ y*inner ℝ (component d F C l y) v ∂(w).sourceMeasure)=
      ∑ j : Fin 4,∫ y,φ y*inner ℝ (NormalizedWindowTwoFormFlux.fluxGradient d F C j l y j) v ∂(w).sourceMeasure :=
    (integral_congr_ae hdiv).trans (integral_finsetSum Finset.univ (fun j _ => (ht j).2.1))
  let E := CompactSingleLieOneForm.derivative φ l v hφ hc (w).sourceMeasure
  let ψ := CompactSingleLieOneForm.value φ l v hφ hc (w).sourceMeasure (⊤ : ℝ≥0∞)
  have hpair : pairIntegrand d F E a ψ =ᵐ[(w).sourceMeasure] fun y => ∑ j : Fin 4,
      inner ℝ (NormalizedWindowTwoFormFlux.flux d F j l y) (testDerivative φ y j • v+⁅a y j,φ y • v⁆) := by
    filter_upwards [BoundedTestCovariantTensor.full_ae (w).sourceMeasure E a ψ,hF,
      ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun k => NormalizedWindowTwoFormFlux.flux_ae d F j k)),
      CompactSingleLieOneForm.value_components φ l v hφ hc (w).sourceMeasure (⊤ : ℝ≥0∞),
      CompactSingleLieOneForm.derivative_components φ l v hφ hc (w).sourceMeasure] with y he hf hH hψ hE
    have hfull : (fun j k => BoundedTestCovariantTensor.full (w).sourceMeasure E a ψ y j k)=
        fun j k => E y k j-E y j k+⁅a y j,ψ y k⁆-⁅a y k,ψ y j⁆ :=
      funext (fun j => funext (fun k => he j k))
    change NormalizedMetricPointwisePairing.two (NormalizedChartMetric.metric q y) (fun i k => F i k y)
      (fun j k => BoundedTestCovariantTensor.full (w).sourceMeasure E a ψ y j k)=_
    rw [hfull,point_pair_half _ _ _ _ _ hf]
    calc
      _ = ∑ z : Fin 4×Fin 4,inner ℝ (NormalizedWindowTwoFormFlux.flux d F z.1 z.2 y) (E y z.2 z.1+⁅a y z.1,ψ y z.2⁆) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [hH z.1 z.2]
      _ = _ := MetricFluxScalarTesting.single_sum (fun j k => NormalizedWindowTwoFormFlux.flux d F j k y)
        (fun k j => E y k j) (fun j => a y j) (fun k => ψ y k) l v (φ y) (testDerivative φ y) hψ hE
  have hip : Integrable (pairIntegrand d F E a ψ) (w).sourceMeasure :=
    (integrable_finsetSum Finset.univ (fun j _ => (ht j).1)).congr hpair.symm
  refine ⟨hip,hi,?_⟩
  calc
    _ = ∫ y,∑ j : Fin 4,inner ℝ (NormalizedWindowTwoFormFlux.flux d F j l y)
        (testDerivative φ y j • v+⁅a y j,φ y • v⁆) ∂(w).sourceMeasure := integral_congr_ae hpair
    _ = ∑ j : Fin 4,∫ y,inner ℝ (NormalizedWindowTwoFormFlux.flux d F j l y)
        (testDerivative φ y j • v+⁅a y j,φ y • v⁆) ∂(w).sourceMeasure := integral_finsetSum Finset.univ (fun j _ => (ht j).1)
    _ = ∑ j : Fin 4,-(∫ y,φ y*inner ℝ (NormalizedWindowTwoFormFlux.fluxGradient d F C j l y j) v ∂(w).sourceMeasure) :=
      Finset.sum_congr rfl (fun j _ => (ht j).2.2)
    _ = _ := by rw [Finset.sum_neg_distrib,←hdivI]

end
end YangMillsUniqueness.Geometry.NormalizedMetricFluxScalarTesting
