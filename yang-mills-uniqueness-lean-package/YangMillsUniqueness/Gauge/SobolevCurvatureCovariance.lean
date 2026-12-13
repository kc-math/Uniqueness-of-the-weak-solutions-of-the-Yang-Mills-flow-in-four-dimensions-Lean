import YangMillsUniqueness.Gauge.WeakCurvatureCovariance
import YangMillsUniqueness.Gauge.FixedOrthogonalConjugation
import YangMillsUniqueness.Spatial.WeakConnectionSobolev
import YangMillsUniqueness.Spatial.WeakCurvatureLimit

/-!
# Distributional curvature covariance for actual H1 physical connections

The physical connection has genuine weak H1 coefficients on a Euclidean
four-ball, rather than smooth coefficient functions. Critical smooth
approximation and strong L2 closedness of the nonlinear exterior equation
extend the already proved smooth covariance to every W1,2 orthogonal
gauge. The transformed connection is constructed in L2 only.
-/

namespace YangMillsUniqueness.Gauge.SobolevConnectionGauge

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace WeakExterior
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

def gauged (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  WeakMaurerCartan.logarithmicDerivative S E hS + FixedOrthogonalConjugation.coefficient S hS A

theorem gauged_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, gauged A S E hS x i =
      MatrixFiber.transpose (S x)*E x i + MatrixFiber.transpose (S x)*A x i*S x := by
  filter_upwards [Lp.coeFn_add (WeakMaurerCartan.logarithmicDerivative S E hS)
      (FixedOrthogonalConjugation.coefficient S hS A),
    WeakMaurerCartan.logarithmicDerivative_ae S E hS,
    FixedOrthogonalConjugation.coefficient_ae S hS A] with x hx hd ha
  change gauged A S E hS x = _ at hx
  intro i
  rw [hx]
  exact congrArg₂ (· + ·) (hd i) (congrArg (fun v : CoefficientFiber rank => v i) ha)

theorem weakCurvature_gauged (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hA : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) S E)
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    WeakCurvature (ball c r) (gauged (WeakConnectionSobolev.valueTwo q) S E hS)
      (TensorCurvatureTransfer.conjugate S (WeakConnectionSobolev.curvature c hr q D hA) hS) := by
  obtain ⟨B⟩ := WeakConnectionSobolev.nonempty_smoothApproximation c hr q D hA
  have htwo (n : ℕ) : B.two n = SmoothConnectionGauge.valueLp c r (B.field n) (B.smooth n) :=
    Lp.ext ((B.two_ae n).trans (SmoothConnectionGauge.valueLp_ae c r (B.field n) (B.smooth n)).symm)
  have hcurvature (n : ℕ) : HilbertCurvature.curvature (B.four n) (B.gradient n) =
      SmoothConnectionGauge.curvatureLp c r (B.field n) (B.smooth n) := by
    apply Lp.ext
    filter_upwards [HilbertCurvature.curvature_ae_coordinate (B.field n) (B.four n) (B.gradient n)
        (B.four_ae n) (B.gradient_ae n),
      SmoothConnectionGauge.curvatureLp_ae c r (B.field n) (B.smooth n)] with x hf hs
    rw [hs]
    exact PiLp.ext (fun i => PiLp.ext (fun j => hf i j))
  have hweak (n : ℕ) : WeakCurvature (ball c r) (gauged (B.two n) S E hS)
      (TensorCurvatureTransfer.conjugate S (HilbertCurvature.curvature (B.four n) (B.gradient n)) hS) := by
    rw [htwo n, hcurvature n]
    exact SmoothConnectionGauge.weakCurvature_gauged hr (B.field n) (B.smooth n) S E hw hS
  have hvalue : Tendsto (fun n => gauged (B.two n) S E hS) atTop
      (𝓝 (gauged (WeakConnectionSobolev.valueTwo q) S E hS)) :=
    tendsto_const_nhds.add
      (((FixedOrthogonalConjugation.coefficientL S hS).continuous.tendsto _).comp B.two_tendsto)
  have hF : Tendsto
      (fun n => TensorCurvatureTransfer.conjugate S (HilbertCurvature.curvature (B.four n) (B.gradient n)) hS)
      atTop (𝓝 (TensorCurvatureTransfer.conjugate S (WeakConnectionSobolev.curvature c hr q D hA) hS)) :=
    ((FixedOrthogonalConjugation.tensorL S hS).continuous.tendsto _).comp
      (WeakConnectionSobolev.tendsto_curvature B.four_tendsto B.gradient_tendsto)
  exact weakCurvature_of_tendsto (Filter.Eventually.of_forall hweak) hvalue hF

/-- The covariance theorem applies to the literal transformed field
constructed by the variational method for any orthogonal target. -/
theorem gauged_eq_transformed {G : Set (MatrixFiber rank)}
    (horth : ∀ g ∈ G, g * MatrixFiber.transpose g = 1)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (S : VariationalGauge.Value c r G) (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    gauged A S.val E (VariationalGauge.orthogonal horth S) = VariationalGauge.transformed horth A S E := by
  apply Lp.ext
  filter_upwards [gauged_ae A S.val E (VariationalGauge.orthogonal horth S),
    VariationalGauge.transformed_ae horth A S E] with x hg ht
  ext i
  rw [hg i, ht i]
  noncomm_ring

theorem weakCurvature_transformed {G : Set (MatrixFiber rank)}
    (horth : ∀ g ∈ G, g * MatrixFiber.transpose g = 1) (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hA : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (S : VariationalGauge.Value c r G) (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) S.val E) :
    WeakCurvature (ball c r) (VariationalGauge.transformed horth (WeakConnectionSobolev.valueTwo q) S E)
      (TensorCurvatureTransfer.conjugate S.val (WeakConnectionSobolev.curvature c hr q D hA)
        (VariationalGauge.orthogonal horth S)) := by
  have h := weakCurvature_gauged hr q D hA S.val E hw (VariationalGauge.orthogonal horth S)
  simpa only [gauged_eq_transformed horth] using h

end
end YangMillsUniqueness.Gauge.SobolevConnectionGauge
