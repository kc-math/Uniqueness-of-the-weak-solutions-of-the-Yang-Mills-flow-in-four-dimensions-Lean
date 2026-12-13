import YangMillsUniqueness.Gauge.SmoothConnectionGaugeData
import YangMillsUniqueness.Gauge.WeakMaurerCartan
import YangMillsUniqueness.Gauge.VariationalGauge

/-!
# Distributional curvature covariance under W1,2 orthogonal gauges

For a smooth physical connection, the transformed connection is only
assumed to have the regularity constructed from an actual weak gauge:
it lies in L2. Its distributional curvature is the constructed L2 field
S-transpose F_A S, with exactly the physical curvature norm. The proof
uses the actual weak Maurer--Cartan identity and the L1 derivative of
the conjugated smooth connection. No H2 gauge or H1 transformed
connection is assumed. Rough physical source classes remain separate.
-/

namespace YangMillsUniqueness.Gauge.SmoothConnectionGauge

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakExterior
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

def gauged (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  WeakMaurerCartan.logarithmicDerivative S D hS + conjugated A hA S hS

theorem gauged_ae (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, gauged A hA S D hS x i =
      MatrixFiber.transpose (S x) * D x i + MatrixFiber.transpose (S x) * A x i * S x := by
  filter_upwards [Lp.coeFn_add (WeakMaurerCartan.logarithmicDerivative S D hS) (conjugated A hA S hS),
    WeakMaurerCartan.logarithmicDerivative_ae S D hS, conjugated_ae A hA S hS] with x hx hl hb
  change gauged A hA S D hS x = _ at hx
  intro i
  rw [hx]
  exact congrArg₂ (· + ·) (hl i) (hb i)

def gaugedCurvature (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)) :=
  TensorCurvatureTransfer.conjugate S (curvatureLp c r A hA) hS

theorem gaugedCurvature_ae (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i j, gaugedCurvature A hA S hS x i j =
      MatrixFiber.transpose (S x) * CoordinateCurvature.curvature A x i j * S x := by
  filter_upwards [TensorCurvatureTransfer.conjugate_ae S (curvatureLp c r A hA) hS,
    curvatureLp_ae c r A hA] with x hx hf
  change gaugedCurvature A hA S hS x = _ at hx
  intro i j
  rw [hx, hf]
  rfl

theorem norm_gaugedCurvature (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    ‖gaugedCurvature A hA S hS‖ = ‖curvatureLp c r A hA‖ := TensorCurvatureTransfer.norm_conjugate _ _ _

private theorem curvature_algebra {R : Type*} [Ring R] (s t di dj ai aj p q : R) (hst : s*t = 1) :
    -⁅t*di, t*dj⁆ +
      (((-(t*di*t)*aj + t*p)*s + (t*aj)*di) - ((-(t*dj*t)*ai + t*q)*s + (t*ai)*dj)) +
      ⁅t*di + t*ai*s, t*dj + t*aj*s⁆ = t * (p-q+⁅ai,aj⁆) * s := by
  have hc (z : R) : s*(t*z) = z := by rw [← mul_assoc, hst, one_mul]
  simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_assoc, hc]
  noncomm_ring

/-- The actual distributional curvature of the rough transformed field
is the norm-preserving L2 conjugate of the smooth physical curvature. -/
theorem weakCurvature_gauged (hr : 0 < r)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) S D)
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    WeakCurvature (ball c r) (gauged A hA S D hS) (gaugedCurvature A hA S hS) := by
  have hmc : WeakCurl (ball c r) (WeakMaurerCartan.logarithmicDerivative S D hS)
      (fun x => 0 - HilbertCurvature.bracketFiber (WeakMaurerCartan.logarithmicDerivative S D hS x)
        (WeakMaurerCartan.logarithmicDerivative S D hS x)) :=
    WeakMaurerCartan.weakCurvature_logarithmicDerivative_zero hr S D hw hS
  have hconj := weakCurl_of_component_gradients (conjugated A hA S hS)
    (fun j => conjugatedGradient A hA S D j) (weakGradient_conjugated hr A hA S D hw hS)
  change WeakCurl (ball c r) (gauged A hA S D hS)
    (fun x => gaugedCurvature A hA S hS x -
      HilbertCurvature.bracketFiber (gauged A hA S D hS x) (gauged A hA S D hS x))
  apply (hmc.add hconj).congr
  · exact (Lp.coeFn_add (WeakMaurerCartan.logarithmicDerivative S D hS) (conjugated A hA S hS)).symm
  · filter_upwards [WeakMaurerCartan.logarithmicDerivative_ae S D hS,
      ae_all_iff.mpr (conjugatedGradient_ae A hA S D), gauged_ae A hA S D hS,
      gaugedCurvature_ae A hA S hS, WeakOrthogonalTangent.logarithmicDerivative_skew hr S D hw hS, hS]
      with x hl hG ha hF hsk ho
    ext i j
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.toLp_apply, PiLp.neg_apply,
      HilbertCurvature.bracketFiber, Ring.lie_def, zero_sub]
    rw [hl i, hl j, hG j i, hG i j, ha i, ha j, hF i j,
      WeakMaurerCartan.transpose_direction_eq (S x) (D x i) ho (hsk i),
      WeakMaurerCartan.transpose_direction_eq (S x) (D x j) ho (hsk j)]
    apply eq_sub_iff_add_eq.mpr
    simpa only [CoordinateCurvature.curvature, Ring.lie_def] using
      curvature_algebra (S x) (MatrixFiber.transpose (S x)) (D x i) (D x j)
        (A x i) (A x j) (CoordinateCurvature.derivativeArray A x i j)
        (CoordinateCurvature.derivativeArray A x j i) ho

theorem gauged_eq_transformed {G : Set (MatrixFiber rank)}
    (horth : ∀ g ∈ G, g * MatrixFiber.transpose g = 1)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : VariationalGauge.Value c r G) (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    gauged A hA S.val D (VariationalGauge.orthogonal horth S) =
      VariationalGauge.transformed horth (valueLp c r A hA) S D := by
  apply Lp.ext
  filter_upwards [gauged_ae A hA S.val D (VariationalGauge.orthogonal horth S),
    VariationalGauge.transformed_ae horth (valueLp c r A hA) S D, valueLp_ae c r A hA] with x hg ht ha
  ext i
  rw [hg i, ht i, ha]
  change _ = MatrixFiber.transpose (S.val x) * (D x i + A x i * S.val x)
  noncomm_ring

theorem weakCurvature_transformed {G : Set (MatrixFiber rank)}
    (horth : ∀ g ∈ G, g * MatrixFiber.transpose g = 1) (hr : 0 < r)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : VariationalGauge.Value c r G) (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) S.val D) :
    WeakCurvature (ball c r) (VariationalGauge.transformed horth (valueLp c r A hA) S D)
      (gaugedCurvature A hA S.val (VariationalGauge.orthogonal horth S)) := by
  rw [← gauged_eq_transformed horth A hA S D]
  exact weakCurvature_gauged hr A hA S.val D hw (VariationalGauge.orthogonal horth S)

end
end YangMillsUniqueness.Gauge.SmoothConnectionGauge
