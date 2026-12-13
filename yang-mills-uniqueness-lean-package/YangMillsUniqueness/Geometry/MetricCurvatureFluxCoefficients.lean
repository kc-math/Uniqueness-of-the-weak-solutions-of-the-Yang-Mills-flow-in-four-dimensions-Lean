import YangMillsUniqueness.Geometry.SmoothMetricFluxCoefficients
import YangMillsUniqueness.Geometry.IntrinsicMetricPatch
import YangMillsUniqueness.Spatial.CompactScalarGradient

/-! The actual determinant-density double inverse-metric coefficients
for two-form flux. Smoothness and compact multiplier bounds, including
the differentiated metric term, are derived from the given metric. -/

namespace YangMillsUniqueness.Geometry.MetricCurvatureFluxCoefficients
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  (p : M)

def coefficient (i k j l : Fin 4) (x : Domain) : ℝ :=
  ChartMetricGram.density (metric p) x*((metric p x)⁻¹ i j*(metric p x)⁻¹ k l)

theorem pair_swap (i k j l : Fin 4) (x : Domain) :
    coefficient p i k j l x=coefficient p k i l j x := by
  dsimp only [coefficient]
  rw [mul_comm ((metric p x)⁻¹ i j)]

theorem transpose_pairs {x : Domain} (hx : x∈(chartAt Domain p).target) (i k j l : Fin 4) :
    coefficient p i k j l x=coefficient p j l i k x := by
  have h₁ := ((metric_posDef p hx).isHermitian.inv).apply i j
  have h₂ := ((metric_posDef p hx).isHermitian.inv).apply k l
  simp only [star_trivial] at h₁ h₂
  dsimp only [coefficient]
  rw [h₁,h₂]

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

theorem smooth (i k j l : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coefficient p i k j l) (chartAt Domain p).target :=
  (SmoothMetricFluxCoefficients.density_smooth p).mul
    ((SmoothMetricFluxCoefficients.inverse_smooth (metric p) (metric_smooth_entry p)
      (fun _ hx => (metric_posDef p hx).det_pos.ne') i j).mul
      (SmoothMetricFluxCoefficients.inverse_smooth (metric p) (metric_smooth_entry p)
        (fun _ hx => (metric_posDef p hx).det_pos.ne') k l))

def derivative (i k j l m : Fin 4) (x : Domain) : ℝ := testDerivative (coefficient p i k j l) x m

theorem derivative_continuousOn (i k j l m : Fin 4) :
    ContinuousOn (derivative p i k j l m) (chartAt Domain p).target :=
  ((smooth p i k j l).continuousOn_fderiv_of_isOpen (chartAt Domain p).open_target (by simp)).clm_apply continuousOn_const

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

def multiply (i k j l : Fin 4) : Lp V 2 (domainMeasure s.U) →L[ℝ] Lp V 2 (domainMeasure s.U) :=
  CompactScalarGradient.multiply s.window (coefficient p i k j l) (smooth p i k j l).continuousOn 2

def multiplyDerivative (i k j l m : Fin 4) : Lp V 2 (domainMeasure s.U) →L[ℝ] Lp V 2 (domainMeasure s.U) :=
  CompactScalarGradient.multiply s.window (derivative p i k j l m) (derivative_continuousOn p i k j l m) 2

def bound (i k j l : Fin 4) : ℝ := CompactScalarGradient.bound (V := V) s.window (coefficient p i k j l)
def derivativeBound (i k j l m : Fin 4) : ℝ := CompactScalarGradient.bound (V := V) s.window (derivative p i k j l m)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] [FiniteDimensional ℝ V] in
theorem bound_nonneg (i k j l : Fin 4) : 0≤bound (V := V) s i k j l := CompactScalarGradient.bound_nonneg _ _
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] [FiniteDimensional ℝ V] in
theorem derivativeBound_nonneg (i k j l m : Fin 4) : 0≤derivativeBound (V := V) s i k j l m := CompactScalarGradient.bound_nonneg _ _

theorem multiply_ae (i k j l : Fin 4) (q : Lp V 2 (domainMeasure s.U)) :
    multiply s i k j l q =ᵐ[domainMeasure s.U] fun x => coefficient p i k j l x • q x :=
  CompactScalarGradient.multiply_ae s.window _ _ 2 q

theorem multiplyDerivative_ae (i k j l m : Fin 4) (q : Lp V 2 (domainMeasure s.U)) :
    multiplyDerivative s i k j l m q =ᵐ[domainMeasure s.U] fun x => derivative p i k j l m x • q x :=
  CompactScalarGradient.multiply_ae s.window _ _ 2 q

theorem norm_multiply_le (i k j l : Fin 4) (q : Lp V 2 (domainMeasure s.U)) :
    ‖multiply s i k j l q‖≤bound (V := V) s i k j l*‖q‖ :=
  CompactScalarGradient.norm_multiply_le s.window _ _ 2 q

theorem norm_multiplyDerivative_le (i k j l m : Fin 4) (q : Lp V 2 (domainMeasure s.U)) :
    ‖multiplyDerivative s i k j l m q‖≤derivativeBound (V := V) s i k j l m*‖q‖ :=
  CompactScalarGradient.norm_multiply_le s.window _ _ 2 q

end
end YangMillsUniqueness.Geometry.MetricCurvatureFluxCoefficients
