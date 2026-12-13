import YangMillsUniqueness.Geometry.MetricCurvatureGNSRowEstimate
import YangMillsUniqueness.Geometry.UniformParentNestedCutoff

/-! Literal cutoff differential errors are bounded by the same intrinsic
first curvature energy under an actual outer plateau. No connection-size
or elliptic estimate is supplied. The coefficient is allowed to depend
on the chosen cutoff, since it multiplies only the lower-order energy. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureAnnularEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open MetricCurvatureDerivativeHodgeData MetricCurvatureSecondNormComparison
open IntrinsicThreeTensorChartTransport
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) (s : IntrinsicMetricPatch.Patch p)

def coefficient (φ : Domain → ℝ) : ℝ :=
  256*(MetricCurvatureGNSRowEstimate.differentialBound (rank := rank) p s φ)^2*threeFactor p s

theorem coefficient_nonneg (φ : Domain → ℝ) : 0≤coefficient (rank := rank) p s φ := by
  unfold coefficient threeFactor
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (div_nonneg (pow_nonneg s.traceBound_pos.le 3) s.densityLower_pos.le)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem firstDensity_nonneg {x : Domain} (hx : x∈s.K) (A : MatrixConnection rank) :
    0≤firstDensity p A x :=
  mul_nonneg (RiemannianChartVolume.density_nonneg p x)
    (three_nonneg p (s.compact_target hx) _)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem differential_field_le (φ : Domain → ℝ) (hφ : ContDiff ℝ 1 φ)
    {x : Domain} (hx : x∈s.K) (A : MatrixConnection rank) (m n i j : Fin 4) :
    ‖testDerivative φ x m • field p A i j x n‖≤
      MetricCurvatureGNSRowEstimate.differentialBound (rank := rank) p s φ*‖firstArray p A x‖ := by
  have h := MetricCurvatureGNSRowEstimate.differential_action_le p s φ hφ hx (firstArray p A x n) m i j
  change ‖testDerivative φ x m • field p A i j x n‖≤
    MetricCurvatureGNSRowEstimate.differentialBound (rank := rank) p s φ*‖firstArray p A x n‖ at h
  exact h.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (firstArray p A x) n)
    (MetricCurvatureGNSRowEstimate.differentialBound_nonneg p s φ))

theorem coordinateError_le (φ : Domain → ℝ) (hφ : ContDiff ℝ 1 φ)
    {x : Domain} (hx : x∈s.K) (A : MatrixConnection rank) :
    coordinateError p φ A x≤coefficient (rank := rank) p s φ*firstDensity p A x := by
  have hraw : coordinateError p φ A x≤
      (256*(MetricCurvatureGNSRowEstimate.differentialBound (rank := rank) p s φ)^2)*firstRaw p A x := by
    rw [←sum_coordinateError p φ A x]
    calc
      _ ≤ ∑ m : Fin 4,∑ n : Fin 4,∑ i : Fin 4,∑ j : Fin 4,
          (MetricCurvatureGNSRowEstimate.differentialBound (rank := rank) p s φ*‖firstArray p A x‖)^2 :=
        Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => Finset.sum_le_sum
          (fun i _ => Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _)
            (differential_field_le p s φ hφ hx A m n i j) 2))))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow,firstArray_norm_sq]
        ring
  exact hraw.trans ((mul_le_mul_of_nonneg_left (firstRaw_le p s hx A)
    (mul_nonneg (by norm_num : (0 : ℝ)≤256) (sq_nonneg _))).trans_eq (by unfold coefficient;ring))

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem coordinateError_zero_off (φ : Domain → ℝ) (A : MatrixConnection rank)
    {x : Domain} (hx : x∉tsupport φ) : coordinateError p φ A x=0 := by
  simp only [coordinateError,testDerivative,fderiv_of_notMem_tsupport ℝ hx,
    zero_apply,zero_pow (by norm_num : 2≠0),Finset.sum_const_zero,zero_mul]

/-- The actual outer plateau controls every point of the derivative support. -/
theorem coordinateError_le_outer (φ : Domain → ℝ) (hφ : ContDiff ℝ 1 φ)
    (θ : Domain → ℝ) (hθ : ∀ x∈tsupport φ,θ x=1)
    {x : Domain} (hx : x∈s.K) (A : MatrixConnection rank) :
    coordinateError p φ A x≤coefficient (rank := rank) p s φ*(θ x^2*firstDensity p A x) := by
  by_cases hs : x∈tsupport φ
  · simpa only [hθ x hs,one_pow,one_mul] using coordinateError_le p s φ hφ hx A
  · rw [coordinateError_zero_off p φ A hs]
    exact mul_nonneg (coefficient_nonneg p s φ) (mul_nonneg (sq_nonneg _) (firstDensity_nonneg p s hx A))

variable (A : MatrixConnection rank)
  (hA : ∀ n,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x n) s.U)
  (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
  (hsφ : tsupport φ⊆s.U)
  (θ : Domain → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
  (hsθ : tsupport θ⊆s.U) (hplateau : ∀ x∈tsupport φ,θ x=1)

include hA hφ hcφ hsφ hθ hcθ hsθ hplateau in
theorem integral_coordinateError_le_outer {W : Set Domain} (hWopen : IsOpen W) (hW : W⊆s.U) :
    (∫ x,coordinateError p φ A x ∂domainMeasure W)≤
      coefficient (rank := rank) p s φ*(∫ x,θ x^2*firstDensity p A x ∂domainMeasure W) := by
  have hiE : Integrable (coordinateError p φ A) (domainMeasure W) :=
    (coordinateError_integrable p s A hA φ hφ hcφ hsφ).mono_measure (Measure.restrict_mono hW le_rfl)
  have hiM : Integrable (fun x => θ x^2*firstDensity p A x) (domainMeasure W) :=
    (firstDensity_integrable p s A hA θ hθ hcθ hsθ).mono_measure (Measure.restrict_mono hW le_rfl)
  calc
    _ ≤ ∫ x,coefficient (rank := rank) p s φ*(θ x^2*firstDensity p A x) ∂domainMeasure W :=
      integral_mono_ae hiE (hiM.const_mul _) (by
        filter_upwards [ae_restrict_mem hWopen.measurableSet] with x hx
        exact coordinateError_le_outer p s φ (hφ.of_le (by simp)) θ hplateau
          (s.patch_compact (hW hx)) A)
    _ = _ := integral_const_mul _ _

end
end YangMillsUniqueness.Geometry.MetricCurvatureAnnularEstimate

namespace YangMillsUniqueness.Geometry.MetricNestedBallAnnularEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open MetricCurvatureSecondNormComparison
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) (s : IntrinsicMetricPatch.Patch p) (b : Domain) (r : ℝ) (hr : 0<r)
  (hBU : ball b r⊆s.U) (A : MatrixConnection rank)
  (hA : ∀ n,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x n) (ball b r))
local notation "sB" => MetricPatchSubdomain.patch s isOpen_ball hBU
local notation "φ" => NestedBallCurvatureCutoff.phi b r hr
local notation "ψ" => NestedBallCurvatureCutoff.psi b r hr
local notation "η" => NestedBallCurvatureCutoff.eta b r hr

include hBU hA in
theorem phi_error_le_psi :
    (∫ x,coordinateError p φ A x ∂domainMeasure (ball b r))≤
      MetricCurvatureAnnularEstimate.coefficient (rank := rank) p s φ*
        (∫ x,ψ x^2*firstDensity p A x ∂domainMeasure (ball b r)) :=
  MetricCurvatureAnnularEstimate.integral_coordinateError_le_outer p sB A hA
    φ (φ).contDiff (φ).hasCompactSupport (NestedBallCurvatureCutoff.phi_support_ball b r hr)
    ψ (ψ).contDiff (ψ).hasCompactSupport (NestedBallCurvatureCutoff.psi_support_ball b r hr)
    (fun _ hx => NestedBallCurvatureCutoff.psi_one_on_phi b r hr hx) isOpen_ball subset_rfl

include hBU hA in
theorem psi_error_le_eta :
    (∫ x,coordinateError p ψ A x ∂domainMeasure (ball b r))≤
      MetricCurvatureAnnularEstimate.coefficient (rank := rank) p s ψ*
        (∫ x,η x^2*firstDensity p A x ∂domainMeasure (ball b r)) :=
  MetricCurvatureAnnularEstimate.integral_coordinateError_le_outer p sB A hA
    ψ (ψ).contDiff (ψ).hasCompactSupport (NestedBallCurvatureCutoff.psi_support_ball b r hr)
    η (η).contDiff (η).hasCompactSupport (NestedBallCurvatureCutoff.eta_support_ball b r hr)
    (fun _ hx => NestedBallCurvatureCutoff.eta_one_on_psi b r hr hx) isOpen_ball subset_rfl

end
end YangMillsUniqueness.Geometry.MetricNestedBallAnnularEstimate
