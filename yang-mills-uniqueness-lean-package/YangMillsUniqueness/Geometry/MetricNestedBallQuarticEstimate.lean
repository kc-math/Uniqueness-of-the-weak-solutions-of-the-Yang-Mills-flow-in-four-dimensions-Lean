import YangMillsUniqueness.Geometry.UniformParentNestedCutoff
import YangMillsUniqueness.Geometry.MetricCurvatureFirstKatoEstimate

/-! Literal single-ball phi-squared quartic curvature control from genuine
nested cutoffs, native L4 classes and actual full intrinsic derivative
energies. The native curvature L2 norm squared remains explicit. -/
namespace YangMillsUniqueness.Spatial.NativeLpFourthPower
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞)≤4) := ⟨by norm_num⟩
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] (μ : Measure Ω)

theorem integrable_and_norm_four (q : Lp E 4 μ) :
    Integrable (fun x => ‖q x‖^4) μ ∧ ‖q‖^4=∫ x,‖q x‖^4 ∂μ := by
  have hm : MemLp (fun x => ‖q x‖^2) 2 μ := by
    have h := (Lp.memLp q).norm_rpow_div 2
    norm_num [Real.rpow_two] at h
    have hd : (4 : ℝ≥0∞)/2=2 := by
      rw [show (4 : ℝ≥0∞)=2*2 by norm_num,ENNReal.mul_div_cancel_right (by norm_num : (2 : ℝ≥0∞)≠0) (by norm_num : (2 : ℝ≥0∞)≠⊤)]
    rwa [hd] at h
  let z : Lp ℝ 2 μ := hm.toLp (fun x => ‖q x‖^2)
  have hz : z =ᵐ[μ] fun x => ‖q x‖^2 := hm.coeFn_toLp
  have hp : eLpNorm (fun x => ‖q x‖^2) 2 μ=(eLpNorm q 4 μ)^2 := by
    simpa only [Real.rpow_two,ENNReal.ofReal_ofNat,ENNReal.rpow_two,
      show (2 : ℝ≥0∞)*2=4 by norm_num] using
        (eLpNorm_norm_rpow (μ := μ) (p := 2) (q := (2 : ℝ)) q
          (Lp.aestronglyMeasurable q) (by norm_num))
  have hn : ‖z‖=‖q‖^2 := by
    rw [Lp.norm_def,eLpNorm_congr_ae hz,hp,ENNReal.toReal_pow,Lp.norm_def]
  have he : (fun x => ‖z x‖^2)=ᵐ[μ] fun x => ‖q x‖^4 := by
    filter_upwards [hz] with x hx
    rw [hx,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    ring
  have hi : Integrable (fun x => ‖z x‖^2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) z z
  refine ⟨hi.congr he,?_⟩
  calc
    _ = ‖z‖^2 := by rw [hn];ring
    _ = ∫ x,‖z x‖^2 ∂μ := HilbertArrayLp.norm_sq_eq_integral μ z
    _ = _ := integral_congr_ae he

end
end YangMillsUniqueness.Spatial.NativeLpFourthPower

namespace YangMillsUniqueness.Geometry.MetricNestedBallQuarticEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open MetricCurvatureSecondNormComparison
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞)≤4) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) (s : IntrinsicMetricPatch.Patch p) (b : Domain) (r : ℝ) (hr : 0<r)
  (hBU : ball b r⊆s.U)
local notation "sB" => MetricPatchSubdomain.patch s isOpen_ball hBU
local notation "μ" => domainMeasure (ball b r)
local notation "φ" => NestedBallCurvatureCutoff.phi b r hr
local notation "ψ" => NestedBallCurvatureCutoff.psi b r hr
local notation "η" => NestedBallCurvatureCutoff.eta b r hr
local notation "hsψ" => NestedBallCurvatureCutoff.psi_support_ball b r hr
local notation "hsη" => NestedBallCurvatureCutoff.eta_support_ball b r hr
local notation "hψ" => (ContDiffBump.contDiff ψ)
local notation "hη" => (ContDiffBump.contDiff η)
local notation "CGN" => (CovariantSquaredNormGNS.interpolationConstant : ℝ)
local notation "SK" => (CovariantKatoSobolev.scalarConstant : ℝ)

variable (A : MatrixConnection rank) (hA : ∀ n,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x n) (ball b r))
local notation "F" => SmoothConnectionGauge.curvatureField A
local notation "qψ" => MetricCurvatureGNSRowEstimate.curvatureFour p sB A hA ψ hψ (ContDiffBump.hasCompactSupport ψ) hsψ (ball b r)
local notation "qη" => MetricCurvatureGNSRowEstimate.curvatureFour p sB A hA η hη (ContDiffBump.hasCompactSupport η) hsη (ball b r)

def errorCost (χ : Domain → ℝ) : ℝ :=
  256*(MetricCurvatureGNSRowEstimate.differentialBound (rank := rank) p s χ)^2+
    16384*(NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem errorCost_nonneg (χ : Domain → ℝ) : 0≤errorCost (rank := rank) p s χ := by
  unfold errorCost
  positivity

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
include hA in
theorem psi_quartic_integrable_and_eq :
    Integrable (fun x => ψ x^4*‖F x‖^4) μ ∧
      ‖qψ‖^4=∫ x,ψ x^4*‖F x‖^4 ∂μ := by
  have hq := NativeLpFourthPower.integrable_and_norm_four μ qψ
  have he : (fun x => ‖qψ x‖^4)=ᵐ[μ] fun x => ψ x^4*‖F x‖^4 := by
    filter_upwards [SupportedCurvatureCutoffGNS.cutoffFour_ae isOpen_ball ψ hψ (ContDiffBump.hasCompactSupport ψ) hsψ F
      (MetricCurvatureGNSRowEstimate.curvature_smoothOn p sB A hA) (ball b r)] with x hx
    change qψ x=ψ x • F x at hx
    rw [hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (ψ).nonneg,mul_pow]
  exact ⟨hq.1.congr he,hq.2.trans (integral_congr_ae he)⟩

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
include p s hBU hA in
theorem phi_quartic_integrable : Integrable (fun x => φ x^2*‖F x‖^4) μ := by
  have hm : AEStronglyMeasurable (fun x => φ x^2*‖F x‖^4) μ :=
    (((ContDiffBump.contDiff φ (n := (⊤ : ℕ∞))).continuous.continuousOn.pow 2).mul
      ((MetricCurvatureGNSRowEstimate.curvature_smoothOn p sB A hA).continuousOn.norm.pow 4)).aestronglyMeasurable measurableSet_ball
  apply (psi_quartic_integrable_and_eq p s b r hr hBU A hA).1.mono' hm
  exact Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))]
    exact NestedBallCurvatureCutoff.weighted_phi_sq_le_psi_four b r hr F x)

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
include hA in
theorem integral_phi_quartic_le_native :
    (∫ x,φ x^2*‖F x‖^4 ∂μ)≤‖qψ‖^4 := by
  rw [(psi_quartic_integrable_and_eq p s b r hr hBU A hA).2]
  exact integral_mono (phi_quartic_integrable p s b r hr hBU A hA)
    (psi_quartic_integrable_and_eq p s b r hr hBU A hA).1
    (NestedBallCurvatureCutoff.weighted_phi_sq_le_psi_four b r hr F)

def leadingConstant : ℝ := 6*CGN^2*SK^2*MetricIntrinsicCurvatureKatoEstimate.secondFactor p s

def lowerCost (Fq : Lp (TensorFiber rank) 2 μ) : ℝ :=
  6*SK^2*(∫ x,coordinateError p ψ A x ∂μ)+
  6*SK^2*MetricIntrinsicCurvatureKatoEstimate.lowerFactor (rank := rank) p s*
    (∫ x,ψ x^2*firstDensity p A x ∂μ)+
  errorCost (rank := rank) p s ψ*SK^2*
    (2*threeFactor p s*(∫ x,η x^2*firstDensity p A x ∂μ)+errorCost (rank := rank) p s η*‖Fq‖^2)

include hBU hA in
theorem integral_quartic_le (G : ClosedMatrixGroup rank) (hLie : ∀ x∈ball b r,∀ n,A x n∈G.lie)
    (Fq : Lp (TensorFiber rank) 2 μ) (hFq : Fq =ᵐ[μ] F) :
    (∫ x,φ x^2*‖F x‖^4 ∂μ)≤
      leadingConstant p s*‖Fq‖^2*(∫ x,ψ x^2*secondDensity p A x ∂μ)+
        CGN^2*‖Fq‖^2*lowerCost p s b r hr A Fq := by
  have hGN := MetricCurvatureGNSRowEstimate.quartic_hessian_le p sB A hA ψ hψ (ContDiffBump.hasCompactSupport ψ) hsψ
    η hη (ContDiffBump.hasCompactSupport η) hsη G hLie (ψ).contDiff
    (fun x _ => by rw [abs_of_nonneg (ψ).nonneg];exact (ψ).le_one)
    (fun x hx => NestedBallCurvatureCutoff.eta_one_on_psi b r hr hx) Fq hFq
  have hEta : ‖MetricCurvatureGNSRowEstimate.outerFour p sB A hA η hη (ContDiffBump.hasCompactSupport η) hsη (ball b r)‖^2≤
      SK^2*(2*threeFactor p s*(∫ x,η x^2*firstDensity p A x ∂μ)+errorCost (rank := rank) p s η*‖Fq‖^2) :=
    MetricCurvatureFirstKatoEstimate.norm_curvatureFour_sq_le p sB A hA η hη (ContDiffBump.hasCompactSupport η) hsη G hLie
      (η).contDiff (fun x _ => by rw [abs_of_nonneg (η).nonneg];exact (η).le_one) Fq hFq
  have hhi : ‖qψ‖^4≤CGN^2*‖Fq‖^2*
      (2*SK^2*MetricCurvatureGNSRowEstimate.hessianCost p sB A ψ+
        errorCost (rank := rank) p s ψ*(SK^2*(2*threeFactor p s*
          (∫ x,η x^2*firstDensity p A x ∂μ)+errorCost (rank := rank) p s η*‖Fq‖^2))) := by
    exact hGN.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hEta (errorCost_nonneg p s ψ)) _)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  apply (integral_phi_quartic_le_native p s b r hr hBU A hA).trans (hhi.trans_eq ?_)
  unfold leadingConstant lowerCost MetricCurvatureGNSRowEstimate.hessianCost
  change CGN^2*‖Fq‖^2*(2*SK^2*(3*MetricIntrinsicCurvatureKatoEstimate.secondFactor p s*
    (∫ x,ψ x^2*secondDensity p A x ∂μ)+3*(∫ x,coordinateError p ψ A x ∂μ)+
      3*MetricIntrinsicCurvatureKatoEstimate.lowerFactor (rank := rank) p s*(∫ x,ψ x^2*firstDensity p A x ∂μ))+
    errorCost (rank := rank) p s ψ*(SK^2*(2*threeFactor p s*(∫ x,η x^2*firstDensity p A x ∂μ)+
      errorCost (rank := rank) p s η*‖Fq‖^2)))=_
  ring

end
end YangMillsUniqueness.Geometry.MetricNestedBallQuarticEstimate
