import YangMillsUniqueness.Geometry.MetricCurvatureDerivativeHodgeBounds
import YangMillsUniqueness.Geometry.MetricCurvatureDerivativeCutoffHodge

/-! The literal cutoff curl/divergence energies are controlled by actual
curvature, source-gradient, background and annular terms. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureDerivativeCutoffBounds
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open MetricCurvatureDerivativeHodgeData MetricCurvatureNoether MetricChristoffelCurvature
open MetricOneFormWeitzenbock MetricOneFormCompactGreen MetricOneFormHodgeEnergy
open MetricCurvatureDerivativeHodgeBounds MetricCurvatureDerivativeCutoffHodge
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ}

theorem norm_two_sq_le {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a+b‖^2 ≤ 2*‖a‖^2+2*‖b‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (a+b)) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) (s : IntrinsicMetricPatch.Patch p) (A : MatrixConnection rank) (φ : Domain → ℝ)

def curlRaw (x : Domain) : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
  ‖exterior A (field p A i j) x m n‖^2
def divRaw (x : Domain) : ℝ := ∑ i : Fin 4, ∑ j : Fin 4,
  ‖oneCodifferential (metric p) A (field p A i j) x‖^2
def cutoffCurlRaw (x : Domain) : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
  ‖exterior A (MetricCurvatureSecondNormComparison.cutoffField p φ A i j) x m n‖^2
def cutoffDivRaw (x : Domain) : ℝ := ∑ i : Fin 4, ∑ j : Fin 4,
  ‖oneCodifferential (metric p) A (MetricCurvatureSecondNormComparison.cutoffField p φ A i j) x‖^2

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem sum_cutoffError (x : Domain) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
      ‖testDerivative φ x m • field p A i j x n‖^2) =
        MetricCurvatureSecondNormComparison.coordinateError p φ A x := by
  rw [MetricCodifferentialFluxIdentity.sum_two_two]
  exact MetricCurvatureSecondNormComparison.sum_coordinateError p φ A x

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem sum_cutoffError_reverse (x : Domain) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
      ‖testDerivative φ x n • field p A i j x m‖^2) =
        MetricCurvatureSecondNormComparison.coordinateError p φ A x := by
  have he : (∑ i : Fin 4, ∑ j : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
      ‖testDerivative φ x n • field p A i j x m‖^2) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
        ‖testDerivative φ x m • field p A i j x n‖^2 :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_comm))
  exact he.trans (sum_cutoffError p A φ x)

theorem cutoffCurlRaw_le {x : Domain} (hx : x ∈ s.U) (hφ : DifferentiableAt ℝ φ x)
    (hA : ∀ a, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y a) x) :
    cutoffCurlRaw p A φ x ≤ 3*φ x^2*curlRaw p A x +
      6*MetricCurvatureSecondNormComparison.coordinateError p φ A x := by
  have hn (i j m n : Fin 4) :
      ‖exterior A (MetricCurvatureSecondNormComparison.cutoffField p φ A i j) x m n‖^2 ≤
        3*(‖testDerivative φ x m • field p A i j x n‖^2 +
          ‖testDerivative φ x n • field p A i j x m‖^2 +
            ‖φ x • exterior A (field p A i j) x m n‖^2) := by
    change ‖exterior A (fun y a => φ y • field p A i j y a) x m n‖^2 ≤ _
    rw [MetricCurvatureDerivativeHodgeBounds.exterior_smul A φ (field p A i j) hφ
      (fun n => (field_smoothAt p A (s.patch_target hx) hA i j n).differentiableAt (by simp))]
    simpa only [sub_eq_add_neg,norm_neg] using MetricCutoffCovariantGradient.norm_three_sq_le
      (testDerivative φ x m • field p A i j x n) (-(testDerivative φ x n • field p A i j x m))
      (φ x • exterior A (field p A i j) x m n)
  calc
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
        3*(‖testDerivative φ x m • field p A i j x n‖^2 +
          ‖testDerivative φ x n • field p A i j x m‖^2 + ‖φ x • exterior A (field p A i j) x m n‖^2) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Finset.sum_le_sum
        (fun m _ => Finset.sum_le_sum (fun n _ => hn i j m n))))
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_cutoffError, sum_cutoffError_reverse]
      simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs, ← Finset.mul_sum]
      unfold curlRaw
      ring

theorem cutoffDivRaw_le {x : Domain} (hx : x ∈ s.U) (hφ : DifferentiableAt ℝ φ x)
    (hA : ∀ a, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y a) x) :
    cutoffDivRaw p A φ x ≤ 2*φ x^2*divRaw p A x +
      2*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*
        MetricCurvatureSecondNormComparison.coordinateError p φ A x := by
  have hn (i j : Fin 4) :
      ‖oneCodifferential (metric p) A (MetricCurvatureSecondNormComparison.cutoffField p φ A i j) x‖^2 ≤
        2*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*
          (∑ m : Fin 4, ∑ n : Fin 4, ‖testDerivative φ x m • field p A i j x n‖^2) +
            2*φ x^2*‖oneCodifferential (metric p) A (field p A i j) x‖^2 := by
    change ‖oneCodifferential (metric p) A (fun y a => φ y • field p A i j y a) x‖^2 ≤ _
    rw [MetricCurvatureDerivativeHodgeBounds.codifferential_smul (metric p) A φ (field p A i j) hφ
      (fun n => (field_smoothAt p A (s.patch_target hx) hA i j n).differentiableAt (by simp))]
    have h := norm_two_sq_le
      (-(∑ m : Fin 4, ∑ n : Fin 4, (metric p x)⁻¹ m n • (testDerivative φ x m • field p A i j x n)))
      (φ x • oneCodifferential (metric p) A (field p A i j) x)
    have hc := contraction_norm_sq_le p s (s.patch_compact hx) (fun m n => testDerivative φ x m • field p A i j x n)
    simp only [norm_neg,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h
    linarith only [h,hc]
  calc
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4,
        (2*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*
          (∑ m : Fin 4, ∑ n : Fin 4, ‖testDerivative φ x m • field p A i j x n‖^2) +
            2*φ x^2*‖oneCodifferential (metric p) A (field p A i j) x‖^2) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hn i j))
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_cutoffError]
      unfold divRaw
      ring

theorem exteriorDensitySum_le_raw {x : Domain} (hx : x ∈ s.K) :
    exteriorDensitySum p A φ x ≤ (twoUpper p s/2)*cutoffCurlRaw p A φ x := by
  have hn (i j : Fin 4) :
      exteriorDensity p A (MetricCurvatureSecondNormComparison.cutoffField p φ A i j) x ≤
        (twoUpper p s/2)*(∑ m : Fin 4, ∑ n : Fin 4,
          ‖exterior A (MetricCurvatureSecondNormComparison.cutoffField p φ A i j) x m n‖^2) := by
    let R : TensorFiber rank := WithLp.toLp 2 (fun m => WithLp.toLp 2
      (fun n => exterior A (MetricCurvatureSecondNormComparison.cutoffField p φ A i j) x m n))
    have h := (s.tensor_pointwise_bounds hx R).2
    rw [RiemannianChartVolume.density_eq p (s.compact_target hx)] at h
    simp only [R,PiLp.norm_sq_eq_of_L2,PiLp.toLp_apply] at h
    change ChartMetricGram.density (metric p) x * ManifoldIntrinsicEnergy.tensorNormSq p x
      (exterior A (MetricCurvatureSecondNormComparison.cutoffField p φ A i j) x) ≤ _ at h
    unfold exteriorDensity twoUpper
    nlinarith only [h]
  exact (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hn i j))).trans_eq (by
    simp only [← Finset.mul_sum, cutoffCurlRaw])

theorem codifferentialDensitySum_le_raw {x : Domain} (hx : x ∈ s.K) :
    codifferentialDensitySum p A φ x ≤ s.densityUpper*cutoffDivRaw p A φ x := by
  have hρ : ChartMetricGram.density (metric p) x ≤ s.densityUpper := by
    rw [← RiemannianChartVolume.density_eq p (s.compact_target hx)]
    exact s.density_le_upper hx
  exact (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_right hρ (sq_nonneg
      ‖oneCodifferential (metric p) A (MetricCurvatureSecondNormComparison.cutoffField p φ A i j) x‖)))).trans_eq (by
        simp only [← Finset.mul_sum, cutoffDivRaw])

theorem curlRaw_le {x : Domain} (hx : x ∈ s.U)
    (hA : ∀ a, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y a) x) :
    curlRaw p A x ≤ 256*(16*‖SmoothConnectionGauge.curvatureField A x‖^4 +
      4*(backgroundTotal (rank := rank) p s)^2*‖SmoothConnectionGauge.curvatureField A x‖^2 +
        512*(NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2*MetricCurvatureSecondNormComparison.firstRaw p A x) := by
  exact (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Finset.sum_le_sum
    (fun m _ => Finset.sum_le_sum (fun n _ => curl_norm_sq_le p s hx A hA i j m n))))).trans_eq (by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring)

theorem exteriorDensitySum_le {x : Domain} (hx : x ∈ s.U) (hφ : DifferentiableAt ℝ φ x)
    (hA : ∀ a, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y a) x) :
    exteriorDensitySum p A φ x ≤
      (6144*twoUpper p s)*(φ x^2*‖SmoothConnectionGauge.curvatureField A x‖^4) +
        (1536*twoUpper p s*(backgroundTotal (rank := rank) p s)^2)*(φ x^2*‖SmoothConnectionGauge.curvatureField A x‖^2) +
          (196608*twoUpper p s*(NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2)*
            (φ x^2*MetricCurvatureSecondNormComparison.firstRaw p A x) +
              (3*twoUpper p s)*MetricCurvatureSecondNormComparison.coordinateError p φ A x := by
  have h1 := cutoffCurlRaw_le p s A φ hx hφ hA
  have h2 := mul_le_mul_of_nonneg_left (curlRaw_le p s A hx hA)
    (mul_nonneg (show (0 : ℝ)≤3 by norm_num) (sq_nonneg (φ x)))
  have h3 := exteriorDensitySum_le_raw p s A φ (s.patch_compact hx)
  have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 _))
    (div_nonneg (twoUpper_nonneg p s) (by norm_num : (0 : ℝ)≤2))
  exact h3.trans (h4.trans_eq (by ring))

theorem intrinsic_row_square_le {x : Domain} (hx : x ∈ s.K) (P : MatrixConnection rank) :
    (∑ m : Fin 4, ∑ n : Fin 4, ‖oneDerivative (metric p) A P x m n‖^2) ≤
      MetricCutoffCovariantGradient.twoFactor p s * gradientDensity p A P x := by
  let R : TensorFiber rank := WithLp.toLp 2 (fun m => WithLp.toLp 2 (fun n => oneDerivative (metric p) A P x m n))
  have h := MetricCutoffCovariantGradient.tensor_norm_sq_le p s hx R
  rw [RiemannianChartVolume.density_eq p (s.compact_target hx)] at h
  rw [gradientDensity_eq_normSq p A P (s.compact_target hx)]
  simpa only [R,PiLp.norm_sq_eq_of_L2,PiLp.toLp_apply] using h

end
end YangMillsUniqueness.Geometry.MetricCurvatureDerivativeCutoffBounds

namespace YangMillsUniqueness.Geometry.FixedRoughSmoothCurvatureDerivativeCutoffBounds
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open MetricCurvatureDerivativeHodgeData MetricCurvatureNoether MetricCurvatureSecondTrace
open MetricOneFormWeitzenbock MetricOneFormCompactGreen MetricCurvatureDerivativeHodgeBounds
open MetricCurvatureDerivativeCutoffHodge MetricCurvatureDerivativeCutoffBounds JointSmoothCurvatureTimeVariation
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x ∈ G.carrier)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K ⊆ V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × Domain => B z.1 z.2 j) (Ioo 0 T ×ˢ V))
  (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hLie : ∀ t ∈ Ioo 0 T, ∀ x ∈ V, ∀ j, B t x j ∈ G.lie)
  (hImage : ∀ t ∈ Ioo 0 T, MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.valueField (B t))
local notation "s" => CompactBundleCover.patches i
local notation "p" => CompactBundleCover.centers i

include hV hKV hB hw hLie hImage in
theorem source_divRaw_le (hT : 0 < T) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {x : Domain} (hx : x ∈ (s).U) :
    divRaw p (B t) x ≤
      (16*MetricCutoffCovariantGradient.twoFactor p s)*gradientDensity p (B t) (velocity B t) x +
        1024*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*‖SmoothConnectionGauge.curvatureField (B t) x‖^4 +
          256*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*(backgroundTotal (rank := rank) p s)^2*
            ‖SmoothConnectionGauge.curvatureField (B t) x‖^2 +
              4096*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*
                (NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2*
                  MetricCurvatureSecondNormComparison.firstRaw p (B t) x := by
  have hext := exterior_raw_le p (B t) (velocity B t) x
  have hgrad := intrinsic_row_square_le p s (B t) ((s).patch_compact hx) (velocity B t)
  have hp := hext.trans (mul_le_mul_of_nonneg_left hgrad (by norm_num : (0 : ℝ)≤4))
  have hs := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin 4))) =>
    Finset.sum_le_sum (fun b (_ : b ∈ (Finset.univ : Finset (Fin 4))) =>
      FixedRoughSmoothCurvatureDerivativeHodgeBounds.source_codifferential_norm_sq_le G c i S D hG u hV hKV B hB
        hw hLie hImage hT ht hx a b))
  have h := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ)≤4)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact hs.trans ((add_le_add_left (add_le_add_left (add_le_add_left h _) _) _).trans_eq (by ring))

include hV hKV hB hw hLie hImage in
theorem source_codifferentialDensitySum_le (φ : Domain → ℝ) (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {x : Domain} (hx : x ∈ (s).U) (hφ : DifferentiableAt ℝ φ x) :
    codifferentialDensitySum p (B t) φ x ≤
      (32*(s).densityUpper*MetricCutoffCovariantGradient.twoFactor p s)*
        (φ x^2*gradientDensity p (B t) (velocity B t) x) +
          (2048*(s).densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2)*
            (φ x^2*‖SmoothConnectionGauge.curvatureField (B t) x‖^4) +
              (512*(s).densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*
                (backgroundTotal (rank := rank) p s)^2)*(φ x^2*‖SmoothConnectionGauge.curvatureField (B t) x‖^2) +
                  (8192*(s).densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*
                    (NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2)*
                      (φ x^2*MetricCurvatureSecondNormComparison.firstRaw p (B t) x) +
                        (2*(s).densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2)*
                          MetricCurvatureSecondNormComparison.coordinateError p φ (B t) x := by
  have hA (a : Fin 4) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => B t y a) x :=
    (JointSmoothSourceVelocity.spatial_smooth B hB ht a).contDiffAt
      (hV.mem_nhds (hKV ((s).patch_compact hx)))
  have h1 := cutoffDivRaw_le p s (B t) φ hx hφ hA
  have h2 := mul_le_mul_of_nonneg_left (source_divRaw_le G c i S D hG u hV hKV B hB
    hw hLie hImage hT ht hx) (mul_nonneg (show (0 : ℝ)≤2 by norm_num) (sq_nonneg (φ x)))
  have h3 := codifferentialDensitySum_le_raw p s (B t) φ ((s).patch_compact hx)
  have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 _)) (s).densityUpper_pos.le
  exact h3.trans (h4.trans_eq (by ring))

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothCurvatureDerivativeCutoffBounds
