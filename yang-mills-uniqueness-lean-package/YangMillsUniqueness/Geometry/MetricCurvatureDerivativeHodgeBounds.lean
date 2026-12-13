import YangMillsUniqueness.Geometry.MetricCurvatureSecondNormComparison
import YangMillsUniqueness.Geometry.MetricIntrinsicCurvatureKatoEstimate

/-! Actual pointwise curl/divergence bounds for first curvature derivatives.
All fixed background actions and curvature-slot Christoffels remain. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureDerivativeHodgeBounds
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open MetricCurvatureDerivativeHodgeData MetricCurvatureNoether MetricChristoffelCurvature
open MetricTensorCovariantCommutation MetricCurvatureSecondTrace
open MetricOneFormWeitzenbock MetricOneFormCompactGreen
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ}

theorem norm_four_sq_le {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a+b+c+d‖^2 ≤ 4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg (a+b+c+d))
    ((norm_add_le (a+b+c) d).trans (add_le_add_left
      ((norm_add_le (a+b) c).trans (add_le_add_left (norm_add_le a b) _)) _)) 2
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖a‖-‖d‖),
    sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖b‖-‖d‖),sq_nonneg (‖c‖-‖d‖)]

theorem curvature_component_le (A : MatrixConnection rank) (x : Domain) (i j : Fin 4) :
    ‖CoordinateCurvature.curvature A x i j‖ ≤ ‖SmoothConnectionGauge.curvatureField A x‖ :=
  (PiLp.norm_apply_le (SmoothConnectionGauge.curvatureField A x i) j).trans
    (PiLp.norm_apply_le (SmoothConnectionGauge.curvatureField A x) i)

theorem curvature_bracket_le (A : MatrixConnection rank) (x : Domain) (i j k l : Fin 4) :
    ‖⁅CoordinateCurvature.curvature A x i j,CoordinateCurvature.curvature A x k l⁆‖ ≤
      2*‖SmoothConnectionGauge.curvatureField A x‖^2 := by
  exact (Reuse.LpCommutator.norm_commutator_le _ _).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (curvature_component_le A x i j) (by norm_num : (0 : ℝ)≤2))
    (curvature_component_le A x k l) (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem exterior_smul (A : MatrixConnection rank) (φ : Domain → ℝ) (P : MatrixConnection rank)
    {x : Domain} (hφ : DifferentiableAt ℝ φ x)
    (hP : ∀ n, DifferentiableAt ℝ (fun y => P y n) x) (m n : Fin 4) :
    MetricOneFormWeitzenbock.exterior A (fun y a => φ y • P y a) x m n =
      testDerivative φ x m • P x n - testDerivative φ x n • P x m + φ x • MetricOneFormWeitzenbock.exterior A P x m n := by
  simp only [MetricOneFormWeitzenbock.exterior, NodeIntrinsicCurvatureDerivative.covDerivative_smul A φ _ x hφ (hP n),
    NodeIntrinsicCurvatureDerivative.covDerivative_smul A φ _ x hφ (hP m), smul_sub]
  abel

theorem codifferential_smul (g : MetricField) (A : MatrixConnection rank)
    (φ : Domain → ℝ) (P : MatrixConnection rank) {x : Domain} (hφ : DifferentiableAt ℝ φ x)
    (hP : ∀ n, DifferentiableAt ℝ (fun y => P y n) x) :
    oneCodifferential g A (fun y a => φ y • P y a) x =
      -(∑ m : Fin 4, ∑ n : Fin 4, (g x)⁻¹ m n • (testDerivative φ x m • P x n)) +
        φ x • oneCodifferential g A P x := by
  have he : (∑ m : Fin 4, ∑ n : Fin 4, (g x)⁻¹ m n • (φ x • oneDerivative g A P x m n)) =
      φ x • ∑ m : Fin 4, ∑ n : Fin 4, (g x)⁻¹ m n • oneDerivative g A P x m n := by
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => by rw [mul_comm]))
  simp only [oneCodifferential, oneDerivative_smul g A φ P hφ hP, smul_add, Finset.sum_add_distrib, he,
    smul_neg]
  abel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) (s : IntrinsicMetricPatch.Patch p)

def backgroundRowBound (m n : Fin 4) (a : Pair) : ℝ :=
  ∑ b : Pair, MetricTensorCovariantCommutation.curvatureBound (rank := rank) p s m n a b
def backgroundTotal : ℝ := ∑ m : Fin 4, ∑ n : Fin 4, ∑ a : Pair, backgroundRowBound (rank := rank) p s m n a

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem backgroundRowBound_nonneg (m n : Fin 4) (a : Pair) :
    0 ≤ backgroundRowBound (rank := rank) p s m n a :=
  Finset.sum_nonneg (fun b _ => MetricTensorCovariantCommutation.curvatureBound_nonneg p s m n a b)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem backgroundTotal_nonneg : 0 ≤ backgroundTotal (rank := rank) p s :=
  Finset.sum_nonneg (fun m _ => Finset.sum_nonneg (fun n _ => Finset.sum_nonneg
    (fun a _ => backgroundRowBound_nonneg p s m n a)))

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem backgroundRowBound_le_total (m n : Fin 4) (a : Pair) :
    backgroundRowBound (rank := rank) p s m n a ≤ backgroundTotal (rank := rank) p s :=
  (Finset.single_le_sum (fun b _ => backgroundRowBound_nonneg p s m n b) (Finset.mem_univ a)).trans
    ((Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun b _ =>
      backgroundRowBound_nonneg p s m k b)) (Finset.mem_univ n)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => Finset.sum_nonneg
        (fun b _ => backgroundRowBound_nonneg p s k l b))) (Finset.mem_univ m)))

theorem background_term_le {x : Domain} (hx : x ∈ s.K) (A : MatrixConnection rank)
    (m n : Fin 4) (a b : Pair) :
    ‖backgroundCurvature (background p) x m n a b • CoordinateCurvature.curvature A x b.1 b.2‖ ≤
      MetricTensorCovariantCommutation.curvatureBound (rank := rank) p s m n a b *
        ‖SmoothConnectionGauge.curvatureField A x‖ := by
  let L := CompactScalarGradient.scalarField (V := MatrixFiber rank)
    (fun y => backgroundCurvature (background p) y m n a b)
  have hL : ContinuousOn L s.window.chart.source :=
    CompactScalarGradient.scalarField_continuousOn s.window (backgroundCurvature_smooth p m n a b).continuousOn
  exact (((L x).le_opNorm (CoordinateCurvature.curvature A x b.1 b.2)).trans
    (mul_le_mul_of_nonneg_right (CompactChartOperator.norm_le_bound s.window L hL hx) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (curvature_component_le A x b.1 b.2)
        (MetricTensorCovariantCommutation.curvatureBound_nonneg p s m n a b))

theorem background_sum_le {x : Domain} (hx : x ∈ s.K) (A : MatrixConnection rank)
    (m n : Fin 4) (a : Pair) :
    ‖∑ b : Pair, backgroundCurvature (background p) x m n a b • CoordinateCurvature.curvature A x b.1 b.2‖ ≤
      backgroundTotal (rank := rank) p s * ‖SmoothConnectionGauge.curvatureField A x‖ := by
  calc
    _ ≤ ∑ b : Pair, ‖backgroundCurvature (background p) x m n a b • CoordinateCurvature.curvature A x b.1 b.2‖ := norm_sum_le _ _
    _ ≤ ∑ b : Pair, MetricTensorCovariantCommutation.curvatureBound (rank := rank) p s m n a b *
        ‖SmoothConnectionGauge.curvatureField A x‖ := Finset.sum_le_sum (fun b _ => background_term_le p s hx A m n a b)
    _ = backgroundRowBound (rank := rank) p s m n a * ‖SmoothConnectionGauge.curvatureField A x‖ := by
      rw [backgroundRowBound, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (backgroundRowBound_le_total p s m n a) (norm_nonneg _)

theorem curl_norm_sq_le {x : Domain} (hx : x ∈ s.U) (A : MatrixConnection rank)
    (hA : ∀ a, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y a) x) (i j m n : Fin 4) :
    ‖exterior A (field p A i j) x m n‖^2 ≤
      16*‖SmoothConnectionGauge.curvatureField A x‖^4 +
        4*(backgroundTotal (rank := rank) p s)^2*‖SmoothConnectionGauge.curvatureField A x‖^2 +
          512*(NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2*
            MetricCurvatureSecondNormComparison.firstRaw p A x := by
  rw [exterior_eq_curvature p A (s.patch_target hx) hA]
  have h := norm_four_sq_le
    (⁅CoordinateCurvature.curvature A x m n,CoordinateCurvature.curvature A x i j⁆)
    (-(∑ a : Pair, backgroundCurvature (background p) x m n (i,j) a • CoordinateCurvature.curvature A x a.1 a.2))
    (curvatureSlotCorrection p A i j x m n) (-curvatureSlotCorrection p A i j x n m)
  simp only [norm_neg] at h
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (curvature_bracket_le A x m n i j) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (background_sum_le p s (s.patch_compact hx) A m n (i,j)) 2
  have h3 := pow_le_pow_left₀ (norm_nonneg _)
    (MetricCurvatureSecondNormComparison.correction_norm_le p s (s.patch_compact hx) A i j m n) 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _)
    (MetricCurvatureSecondNormComparison.correction_norm_le p s (s.patch_compact hx) A i j n m) 2
  rw [mul_pow, MetricCurvatureSecondNormComparison.firstArray_norm_sq] at h3 h4
  simp only [mul_pow] at h1 h2
  simp only [sub_eq_add_neg] at ⊢
  nlinarith only [h,h1,h2,h3,h4]

theorem contraction_le {x : Domain} (hx : x ∈ s.K)
    (R : Fin 4 → Fin 4 → MatrixFiber rank) (b : ℝ) (hR : ∀ m n, ‖R m n‖ ≤ b) :
    ‖∑ m : Fin 4, ∑ n : Fin 4, (metric p x)⁻¹ m n • R m n‖ ≤
      MetricSourceCurvatureReactionEstimate.inverseTotal s * b := by
  calc
    _ ≤ ∑ m : Fin 4, ∑ n : Fin 4, ‖(metric p x)⁻¹ m n • R m n‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m _ => norm_sum_le _ _))
    _ ≤ ∑ m : Fin 4, ∑ n : Fin 4, MetricSourceCurvatureReactionEstimate.inverseEntryBound s m n * b := by
      apply Finset.sum_le_sum
      intro m _
      apply Finset.sum_le_sum
      intro n _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (MetricSourceCurvatureReactionEstimate.inverse_entry_le s hx m n) (hR m n)
        (norm_nonneg _) (MetricSourceCurvatureReactionEstimate.inverseEntryBound_nonneg s m n)
    _ = _ := by
      simp only [MetricSourceCurvatureReactionEstimate.inverseTotal, Finset.sum_mul]

theorem gauge_action_le {x : Domain} (hx : x ∈ s.K) (A : MatrixConnection rank) (i j : Fin 4) :
    ‖gaugeCurvatureAction p A x i j‖ ≤
      4 * MetricSourceCurvatureReactionEstimate.inverseTotal s * ‖SmoothConnectionGauge.curvatureField A x‖^2 := by
  have h := contraction_le p s hx
    (fun m n => ⁅CoordinateCurvature.curvature A x m i,CoordinateCurvature.curvature A x n j⁆ -
      ⁅CoordinateCurvature.curvature A x m j,CoordinateCurvature.curvature A x n i⁆)
    (4*‖SmoothConnectionGauge.curvatureField A x‖^2) (fun m n =>
      (norm_sub_le _ _).trans ((add_le_add (curvature_bracket_le A x m i n j)
        (curvature_bracket_le A x m j n i)).trans_eq (by ring)))
  exact h.trans_eq (by ring)

theorem background_action_le {x : Domain} (hx : x ∈ s.K) (A : MatrixConnection rank) (i j : Fin 4) :
    ‖backgroundCurvatureAction p A x i j‖ ≤
      2 * MetricSourceCurvatureReactionEstimate.inverseTotal s * backgroundTotal (rank := rank) p s *
        ‖SmoothConnectionGauge.curvatureField A x‖ := by
  have h1 := contraction_le p s hx
    (fun m n => ∑ a : Pair, backgroundCurvature (background p) x m i (n,j) a • CoordinateCurvature.curvature A x a.1 a.2)
    (backgroundTotal (rank := rank) p s * ‖SmoothConnectionGauge.curvatureField A x‖)
    (fun m n => background_sum_le p s hx A m i (n,j))
  have h2 := contraction_le p s hx
    (fun m n => ∑ a : Pair, backgroundCurvature (background p) x m j (n,i) a • CoordinateCurvature.curvature A x a.1 a.2)
    (backgroundTotal (rank := rank) p s * ‖SmoothConnectionGauge.curvatureField A x‖)
    (fun m n => background_sum_le p s hx A m j (n,i))
  exact ((norm_add_le _ _).trans (add_le_add ((norm_neg _).le.trans h1) h2)).trans_eq (by ring)

theorem trace_correction_le {x : Domain} (hx : x ∈ s.K) (A : MatrixConnection rank) (i j : Fin 4) :
    ‖traceCorrection p A i j x‖ ≤
      8 * MetricSourceCurvatureReactionEstimate.inverseTotal s * NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s *
        ‖MetricCurvatureSecondNormComparison.firstArray p A x‖ := by
  exact (contraction_le p s hx (curvatureSlotCorrection p A i j x)
    (8*NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s*‖MetricCurvatureSecondNormComparison.firstArray p A x‖)
    (fun m n => MetricCurvatureSecondNormComparison.correction_norm_le p s hx A i j m n)).trans_eq (by ring)

theorem source_rhs_norm_sq_le {x : Domain} (hx : x ∈ s.K) (A : MatrixConnection rank)
    (P : MatrixFiber rank) (i j : Fin 4) :
    ‖-P - gaugeCurvatureAction p A x i j - backgroundCurvatureAction p A x i j - traceCorrection p A i j x‖^2 ≤
      4*‖P‖^2 +
        64*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*‖SmoothConnectionGauge.curvatureField A x‖^4 +
          16*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*(backgroundTotal (rank := rank) p s)^2*
            ‖SmoothConnectionGauge.curvatureField A x‖^2 +
              256*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*
                (NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2*
                  MetricCurvatureSecondNormComparison.firstRaw p A x := by
  have h := norm_four_sq_le (-P) (-gaugeCurvatureAction p A x i j)
    (-backgroundCurvatureAction p A x i j) (-traceCorrection p A i j x)
  simp only [norm_neg] at h
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (gauge_action_le p s hx A i j) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (background_action_le p s hx A i j) 2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (trace_correction_le p s hx A i j) 2
  simp only [mul_pow, MetricCurvatureSecondNormComparison.firstArray_norm_sq] at h1 h2 h3
  simp only [sub_eq_add_neg]
  nlinarith only [h, h1, h2, h3]

theorem contraction_norm_sq_le {x : Domain} (hx : x ∈ s.K)
    (R : Fin 4 → Fin 4 → MatrixFiber rank) :
    ‖∑ m : Fin 4, ∑ n : Fin 4, (metric p x)⁻¹ m n • R m n‖^2 ≤
      (MetricSourceCurvatureReactionEstimate.inverseTotal s)^2 *
        (∑ m : Fin 4, ∑ n : Fin 4, ‖R m n‖^2) := by
  let q : TensorFiber rank := WithLp.toLp 2 (fun m => WithLp.toLp 2 (R m))
  have h := contraction_le p s hx R ‖q‖ (fun m n =>
    (PiLp.norm_apply_le (q m) n).trans (PiLp.norm_apply_le q m))
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  simpa only [mul_pow, q, PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply] using hs

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem exterior_raw_le (A : MatrixConnection rank) (P : MatrixConnection rank) (x : Domain) :
    (∑ m : Fin 4, ∑ n : Fin 4, ‖exterior A P x m n‖^2) ≤
      4*(∑ m : Fin 4, ∑ n : Fin 4, ‖oneDerivative (metric p) A P x m n‖^2) := by
  have hn (m n : Fin 4) : ‖exterior A P x m n‖^2 ≤
      2*‖oneDerivative (metric p) A P x m n‖^2 + 2*‖oneDerivative (metric p) A P x n m‖^2 := by
    rw [exterior_eq_alternating p A P x m n]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le
      (oneDerivative (metric p) A P x m n) (oneDerivative (metric p) A P x n m)) 2
    nlinarith [sq_nonneg (‖oneDerivative (metric p) A P x m n‖-‖oneDerivative (metric p) A P x n m‖)]
  calc
    _ ≤ ∑ m : Fin 4, ∑ n : Fin 4,
        (2*‖oneDerivative (metric p) A P x m n‖^2 + 2*‖oneDerivative (metric p) A P x n m‖^2) :=
      Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => hn m n))
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm (f := fun m n : Fin 4 => ‖oneDerivative (metric p) A P x n m‖^2)]
      ring

end
end YangMillsUniqueness.Geometry.MetricCurvatureDerivativeHodgeBounds

namespace YangMillsUniqueness.Geometry.FixedRoughSmoothCurvatureDerivativeHodgeBounds
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open MetricCurvatureDerivativeHodgeData MetricCurvatureNoether MetricCurvatureSecondTrace
open MetricOneFormWeitzenbock MetricCurvatureDerivativeHodgeBounds JointSmoothCurvatureTimeVariation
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
theorem source_codifferential_norm_sq_le (hT : 0 < T) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {x : Domain} (hx : x ∈ (s).U) (a b : Fin 4) :
    ‖oneCodifferential (metric p) (B t) (field p (B t) a b) x‖^2 ≤
      4*‖exterior (B t) (velocity B t) x a b‖^2 +
        64*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*‖SmoothConnectionGauge.curvatureField (B t) x‖^4 +
          16*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*(backgroundTotal (rank := rank) p s)^2*
            ‖SmoothConnectionGauge.curvatureField (B t) x‖^2 +
              256*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*
                (NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2*
                  MetricCurvatureSecondNormComparison.firstRaw p (B t) x := by
  rw [FixedRoughSmoothCurvatureDerivativeHodgeData.source_codifferential G c i S D hG u hV hKV B hB
    hw hLie hImage hT ht hx a b]
  exact source_rhs_norm_sq_le p s ((s).patch_compact hx) (B t) (exterior (B t) (velocity B t) x a b) a b

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothCurvatureDerivativeHodgeBounds
