import YangMillsUniqueness.Geometry.MetricCurvatureGNSRowEstimate

/-! A genuine lower curvature critical estimate: the SAME compact curvature
L4 class is controlled by the intrinsic first energy and the original
native curvature L2 norm. No source-potential norm or PDE is assumed. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureFirstKatoEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open CovariantKatoSobolev SupportedCurvatureCutoffGNS SupportedThreeCutoffKato
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem norm_square_bound {E : Type*} [NormedAddCommGroup E]
    (R Q : E) (d g f : ℝ) (he : ‖R-Q‖ ≤ 8*(d+8*g)*f) :
    ‖R‖ ^ 2 ≤ 2*‖Q‖ ^ 2+(256*d^2+16384*g^2)*f^2 := by
  have ht : ‖R‖ ≤ ‖Q‖+‖R-Q‖ := by
    calc
      _ = ‖Q+(R-Q)‖ := congrArg norm (by abel : R=Q+(R-Q))
      _ ≤ _ := norm_add_le _ _
  have hs : ‖R‖^2 ≤ 2*‖Q‖^2+2*‖R-Q‖^2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (‖Q‖-‖R-Q‖)]
  have hc : 2*(8*(d+8*g))^2 ≤ 256*d^2+16384*g^2 := by
    nlinarith [sq_nonneg (d-8*g)]
  calc
    _ ≤ _ := hs
    _ ≤ 2*‖Q‖^2+2*(8*(d+8*g)*f)^2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) he 2]
    _ = 2*‖Q‖^2+(2*(8*(d+8*g))^2)*f^2 := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hc (sq_nonneg f)) _

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) (s : IntrinsicMetricPatch.Patch p)
  (A : MatrixConnection rank) (hA : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x n) s.U)
  (φ : Domain → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ s.U)
local notation "F" => SmoothConnectionGauge.curvatureField A
local notation "X" => SupportedCurvatureCutoffGNS.field φ F
local notation "M₁" => SupportedIntrinsicCurvatureKato.firstField p A
local notation "XM" => SupportedThreeCutoffKato.field φ M₁
local notation "hF" => MetricCurvatureGNSRowEstimate.curvature_smoothOn p s A hA
local notation "hM" => SupportedIntrinsicCurvatureKato.firstField_smoothOn p A s.open_patch s.patch_target hA
local notation "μ" => domainMeasure s.U

def rowsTwo : Lp (TripleFiber rank) 2 μ :=
  CovariantLocalKato.rowsTwo s.open_patch X
    (SupportedCurvatureCutoffGNS.field_smooth s.open_patch φ hφ hs F hF) (hc.smul_right)
    (fun x n => SupportedCurvatureCutoffGNS.tensorActionBilin (A x n))
    (fun n => SupportedCurvatureCutoffGNS.tensorActionBilin.continuous.comp_continuousOn (hA n).continuousOn)
    ((SupportedCurvatureCutoffGNS.field_support φ F).trans hs) s.U

def firstTwo : Lp (TripleFiber rank) 2 μ :=
  (((SupportedThreeCutoffKato.field_smooth s.open_patch φ hφ hs M₁ hM).continuous.memLp_of_hasCompactSupport
    (hc.smul_right) : MemLp XM 2 (volume : Measure Domain)).restrict s.U).toLp XM

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem rowsTwo_ae : rowsTwo p s A hA φ hφ hc hs =ᵐ[μ] SupportedCurvatureCutoffGNS.tensorRows A X :=
  CovariantLocalKato.rowsTwo_ae _ _ _ _ _ _ _ _

theorem firstTwo_ae : firstTwo p s A hA φ hφ hc hs =ᵐ[μ] XM := MemLp.coeFn_toLp _

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem norm_curvatureFour_sq_le_rows (G : ClosedMatrixGroup rank)
    (hLie : ∀ x ∈ s.U, ∀ n, A x n ∈ G.lie) :
    ‖MetricCurvatureGNSRowEstimate.curvatureFour p s A hA φ hφ hc hs s.U‖ ^ 2 ≤
      (scalarConstant : ℝ) ^ 2 * ‖rowsTwo p s A hA φ hφ hc hs‖ ^ 2 := by
  have h := CovariantLocalKato.norm_local_class_le s.U s.U X
    (SupportedCurvatureCutoffGNS.field_smooth s.open_patch φ hφ hs F hF) (hc.smul_right)
    (fun x n => SupportedCurvatureCutoffGNS.tensorActionBilin (A x n))
    (fun x hx n v => SupportedCurvatureCutoffGNS.inner_tensorAction_self _ (G.lie_skew (hLie x hx n)) v)
    ((SupportedCurvatureCutoffGNS.field_support φ F).trans hs)
    ((SupportedCurvatureCutoffGNS.field_support φ F).trans hs)
    (MetricCurvatureGNSRowEstimate.curvatureFour p s A hA φ hφ hc hs s.U)
    (rowsTwo p s A hA φ hφ hc hs)
    (SupportedCurvatureCutoffGNS.cutoffFour_ae s.open_patch φ hφ hc hs F hF s.U)
    (rowsTwo_ae p s A hA φ hφ hc hs)
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2

theorem norm_row_error_le (hφb : ∀ x ∈ s.U, abs (φ x) ≤ 1)
    (Fq : Lp (TensorFiber rank) 2 μ) (hFq : Fq =ᵐ[μ] F) :
    ‖rowsTwo p s A hA φ hφ hc hs-firstTwo p s A hA φ hφ hc hs‖ ≤
      8*(MetricCurvatureGNSRowEstimate.differentialBound (rank := rank) p s φ+
        8*NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)*‖Fq‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (rowsTwo p s A hA φ hφ hc hs) (firstTwo p s A hA φ hφ hc hs),
    rowsTwo_ae p s A hA φ hφ hc hs, firstTwo_ae p s A hA φ hφ hc hs, hFq,
    ae_restrict_mem s.open_patch.measurableSet] with x hd hr hm hf hx
  rw [hd, Pi.sub_apply, hr, hm, hf]
  simpa only [one_smul,SupportedThreeCutoffKato.field] using MetricCurvatureGNSRowEstimate.pointwise_error_le p s A hA φ hφ hs
    (fun _ => 1) hx (hφb x hx) (fun _ _ => rfl)

theorem norm_rowsTwo_sq_le (hφb : ∀ x ∈ s.U, abs (φ x) ≤ 1)
    (Fq : Lp (TensorFiber rank) 2 μ) (hFq : Fq =ᵐ[μ] F) :
    ‖rowsTwo p s A hA φ hφ hc hs‖ ^ 2 ≤ 2*‖firstTwo p s A hA φ hφ hc hs‖ ^ 2+
      (256*(MetricCurvatureGNSRowEstimate.differentialBound (rank := rank) p s φ)^2+
        16384*(NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2)*‖Fq‖ ^ 2 :=
  norm_square_bound _ _ _ _ _ (norm_row_error_le p s A hA φ hφ hc hs hφb Fq hFq)

theorem firstTwo_norm_sq_ae : (fun x => ‖firstTwo p s A hA φ hφ hc hs x‖ ^ 2) =ᵐ[μ]
    fun x => φ x ^ 2 * MetricCurvatureSecondNormComparison.firstRaw p A x := by
  filter_upwards [firstTwo_ae p s A hA φ hφ hc hs] with x hx
  rw [hx]
  change ‖φ x • MetricCurvatureSecondNormComparison.firstArray p A x‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, MetricCurvatureSecondNormComparison.firstArray_norm_sq]

theorem norm_firstTwo_sq_le (hφSmooth : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ‖firstTwo p s A hA φ hφ hc hs‖ ^ 2 ≤ MetricCurvatureSecondNormComparison.threeFactor p s *
      (∫ x, φ x ^ 2 * MetricCurvatureSecondNormComparison.firstDensity p A x ∂μ) := by
  have hi : Integrable (fun x => ‖firstTwo p s A hA φ hφ hc hs x‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ)
      (firstTwo p s A hA φ hφ hc hs) (firstTwo p s A hA φ hφ hc hs)
  have hY := (MetricCurvatureSecondNormComparison.firstDensity_integrable p s A hA φ hφSmooth hc hs).const_mul
    (MetricCurvatureSecondNormComparison.threeFactor p s)
  have hb : ∀ᵐ x ∂μ, ‖firstTwo p s A hA φ hφ hc hs x‖ ^ 2 ≤
      MetricCurvatureSecondNormComparison.threeFactor p s *
        (φ x ^ 2 * MetricCurvatureSecondNormComparison.firstDensity p A x) := by
    filter_upwards [firstTwo_norm_sq_ae p s A hA φ hφ hc hs,
      ae_restrict_mem s.open_patch.measurableSet] with x hm hx
    rw [hm]
    exact (mul_le_mul_of_nonneg_left
      (MetricCurvatureSecondNormComparison.firstRaw_le p s (s.patch_compact hx) A) (sq_nonneg _)).trans_eq (by ring)
  rw [HilbertArrayLp.norm_sq_eq_integral]
  exact (integral_mono_ae hi hY hb).trans_eq (integral_const_mul _ _)

theorem norm_curvatureFour_sq_le (G : ClosedMatrixGroup rank)
    (hLie : ∀ x ∈ s.U, ∀ n, A x n ∈ G.lie)
    (hφSmooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hφb : ∀ x ∈ s.U, abs (φ x) ≤ 1)
    (Fq : Lp (TensorFiber rank) 2 μ) (hFq : Fq =ᵐ[μ] F) :
    ‖MetricCurvatureGNSRowEstimate.curvatureFour p s A hA φ hφ hc hs s.U‖ ^ 2 ≤
      (scalarConstant : ℝ) ^ 2 *
        (2*MetricCurvatureSecondNormComparison.threeFactor p s *
          (∫ x, φ x ^ 2 * MetricCurvatureSecondNormComparison.firstDensity p A x ∂μ)+
          (256*(MetricCurvatureGNSRowEstimate.differentialBound (rank := rank) p s φ)^2+
            16384*(NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2)*‖Fq‖ ^ 2) := by
  have hR := (norm_rowsTwo_sq_le p s A hA φ hφ hc hs hφb Fq hFq).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left
      (norm_firstTwo_sq_le p s A hA φ hφ hc hs hφSmooth) (by norm_num : (0 : ℝ) ≤ 2)) _)
  exact (norm_curvatureFour_sq_le_rows p s A hA φ hφ hc hs G hLie).trans
    ((mul_le_mul_of_nonneg_left hR (sq_nonneg _)).trans_eq (by ring))

end
end YangMillsUniqueness.Geometry.MetricCurvatureFirstKatoEstimate
