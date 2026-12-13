import YangMillsUniqueness.Geometry.MetricOneFormHodgeEnergy
import YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffAbsorption

/-! Actual small-curvature coercivity for compact matrix-valued one-forms.
The fixed source connection is not assumed small. All native classes,
metric energies and signed error pairings use the same compact field. -/
namespace YangMillsUniqueness.Geometry.MetricOneFormHodgeCoercivity
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open MetricOneFormCompactGreen MetricOneFormWeitzenbock MetricOneFormHodgeEnergy
open CovariantKatoSobolev CoordinateCovariant
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem component_support (X : Domain → CoefficientFiber rank) (i : Fin 4) :
    tsupport (fun x => X x i) ⊆ tsupport X := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply subset_tsupport X
  intro hz
  exact hx (by change X x i = 0; rw [hz]; rfl)

theorem component_smooth (X : Domain → CoefficientFiber rank) (hX : ContDiff ℝ (⊤ : ℕ∞) X) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => X x i) := (contDiff_piLp 2).mp hX i

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  (p : M) (s : IntrinsicMetricPatch.Patch p)
  {V : Set Domain} (hV : IsOpen V) (hKV : s.K ⊆ V)
  (A : MatrixConnection rank) (hA : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x n) V)
  (X : Domain → CoefficientFiber rank) (hX : ContDiff ℝ (⊤ : ℕ∞) X)
  (hc : HasCompactSupport X) (hs : tsupport X ⊆ s.U)
local notation "Q" => fun x i => X x i
local notation "μ" => domainMeasure s.U

include hKV hA in
theorem connection_smooth (n : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x n) s.U :=
  (hA n).mono (s.patch_compact.trans hKV)

include hV hKV hA hX hs in
theorem rows_continuous : Continuous (coefficientRows A X) := by
  have hX1 : ContDiff ℝ 1 X := hX.of_le (by simp)
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ s.U
  · apply (PiLp.continuous_toLp 2 _).continuousAt.comp
    apply continuousAt_pi.mpr
    intro n
    apply ((hX1.continuous_fderiv (by simp)).continuousAt.clm_apply continuousAt_const).add
    apply (PiLp.continuous_toLp 2 _).continuousAt.comp
    apply continuousAt_pi.mpr
    intro j
    have hb : ContinuousAt (fun y => A y n) x :=
      ((hA n).contDiffAt (hV.mem_nhds (hKV (s.patch_compact hx)))).continuousAt
    have hp : ContinuousAt (fun y => X y j) x :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => MatrixFiber rank) j).continuousAt.comp hX.continuous.continuousAt
    exact (hb.mul hp).sub (hp.mul hb)
  · have hn : x ∉ tsupport X := fun h => hx (hs h)
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport X).isOpen_compl.mem_nhds hn] with y hy
    exact coefficientRows_zero_off A X hy

include hV hKV hA hX hc hs in
theorem rows_memLp : MemLp (coefficientRows A X) 2 volume :=
  (rows_continuous p s hV hKV A hA X hX hs).memLp_of_hasCompactSupport
    (rows_compact X hc (fun x n => mapCoefficientsCLM (Reuse.realCommutator (A x n))))

def rowsClass : Lp (TensorFiber rank) 2 μ :=
  ((rows_memLp p s hV hKV A hA X hX hc hs).restrict s.U).toLp (coefficientRows A X)

theorem rowsClass_ae : rowsClass p s hV hKV A hA X hX hc hs =ᵐ[μ] coefficientRows A X :=
  MemLp.coeFn_toLp _

def valueFour : Lp (CoefficientFiber rank) 4 μ :=
  ((hX.continuous.memLp_of_hasCompactSupport hc : MemLp X 4 volume).restrict s.U).toLp X

def valueTwo : Lp (CoefficientFiber rank) 2 μ :=
  ((hX.continuous.memLp_of_hasCompactSupport hc : MemLp X 2 volume).restrict s.U).toLp X

theorem valueFour_ae : valueFour p s X hX hc =ᵐ[μ] X := MemLp.coeFn_toLp _
theorem valueTwo_ae : valueTwo p s X hX hc =ᵐ[μ] X := MemLp.coeFn_toLp _

include hV hKV hA hX hc hs in
theorem norm_valueFour_le (hSkew : ∀ x ∈ s.U, ∀ n, (A x n).transpose = -A x n) :
    ‖valueFour p s X hX hc‖ ≤ (scalarConstant : ℝ) * ‖rowsClass p s hV hKV A hA X hX hc hs‖ :=
  norm_local_class_le_covariant s.U s.U A hSkew X (hX.of_le (by simp)) hc hs hs
    (valueFour p s X hX hc) (rowsClass p s hV hKV A hA X hX hc hs)
    (valueFour_ae p s X hX hc) (rowsClass_ae p s hV hKV A hA X hX hc hs)

def rowDensity (x : Domain) : ℝ := ∑ n : Fin 4, ∑ i : Fin 4,
  ‖derivative A (fun y => X y i) x n‖ ^ 2

theorem rowsClass_norm_sq_ae :
    (fun x => ‖rowsClass p s hV hKV A hA X hX hc hs x‖ ^ 2) =ᵐ[μ] rowDensity A X := by
  filter_upwards [rowsClass_ae p s hV hKV A hA X hX hc hs] with x hx
  simp only [hx, PiLp.norm_sq_eq_of_L2, coefficientRows_apply A X (hX.of_le (by simp)), rowDensity,
    CoordinateCovariant.derivative]

include hV hKV hA hX hc hs in
theorem rowDensity_integrable : Integrable (rowDensity A X) μ := by
  have hi : Integrable (fun x => ‖rowsClass p s hV hKV A hA X hX hc hs x‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ)
      (rowsClass p s hV hKV A hA X hX hc hs) (rowsClass p s hV hKV A hA X hX hc hs)
  exact hi.congr (rowsClass_norm_sq_ae p s hV hKV A hA X hX hc hs)

theorem norm_rowsClass_sq : ‖rowsClass p s hV hKV A hA X hX hc hs‖ ^ 2 = ∫ x, rowDensity A X x ∂μ := by
  rw [HilbertArrayLp.norm_sq_eq_integral]
  exact integral_congr_ae (rowsClass_norm_sq_ae p s hV hKV A hA X hX hc hs)


variable [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]

def gradientEnergy : ℝ := ∫ x, gradientDensity p A Q x
def valueEnergy : ℝ := ∫ x, oneDensity p Q Q x


include hs in
theorem gradient_zero_off {x : Domain} (hx : x ∉ s.U) : gradientDensity p A Q x = 0 := by
  have hn : x ∉ tsupport X := fun h => hx (hs h)
  simp only [gradientDensity, tensorTesting, oneDerivative_zero_off _ A Q (component_support X) hn,
    inner_zero_left, Finset.sum_const_zero]

include hs in
theorem value_zero_off {x : Domain} (hx : x ∉ s.U) : oneDensity p Q Q x = 0 := by
  have hn : x ∉ tsupport X := fun h => hx (hs h)
  simp only [oneDensity, test_zero_off Q (component_support X) hn, inner_zero_left,
    Finset.sum_const_zero, mul_zero]

include hs in
theorem gradientEnergy_eq_restrict : (∫ x, gradientDensity p A Q x ∂μ) = gradientEnergy p A X :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun _x hx => gradient_zero_off p s A X hs hx)

include hs in
theorem valueEnergy_eq_restrict : (∫ x, oneDensity p Q Q x ∂μ) = valueEnergy p X :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun _x hx => value_zero_off p s X hs hx)

include hs in
theorem gradientEnergy_nonneg : 0 ≤ gradientEnergy p A X := by
  rw [← gradientEnergy_eq_restrict p s A X hs]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with x hx
  exact gradientDensity_nonneg p A Q (s.patch_target hx)

include hs in
theorem valueEnergy_nonneg : 0 ≤ valueEnergy p X := by
  rw [← valueEnergy_eq_restrict p s X hs]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with x hx
  change 0 ≤ ChartMetricGram.density (metric p) x * ManifoldIntrinsicEnergy.oneNormSq p x (Q x)
  exact mul_nonneg (ChartMetricGram.density_nonneg _ _) (ManifoldIntrinsicEnergy.one_nonneg p (s.patch_target hx) _)


variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

include hKV hA hX hc hs in
theorem gradient_integrable : Integrable (gradientDensity p A Q) volume :=
  MetricOneFormHodgeEnergy.gradientDensity_integrable p s.open_patch hc hs s.patch_target A Q
    (connection_smooth p s hKV A hA) (component_smooth X hX) (component_support X)

include hX hc hs in
theorem value_integrable : Integrable (oneDensity p Q Q) volume :=
  MetricOneFormHodgeEnergy.oneDensity_integrable p s.open_patch hc hs s.patch_target Q
    (component_smooth X hX) (component_support X) Q (fun i => (component_smooth X hX i).contDiffOn)


include hX in
theorem rowDensity_le {x : Domain} (hx : x ∈ s.U) :
    rowDensity A X x ≤ 3 * (MetricCutoffCovariantGradient.twoFactor p s * gradientDensity p A Q x +
      MetricCutoffCovariantGradient.gammaSquare (rank := rank) p s * MetricCutoffCovariantGradient.oneFactor p s *
        oneDensity p Q Q x) := by
  have h := MetricCutoffCovariantGradient.rowSquare_le p s (s.patch_compact hx) A (fun _ => 1) Q
    (differentiableAt_const (1 : ℝ)) (fun i => (component_smooth X hX i).differentiable (by simp) x)
  simpa only [MetricCutoffCovariantGradient.rowSquare, one_smul, one_pow, one_mul,
    MetricOneFormAnnularYoung.coordinateError, testDerivative, fderiv_const_apply,
    zero_apply, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero,
    mul_zero, zero_mul, add_zero, rowDensity] using h

include hV hKV hA hX hc hs in
theorem norm_rowsClass_sq_le : ‖rowsClass p s hV hKV A hA X hX hc hs‖ ^ 2 ≤
    3 * (MetricCutoffCovariantGradient.twoFactor p s * gradientEnergy p A X +
      MetricCutoffCovariantGradient.gammaSquare (rank := rank) p s * MetricCutoffCovariantGradient.oneFactor p s *
        valueEnergy p X) := by
  have hiD := (gradient_integrable p s hKV A hA X hX hc hs).restrict (s := s.U)
  have hiE := (value_integrable p s X hX hc hs).restrict (s := s.U)
  have hi : Integrable (fun x => 3 * (MetricCutoffCovariantGradient.twoFactor p s * gradientDensity p A Q x +
      (MetricCutoffCovariantGradient.gammaSquare (rank := rank) p s * MetricCutoffCovariantGradient.oneFactor p s) *
        oneDensity p Q Q x)) μ := ((hiD.const_mul _).add (hiE.const_mul _)).const_mul 3
  rw [norm_rowsClass_sq]
  calc
    _ ≤ ∫ x, 3 * (MetricCutoffCovariantGradient.twoFactor p s * gradientDensity p A Q x +
        (MetricCutoffCovariantGradient.gammaSquare (rank := rank) p s * MetricCutoffCovariantGradient.oneFactor p s) *
          oneDensity p Q Q x) ∂μ := integral_mono_ae (rowDensity_integrable p s hV hKV A hA X hX hc hs) hi (by
      filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with x hx
      exact rowDensity_le p s A X hX hx)
    _ = _ := by
      have hiCD : Integrable (fun x => MetricCutoffCovariantGradient.twoFactor p s * gradientDensity p A Q x) μ :=
        hiD.const_mul _
      have hiGE : Integrable (fun x => (MetricCutoffCovariantGradient.gammaSquare (rank := rank) p s *
          MetricCutoffCovariantGradient.oneFactor p s) * oneDensity p Q Q x) μ := hiE.const_mul _
      rw [integral_const_mul, integral_add hiCD hiGE, integral_const_mul, integral_const_mul,
        gradientEnergy_eq_restrict p s A X hs, valueEnergy_eq_restrict p s X hs]

include hV hKV hA hX hc hs in
theorem norm_valueFour_sq_le (hSkew : ∀ x ∈ s.U, ∀ n, (A x n).transpose = -A x n) :
    ‖valueFour p s X hX hc‖ ^ 2 ≤ CutoffVelocityAbsorptionConstants.rowFactor *
      (MetricCutoffCovariantGradient.twoFactor p s * gradientEnergy p A X +
        MetricCutoffCovariantGradient.gammaSquare (rank := rank) p s * MetricCutoffCovariantGradient.oneFactor p s *
          valueEnergy p X) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_valueFour_le p s hV hKV A hA X hX hc hs hSkew) 2
  rw [mul_pow] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (norm_rowsClass_sq_le p s hV hKV A hA X hX hc hs) (sq_nonneg _)).trans_eq
    (by unfold CutoffVelocityAbsorptionConstants.rowFactor; ring))

include hs in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem pair_zero_off (R : Domain → Fin 4 → MatrixFiber rank) {x : Domain} (hx : x ∉ s.U) :
    oneDensity p Q R x = 0 := by
  have hn : x ∉ tsupport X := fun h => hx (hs h)
  simp only [oneDensity, test_zero_off Q (component_support X) hn, inner_zero_left,
    Finset.sum_const_zero, mul_zero]

include hs in
theorem native_pair_eq_global (q r : Lp (CoefficientFiber rank) 2 μ)
    (R : Domain → Fin 4 → MatrixFiber rank)
    (hq : q =ᵐ[μ] X) (hr : r =ᵐ[μ] fun x => WithLp.toLp 2 (R x)) :
    MetricPatchWeakPairing.onePair s q r = ∫ x, oneDensity p Q R x := by
  rw [MetricPatchWeakPairing.one_eq_integral]
  calc
    _ = ∫ x, oneDensity p Q R x ∂μ := integral_congr_ae (by
      filter_upwards [hq, hr, ae_restrict_mem s.open_patch.measurableSet] with x hx hy hu
      unfold MetricPatchWeakPairing.oneIntegrand
      rw [hx, hy, oneDensity_eq_riemannian p Q R (s.patch_target hu)])
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _x hx => pair_zero_off p s X hs R hx)

include hX hc hs in
theorem native_valueEnergy_eq : s.oneEnergy (valueTwo p s X hX hc) = valueEnergy p X := by
  rw [← MetricPatchSymmetricForm.diagonal_eq_energy]
  exact native_pair_eq_global p s X hs _ _ Q (valueTwo_ae p s X hX hc) (valueTwo_ae p s X hX hc)

include hX hc hs in
theorem background_integral_le :
    |∫ x, oneDensity p Q (backgroundAction p Q) x| ≤
      MetricOneFormBackgroundEstimate.energyBound (rank := rank) p s * valueEnergy p X := by
  let q := valueTwo p s X hX hc
  have hq : q =ᵐ[μ] fun x => WithLp.toLp 2 (Q x) := valueTwo_ae p s X hX hc
  have hb := MetricCutoffBackgroundEnergy.background_source_ae s q Q hq
  rw [← native_pair_eq_global p s X hs q _ (backgroundAction p Q) (valueTwo_ae p s X hX hc) hb]
  simpa only [q, native_valueEnergy_eq p s X hX hc hs] using
    MetricOneFormBackgroundEstimate.abs_pair_le_energy p s q

include hV hKV hA in
omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem curvature_continuousOn : ContinuousOn (SmoothConnectionGauge.curvatureField A) s.K := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply (PiLp.continuous_toLp 2 _).continuousAt.comp
  apply continuousAt_pi.mpr
  intro i
  apply (PiLp.continuous_toLp 2 _).continuousAt.comp
  apply continuousAt_pi.mpr
  intro j
  exact (MetricCurvatureNoether.curvature_smoothAt A
    (fun n => (hA n).contDiffAt (hV.mem_nhds (hKV hx))) i j).continuousAt

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem gauge_density_eq {x : Domain} (hx : x ∈ s.U) :
    oneDensity p Q (gaugeAction p A Q) x =
      -MetricSourceCurvatureReactionEstimate.density (p := p) (fun _ => 1) X
        (SmoothConnectionGauge.curvatureField A) x := by
  let R := JointSmoothMetricCodifferentialTime.reaction (metric p) Q
    (fun y i j => CoordinateCurvature.curvature A y i j)
  have hg : gaugeAction p A Q x = -R x := by
    funext j
    exact gaugeAction_eq_neg_reaction p A Q (s.patch_target hx) j
  have hd : MetricSourceCurvatureReactionEstimate.density (p := p) (fun _ => 1) X
      (SmoothConnectionGauge.curvatureField A) x = oneDensity p R Q x := by
    rw [MetricSourceCurvatureReactionEstimate.density_eq_metric_contraction s hx,
      oneDensity_eq_riemannian p R Q (s.patch_target hx)]
    simp only [one_pow, one_smul]
    rfl
  rw [hd, ← oneDensity_symm p Q R (s.patch_target hx)]
  simp only [oneDensity, hg, Pi.neg_apply, inner_neg_right, mul_neg, Finset.sum_neg_distrib]

include hV hKV hA hX hc hs in
theorem gauge_integral_le (Fq : Lp (TensorFiber rank) 2 μ)
    (hFq : Fq =ᵐ[μ] SmoothConnectionGauge.curvatureField A) :
    |∫ x, oneDensity p Q (gaugeAction p A Q) x| ≤
      MetricSourceCurvatureReactionEstimate.parentConstant (rank := rank) s * ‖Fq‖ * ‖valueFour p s X hX hc‖ ^ 2 := by
  have he : (∫ x, oneDensity p Q (gaugeAction p A Q) x) =
      -(∫ x, MetricSourceCurvatureReactionEstimate.density (p := p) (fun _ => 1) X
        (SmoothConnectionGauge.curvatureField A) x ∂μ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _x hx => pair_zero_off p s X hs (gaugeAction p A Q) hx), ← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with x hx
    exact gauge_density_eq p s A X hx
  rw [he, abs_neg, ← Real.norm_eq_abs]
  exact MetricSourceCurvatureReactionEstimate.norm_integral_le s (fun _ => 1) continuous_const X
    (SmoothConnectionGauge.curvatureField A) hX.continuous.continuousOn
    (curvature_continuousOn p s hV hKV A hA) Fq (valueFour p s X hX hc) hFq (by
      simpa only [one_smul] using valueFour_ae p s X hX hc)

include hV hKV hA hX hc hs in
theorem gauge_integral_absorbed (Fq : Lp (TensorFiber rank) 2 μ)
    (hFq : Fq =ᵐ[μ] SmoothConnectionGauge.curvatureField A)
    (hSkew : ∀ x ∈ s.U, ∀ n, (A x n).transpose = -A x n)
    (hsmall : ‖Fq‖ ≤ CutoffVelocityAbsorptionConstants.curvatureThreshold (rank := rank) p s) :
    |∫ x, oneDensity p Q (gaugeAction p A Q) x| ≤
      CutoffVelocityAbsorptionConstants.reactionThreshold p s *
        (MetricCutoffCovariantGradient.twoFactor p s * gradientEnergy p A X +
          MetricCutoffCovariantGradient.gammaSquare (rank := rank) p s *
            MetricCutoffCovariantGradient.oneFactor p s * valueEnergy p X) := by
  let c := MetricSourceCurvatureReactionEstimate.parentConstant (rank := rank) s
  let k := CutoffVelocityAbsorptionConstants.rowFactor
  let a := MetricCutoffCovariantGradient.twoFactor p s
  let b := MetricCutoffCovariantGradient.gammaSquare (rank := rank) p s * MetricCutoffCovariantGradient.oneFactor p s
  let η := CutoffVelocityAbsorptionConstants.reactionThreshold p s
  have hc0 : 0 ≤ c := (MetricSourceCurvatureReactionEstimate.parentConstant_pos s).le
  have hk0 : 0 ≤ k := CutoffVelocityAbsorptionConstants.rowFactor_nonneg
  have hb0 : 0 ≤ b := mul_nonneg (MetricCutoffCovariantGradient.gammaSquare_nonneg p s)
    (MetricCutoffCovariantGradient.oneFactor_nonneg p s)
  have hbase : 0 ≤ a * gradientEnergy p A X + b * valueEnergy p X :=
    add_nonneg (mul_nonneg (MetricCutoffCovariantGradient.twoFactor_nonneg p s)
      (gradientEnergy_nonneg p s A X hs)) (mul_nonneg hb0 (valueEnergy_nonneg p s X hs))
  have hscale := (mul_le_mul_of_nonneg_left hsmall
    (CutoffVelocityAbsorptionConstants.reactionScale_nonneg (rank := rank) p s)).trans
      (CutoffVelocityAbsorptionConstants.scale_curvatureThreshold_le (rank := rank) p s)
  have hscale' : 4 * (c * ‖Fq‖ * k) ≤ η := by
    simpa only [CutoffVelocityAbsorptionConstants.reactionScale, c, k, η, mul_assoc,
      mul_left_comm, mul_comm] using hscale
  have hck : 0 ≤ c * ‖Fq‖ * k := mul_nonneg (mul_nonneg hc0 (norm_nonneg _)) hk0
  have hsmall' : c * ‖Fq‖ * k ≤ η := by linarith only [hscale', hck]
  calc
    _ ≤ c * ‖Fq‖ * ‖valueFour p s X hX hc‖ ^ 2 := gauge_integral_le p s hV hKV A hA X hX hc hs Fq hFq
    _ ≤ c * ‖Fq‖ * (k * (a * gradientEnergy p A X + b * valueEnergy p X)) :=
      mul_le_mul_of_nonneg_left (norm_valueFour_sq_le p s hV hKV A hA X hX hc hs hSkew)
        (mul_nonneg hc0 (norm_nonneg _))
    _ = (c * ‖Fq‖ * k) * (a * gradientEnergy p A X + b * valueEnergy p X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall' hbase

include hV hKV hA hX hc hs in
/-- Small curvature, rather than a small gauge potential, gives the actual
compact metric Hodge estimate. The exterior and codifferential energies
both remain, and the full ordered covariant gradient is controlled. -/
theorem compact_hodge_coercivity (Fq : Lp (TensorFiber rank) 2 μ)
    (hFq : Fq =ᵐ[μ] SmoothConnectionGauge.curvatureField A)
    (hSkew : ∀ x ∈ s.U, ∀ n, (A x n).transpose = -A x n)
    (hsmall : ‖Fq‖ ≤ CutoffVelocityAbsorptionConstants.curvatureThreshold (rank := rank) p s) :
    gradientEnergy p A X ≤
      2 * (∫ x, exteriorDensity p A Q x) + 2 * (∫ x, codifferentialDensity p A Q x) +
        2 * (MetricOneFormBackgroundEstimate.energyBound (rank := rank) p s +
          CutoffVelocityAbsorptionConstants.reactionThreshold p s *
            MetricCutoffCovariantGradient.gammaSquare (rank := rank) p s *
              MetricCutoffCovariantGradient.oneFactor p s) * valueEnergy p X := by
  have he := MetricOneFormHodgeEnergy.compact_hodge_energy p s.open_patch hc hs s.patch_target A Q
    (connection_smooth p s hKV A hA) (component_smooth X hX) (component_support X) hSkew
  change gradientEnergy p A X = _ at he
  have hg := gauge_integral_absorbed p s hV hKV A hA X hX hc hs Fq hFq hSkew hsmall
  have hb := background_integral_le p s X hX hc hs
  have hhalf := mul_le_mul_of_nonneg_right (CutoffVelocityAbsorptionConstants.threshold_mul_le_half p s)
    (gradientEnergy_nonneg p s A X hs)
  have hng := neg_le_abs (∫ x, oneDensity p Q (gaugeAction p A Q) x)
  have hnb := neg_le_abs (∫ x, oneDensity p Q (backgroundAction p Q) x)
  nlinarith only [he, hg, hb, hhalf, hng, hnb]

end
end YangMillsUniqueness.Geometry.MetricOneFormHodgeCoercivity
