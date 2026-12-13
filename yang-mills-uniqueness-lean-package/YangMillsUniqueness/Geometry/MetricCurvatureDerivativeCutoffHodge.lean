import YangMillsUniqueness.Geometry.MetricOneFormHodgeCoercivity
import YangMillsUniqueness.Geometry.MetricCurvatureSecondNormComparison

/-! The same compact first-curvature field in the actual metric Hodge
estimate. No smallness of its source connection is imposed. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureDerivativeCutoffHodge
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open MetricCurvatureDerivativeHodgeData MetricCurvatureNoether MetricChristoffelCurvature
open MetricOneFormWeitzenbock MetricOneFormCompactGreen MetricOneFormHodgeEnergy
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem integral_sum_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Fin 4 → Fin 4 → Ω → ℝ) (hf : ∀ i j, Integrable (f i j) μ) :
    (∫ x, ∑ i : Fin 4, ∑ j : Fin 4, f i j x ∂μ) = ∑ i : Fin 4, ∑ j : Fin 4, ∫ x, f i j x ∂μ := by
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  exact Finset.sum_congr rfl (fun i _ => integral_finsetSum Finset.univ (fun j _ => hf i j))

theorem compact_weighted_integrable {U : Set Domain} (hU : IsOpen U)
    (φ : Domain → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) (f : Domain → ℝ) (hf : ContinuousOn f U) :
    Integrable (fun x => φ x^2*f x) volume := by
  have hs2 : tsupport (fun x => φ x^2) ⊆ tsupport φ := by
    simpa only [pow_two] using tsupport_mul_subset_left (f := φ) (g := φ)
  have hcont : Continuous (fun x => φ x^2*f x) :=
    LocalSmoothWeakGradient.continuous_smul_on_support hU (hφ.pow 2) hf (hs2.trans hs)
  have hc2 : HasCompactSupport (fun x => φ x^2) := hcφ.comp_left (g := fun r : ℝ => r^2) (by norm_num)
  exact hcont.integrable_of_hasCompactSupport hc2.mul_right

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) (s : IntrinsicMetricPatch.Patch p)
  {V : Set Domain} (hV : IsOpen V) (hKV : s.K ⊆ V)
  (A : MatrixConnection rank) (hA : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x n) V)
  (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
  (hφU : tsupport φ ⊆ s.U)

def cutoffArray (i j : Fin 4) (x : Domain) : CoefficientFiber rank :=
  φ x • WithLp.toLp 2 (field p A i j x)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem cutoffArray_coeff (i j n : Fin 4) (x : Domain) :
    cutoffArray p A φ i j x n = MetricCurvatureSecondNormComparison.cutoffField p φ A i j x n := rfl

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem cutoffArray_support (i j : Fin 4) : tsupport (cutoffArray p A φ i j) ⊆ tsupport φ :=
  tsupport_smul_subset_left φ _

include hcφ in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem cutoffArray_compact (i j : Fin 4) : HasCompactSupport (cutoffArray p A φ i j) := hcφ.smul_right

include hV hKV hA hφ hφU in
theorem cutoffArray_smooth (i j : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (cutoffArray p A φ i j) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ s.U
  · have hM : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => WithLp.toLp 2 (field p A i j y)) x :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => MatrixFiber rank)).symm.contDiff.contDiffAt.comp x
        ((contDiffAt_pi (F' := fun _ : Fin 4 => MatrixFiber rank)).mpr (fun n =>
          field_smoothAt p A (s.patch_target hx)
            (fun a => (hA a).contDiffAt (hV.mem_nhds (hKV (s.patch_compact hx)))) i j n))
    exact hφ.contDiffAt.smul hM
  · have hn : x ∉ tsupport φ := fun h => hx (hφU h)
    apply (contDiffAt_const (c := (0 : CoefficientFiber rank))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hn] with y hy
    simp only [cutoffArray, image_eq_zero_of_notMem_tsupport hy, zero_smul]

def exteriorDensitySum (x : Domain) : ℝ := ∑ i : Fin 4, ∑ j : Fin 4,
  exteriorDensity p A (MetricCurvatureSecondNormComparison.cutoffField p φ A i j) x
def codifferentialDensitySum (x : Domain) : ℝ := ∑ i : Fin 4, ∑ j : Fin 4,
  codifferentialDensity p A (MetricCurvatureSecondNormComparison.cutoffField p φ A i j) x
def valueDensitySum (x : Domain) : ℝ := ∑ i : Fin 4, ∑ j : Fin 4,
  oneDensity p (MetricCurvatureSecondNormComparison.cutoffField p φ A i j)
    (MetricCurvatureSecondNormComparison.cutoffField p φ A i j) x

def oneUpper : ℝ := s.densityUpper*s.inverseTraceBound
def twoUpper : ℝ := s.densityUpper*s.inverseTraceBound^2

theorem oneUpper_nonneg : 0 ≤ oneUpper p s := mul_nonneg s.densityUpper_pos.le s.inverseTraceBound_pos.le
theorem twoUpper_nonneg : 0 ≤ twoUpper p s := mul_nonneg s.densityUpper_pos.le (sq_nonneg _)

theorem valueDensitySum_le {x : Domain} (hx : x ∈ s.K) :
    valueDensitySum p A φ x ≤ oneUpper p s * (φ x^2*MetricCurvatureSecondNormComparison.firstRaw p A x) := by
  have hij (i j : Fin 4) :
      oneDensity p (MetricCurvatureSecondNormComparison.cutoffField p φ A i j)
        (MetricCurvatureSecondNormComparison.cutoffField p φ A i j) x ≤
          oneUpper p s * ‖cutoffArray p A φ i j x‖^2 := by
    have hh := (s.one_pointwise_bounds hx (cutoffArray p A φ i j x)).2
    rw [oneDensity_eq_riemannian p _ _ (s.compact_target hx)]
    exact hh
  calc
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, oneUpper p s * ‖cutoffArray p A φ i j x‖^2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hij i j))
    _ = oneUpper p s * (φ x^2 * (∑ i : Fin 4, ∑ j : Fin 4, ∑ n : Fin 4, ‖field p A i j x n‖^2)) := by
      simp only [cutoffArray, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply, ← Finset.mul_sum]
    _ = _ := by
      rw [← MetricCodifferentialFluxIdentity.sum_first_last_three]
      rfl

include hV hKV hA hφ hcφ hφU in
theorem compact_integrabilities (hSkew : ∀ x ∈ s.U, ∀ n, (A x n).transpose = -A x n) (i j : Fin 4) :
    Integrable (gradientDensity p A (MetricCurvatureSecondNormComparison.cutoffField p φ A i j)) volume ∧
      Integrable (exteriorDensity p A (MetricCurvatureSecondNormComparison.cutoffField p φ A i j)) volume ∧
        Integrable (codifferentialDensity p A (MetricCurvatureSecondNormComparison.cutoffField p φ A i j)) volume ∧
          Integrable (oneDensity p (MetricCurvatureSecondNormComparison.cutoffField p φ A i j)
            (MetricCurvatureSecondNormComparison.cutoffField p φ A i j)) volume := by
  let X := cutoffArray p A φ i j
  have hX := cutoffArray_smooth p s hV hKV A hA φ hφ hφU i j
  have hXs : ∀ n, tsupport (fun x => X x n) ⊆ tsupport φ := fun n =>
    (MetricOneFormHodgeCoercivity.component_support X n).trans (cutoffArray_support p A φ i j)
  have hAs := MetricOneFormHodgeCoercivity.connection_smooth p s hKV A hA
  have hXC := MetricOneFormHodgeCoercivity.component_smooth X hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact MetricOneFormHodgeEnergy.gradientDensity_integrable p s.open_patch hcφ hφU s.patch_target A _ hAs hXC hXs
  · exact MetricOneFormHodgeEnergy.exteriorDensity_integrable p s.open_patch hcφ hφU s.patch_target A _ hAs hXC hXs
  · exact MetricOneFormHodgeEnergy.codifferentialDensity_integrable p s.open_patch hcφ hφU s.patch_target A _ hAs hXC hXs hSkew
  · exact MetricOneFormHodgeEnergy.oneDensity_integrable p s.open_patch hcφ hφU s.patch_target _ hXC hXs _
      (fun n => (hXC n).contDiffOn)

include hV hKV hA hφ hcφ hφU in
theorem cutoff_hodge_coercivity {W : Set Domain} (hW : IsOpen W) (hWU : W ⊆ s.U) (hφW : tsupport φ ⊆ W)
    (Fq : Lp (TensorFiber rank) 2 (domainMeasure W))
    (hFq : Fq =ᵐ[domainMeasure W] SmoothConnectionGauge.curvatureField A)
    (hSkew : ∀ x ∈ s.U, ∀ n, (A x n).transpose = -A x n)
    (hsmall : ‖Fq‖ ≤ CutoffVelocityAbsorptionConstants.curvatureThreshold (rank := rank) p s) :
    (∫ x, MetricCurvatureSecondNormComparison.cutoffHodgeDensity p φ A x) ≤
      2*(∫ x, exteriorDensitySum p A φ x) + 2*(∫ x, codifferentialDensitySum p A φ x) +
        2*(MetricOneFormBackgroundEstimate.energyBound (rank := rank) p s +
          CutoffVelocityAbsorptionConstants.reactionThreshold p s *
            MetricCutoffCovariantGradient.gammaSquare (rank := rank) p s * MetricCutoffCovariantGradient.oneFactor p s)*
              (∫ x, valueDensitySum p A φ x) := by
  have hi := compact_integrabilities p s hV hKV A hA φ hφ hcφ hφU hSkew
  have h (i j : Fin 4) := MetricOneFormHodgeCoercivity.compact_hodge_coercivity p
    (MetricPatchSubdomain.patch s hW hWU) hV hKV A hA (cutoffArray p A φ i j)
    (cutoffArray_smooth p s hV hKV A hA φ hφ hφU i j)
    (cutoffArray_compact p A φ hcφ i j) ((cutoffArray_support p A φ i j).trans hφW)
    Fq hFq (fun x hx n => hSkew x (hWU hx) n) hsmall
  simp only [MetricCurvatureSecondNormComparison.cutoffHodgeDensity, exteriorDensitySum,
    codifferentialDensitySum, valueDensitySum]
  rw [integral_sum_two volume _ (fun i j => (hi i j).1),
    integral_sum_two volume _ (fun i j => (hi i j).2.1),
    integral_sum_two volume _ (fun i j => (hi i j).2.2.1),
    integral_sum_two volume _ (fun i j => (hi i j).2.2.2)]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => h i j))
  have hbackground : MetricOneFormBackgroundEstimate.energyBound (rank := rank) p
      (MetricPatchSubdomain.patch s hW hWU) =
      MetricOneFormBackgroundEstimate.energyBound (rank := rank) p s := rfl
  have hreaction : CutoffVelocityAbsorptionConstants.reactionThreshold p
      (MetricPatchSubdomain.patch s hW hWU) =
      CutoffVelocityAbsorptionConstants.reactionThreshold p s := rfl
  have hconstants := MetricCutoffCovariantGradient.constants_subdomain_eq (rank := rank) p s hW hWU
  simpa only [MetricOneFormHodgeCoercivity.gradientEnergy, MetricOneFormHodgeCoercivity.valueEnergy,
    cutoffArray_coeff, Finset.sum_add_distrib, ← Finset.mul_sum,
    hbackground,hreaction,hconstants.1,hconstants.2.2] using hs

def lowerEnergyConstant : ℝ :=
  2*(MetricOneFormBackgroundEstimate.energyBound (rank := rank) p s +
    CutoffVelocityAbsorptionConstants.reactionThreshold p s * MetricCutoffCovariantGradient.gammaSquare (rank := rank) p s *
      MetricCutoffCovariantGradient.oneFactor p s)
def valueComparison : ℝ := oneUpper p s * MetricCurvatureSecondNormComparison.threeFactor p s

theorem lowerEnergyConstant_nonneg : 0 ≤ lowerEnergyConstant (rank := rank) p s :=
  mul_nonneg (by norm_num) (add_nonneg (MetricOneFormBackgroundEstimate.energyBound_nonneg p s)
    (mul_nonneg (mul_nonneg (CutoffVelocityAbsorptionConstants.reactionThreshold_pos p s).le
      (MetricCutoffCovariantGradient.gammaSquare_nonneg p s)) (MetricCutoffCovariantGradient.oneFactor_nonneg p s)))

include hφU in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem cutoffHodge_zero_off {x : Domain} (hx : x ∉ s.U) :
    MetricCurvatureSecondNormComparison.cutoffHodgeDensity p φ A x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  exact MetricOneFormHodgeCoercivity.gradient_zero_off p s A (cutoffArray p A φ i j)
    ((cutoffArray_support p A φ i j).trans hφU) hx

include hφU in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem valueDensitySum_zero_off {x : Domain} (hx : x ∉ s.U) : valueDensitySum p A φ x = 0 := by
  have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h))
  simp only [valueDensitySum, oneDensity, MetricCurvatureSecondNormComparison.cutoffField, hz,
    zero_smul, inner_zero_left, Finset.sum_const_zero, mul_zero]

include hV hKV hA hφ hcφ hφU in
theorem integral_valueDensitySum_le (hSkew : ∀ x ∈ s.U, ∀ n, (A x n).transpose = -A x n) :
    (∫ x, valueDensitySum p A φ x) ≤ valueComparison p s *
      (∫ x, φ x^2*MetricCurvatureSecondNormComparison.firstDensity p A x ∂domainMeasure s.U) := by
  have hi := compact_integrabilities p s hV hKV A hA φ hφ hcφ hφU hSkew
  have hiV : Integrable (valueDensitySum p A φ) volume :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hi i j).2.2.2))
  have hAs := MetricOneFormHodgeCoercivity.connection_smooth p s hKV A hA
  have hiM := MetricCurvatureSecondNormComparison.firstDensity_integrable p s A hAs φ hφ hcφ hφU
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun _x hx => valueDensitySum_zero_off p s A φ hφU hx)]
  calc
    _ ≤ ∫ x, valueComparison p s * (φ x^2*MetricCurvatureSecondNormComparison.firstDensity p A x) ∂domainMeasure s.U :=
      integral_mono_ae hiV.restrict (hiM.const_mul _) (by
        filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with x hx
        calc
          _ ≤ oneUpper p s*(φ x^2*MetricCurvatureSecondNormComparison.firstRaw p A x) := valueDensitySum_le p s A φ (s.patch_compact hx)
          _ ≤ oneUpper p s*(φ x^2*(MetricCurvatureSecondNormComparison.threeFactor p s *
              MetricCurvatureSecondNormComparison.firstDensity p A x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (MetricCurvatureSecondNormComparison.firstRaw_le p s (s.patch_compact hx) A) (sq_nonneg _))
              (oneUpper_nonneg p s)
          _ = _ := by unfold valueComparison; ring)
    _ = _ := integral_const_mul _ _

include hV hKV hA hφ hcφ hφU in
/-- The full four-tensor curvature Hessian is controlled by the actual
compact curl and divergence of the SAME first curvature field. The
literal annular derivative error and fixed metric lower cost remain. -/
theorem cutoff_second_le_curldiv {W : Set Domain} (hW : IsOpen W) (hWU : W ⊆ s.U) (hφW : tsupport φ ⊆ W)
    (Fq : Lp (TensorFiber rank) 2 (domainMeasure W))
    (hFq : Fq =ᵐ[domainMeasure W] SmoothConnectionGauge.curvatureField A)
    (hSkew : ∀ x ∈ s.U, ∀ n, (A x n).transpose = -A x n)
    (hsmall : ‖Fq‖ ≤ CutoffVelocityAbsorptionConstants.curvatureThreshold (rank := rank) p s) :
    (∫ x, φ x^2*MetricCurvatureSecondNormComparison.secondDensity p A x ∂domainMeasure s.U) ≤
      2*MetricCurvatureSecondNormComparison.cutoffHodgeConstant p s*(∫ x, exteriorDensitySum p A φ x) +
        2*MetricCurvatureSecondNormComparison.cutoffHodgeConstant p s*(∫ x, codifferentialDensitySum p A φ x) +
          MetricCurvatureSecondNormComparison.cutoffErrorConstant p s *
            (∫ x, MetricCurvatureSecondNormComparison.coordinateError p φ A x ∂domainMeasure s.U) +
              (MetricCurvatureSecondNormComparison.cutoffLowerConstant (rank := rank) p s +
                MetricCurvatureSecondNormComparison.cutoffHodgeConstant p s * lowerEnergyConstant (rank := rank) p s *
                  valueComparison p s) *
                    (∫ x, φ x^2*MetricCurvatureSecondNormComparison.firstDensity p A x ∂domainMeasure s.U) := by
  have hAs := MetricOneFormHodgeCoercivity.connection_smooth p s hKV A hA
  have hN := MetricCurvatureSecondNormComparison.integral_cutoff_secondDensity_le p s A hAs φ hφ hcφ hφU
  have hHrest : (∫ x, MetricCurvatureSecondNormComparison.cutoffHodgeDensity p φ A x ∂domainMeasure s.U) =
      (∫ x, MetricCurvatureSecondNormComparison.cutoffHodgeDensity p φ A x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _x hx => cutoffHodge_zero_off p s A φ hφU hx)
  rw [hHrest] at hN
  have hH := cutoff_hodge_coercivity p s hV hKV A hA φ hφ hcφ hφU hW hWU hφW Fq hFq hSkew hsmall
  have hV := integral_valueDensitySum_le p s hV hKV A hA φ hφ hcφ hφU hSkew
  have hCH : 0 ≤ MetricCurvatureSecondNormComparison.cutoffHodgeConstant p s := by
    have hd := s.densityUpper_pos
    have hi := s.inverseTraceBound_pos
    have hl := s.densityLower_pos
    have ht := s.traceBound_pos
    unfold MetricCurvatureSecondNormComparison.cutoffHodgeConstant MetricCurvatureSecondNormComparison.fourFactor
      MetricCutoffCovariantGradient.twoFactor
    positivity
  have hHV := mul_le_mul_of_nonneg_left hV (lowerEnergyConstant_nonneg (rank := rank) p s)
  have hH' : (∫ x, MetricCurvatureSecondNormComparison.cutoffHodgeDensity p φ A x) ≤
      2*(∫ x, exteriorDensitySum p A φ x) + 2*(∫ x, codifferentialDensitySum p A φ x) +
        lowerEnergyConstant (rank := rank) p s * (valueComparison p s *
          (∫ x, φ x^2*MetricCurvatureSecondNormComparison.firstDensity p A x ∂domainMeasure s.U)) :=
    hH.trans (add_le_add_right hHV _)
  exact hN.trans ((add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hH' hCH) _) _).trans_eq (by ring))

end
end YangMillsUniqueness.Geometry.MetricCurvatureDerivativeCutoffHodge
