import YangMillsUniqueness.Geometry.MetricPatchWeakPairing
import YangMillsUniqueness.Geometry.IntrinsicPatchEnergy

/-! Scalar cutoffs in the actual metric two-form pairing, retaining the
one-half ordered-tensor normalization. The squared-cutoff diagonal has
the actual positive intrinsic energy and quantitative norm bounds. -/

namespace YangMillsUniqueness.Geometry.MetricTensorCutoffEnergy
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric MetricPatchWeakPairing
open scoped Bundle ContDiff Topology BigOperators ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

def form : TwoSpace (V := W) s →L[ℝ] TwoSpace (V := W) s →L[ℝ] ℝ :=
  let B : TwoSpace (V := W) s →L[ℝ] TwoSpace (V := W) s →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ _) (twoOperator (V := W) s)
  (1/2 : ℝ) • B

theorem form_apply (F H : TwoSpace (V := W) s) : form (W := W) s F H=twoPair s F H := rfl

theorem diagonal_eq_energy (F : TwoSpace (V := W) s) : twoPair s F F=(1/2 : ℝ)*s.tensorEnergy F := by
  rw [two_eq_integral,IntrinsicMetricPatch.Patch.tensorEnergy,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    dsimp only [twoIntegrand,IntrinsicMetricPatch.Patch.tensorIntegrand,ManifoldIntrinsicEnergy.tensorNormSq]
    ring)

theorem diagonal_bounds (F : TwoSpace (V := W) s) :
    ((1/2 : ℝ)*(s.densityLower/s.traceBound^2))*‖F‖^2≤twoPair s F F ∧
    twoPair s F F≤((1/2 : ℝ)*(s.densityUpper*s.inverseTraceBound^2))*‖F‖^2 := by
  rw [diagonal_eq_energy]
  have hb := (s.tensor_integrable_and_bounds F).2
  constructor
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb.1 (by norm_num : (0 : ℝ)≤1/2)
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb.2 (by norm_num : (0 : ℝ)≤1/2)

theorem diagonal_nonneg (F : TwoSpace (V := W) s) : 0≤twoPair s F F :=
  (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg s.densityLower_pos.le (sq_nonneg _))) (sq_nonneg _)).trans
    (diagonal_bounds s F).1

theorem lower_coefficient_pos : (0 : ℝ)<(1/2)*(s.densityLower/s.traceBound^2) :=
  mul_pos (by norm_num) (div_pos s.densityLower_pos (sq_pos_of_pos s.traceBound_pos))

variable (χ : Domain → ℝ) (hχ : Continuous χ)

def multiplier : TwoSpace (V := W) s →L[ℝ] TwoSpace (V := W) s :=
  CompactChartOperator.multiplyL s.window (fun y => χ y • ContinuousLinearMap.id ℝ (ChartMetricPairingOperator.Two (V := W)))
    (hχ.smul continuous_const).continuousOn 2

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem multiplier_ae (F : TwoSpace (V := W) s) :
    multiplier (W := W) s χ hχ F =ᵐ[domainMeasure s.U] fun y => χ y • F y := by
  have he := CompactChartOperator.multiplyL_ae s.window (fun y => χ y • ContinuousLinearMap.id ℝ (ChartMetricPairingOperator.Two (V := W)))
    (hχ.smul continuous_const).continuousOn 2 F
  change (CompactChartOperator.multiplyL s.window (fun y => χ y • ContinuousLinearMap.id ℝ (ChartMetricPairingOperator.Two (V := W)))
    (hχ.smul continuous_const).continuousOn 2 F) =ᵐ[s.window.sourceMeasure] _
  simpa only [smul_apply,ContinuousLinearMap.id_apply] using he

theorem move_multiplier (F H : TwoSpace (V := W) s) :
    twoPair s F (multiplier (W := W) s χ hχ H)=twoPair s (multiplier (W := W) s χ hχ F) H := by
  rw [two_eq_integral,two_eq_integral]
  apply integral_congr_ae
  filter_upwards [multiplier_ae s χ hχ F,multiplier_ae s χ hχ H] with y hf hh
  dsimp only [twoIntegrand]
  rw [hf,hh]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  simp only [PiLp.smul_apply,real_inner_smul_left,real_inner_smul_right]

theorem square_diagonal_eq (η : Domain → ℝ) (hη : Continuous η) (F : TwoSpace (V := W) s) :
    twoPair s F (multiplier (W := W) s (fun y => η y^2) (hη.pow 2) F)=
      twoPair s (multiplier (W := W) s η hη F) (multiplier (W := W) s η hη F) := by
  rw [two_eq_integral,two_eq_integral]
  apply integral_congr_ae
  filter_upwards [multiplier_ae s (fun y => η y^2) (hη.pow 2) F,multiplier_ae s η hη F] with y hs he
  dsimp only [twoIntegrand]
  rw [hs,he]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  simp only [PiLp.smul_apply,real_inner_smul_left,real_inner_smul_right]
  ring

theorem square_diagonal_bounds (η : Domain → ℝ) (hη : Continuous η) (F : TwoSpace (V := W) s) :
    ((1/2 : ℝ)*(s.densityLower/s.traceBound^2))*‖multiplier (W := W) s η hη F‖^2≤
      twoPair s F (multiplier (W := W) s (fun y => η y^2) (hη.pow 2) F) ∧
    twoPair s F (multiplier (W := W) s (fun y => η y^2) (hη.pow 2) F)≤
      ((1/2 : ℝ)*(s.densityUpper*s.inverseTraceBound^2))*‖multiplier (W := W) s η hη F‖^2 := by
  rw [square_diagonal_eq]
  exact diagonal_bounds s _

end
end YangMillsUniqueness.Geometry.MetricTensorCutoffEnergy
