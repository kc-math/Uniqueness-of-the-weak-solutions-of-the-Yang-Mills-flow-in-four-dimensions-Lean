import YangMillsUniqueness.Spatial.GlobalSobolevScalarOperator
import YangMillsUniqueness.Spatial.NativeCurvatureDualPairing

/-! The SAME genuine global cutoff curvature represents the localized
native curvature functional on global H1. The covariant cutoff test
retains dchi times the test, and the localized rate is an actual bounded
dual map, with no differentiation of a zero extension. -/

namespace YangMillsUniqueness.Spatial.LocalizedCurvatureDualPairing
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment NativeCurvatureDualPairing
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (b : Domain) (r : ℝ) (d : GlobalSmoothScalarProduct.Data)
  (hs : tsupport d.scalar.value⊆ball b r)

def sourceL (i j : Fin 4) : NativeCurvature rank b r →L[ℝ] GlobalSobolevGraph.Value rank :=
  (LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 2).comp
    (CurvatureScalarTestForms.tensorCoefficient b r i j)

def cutoffL (i j : Fin 4) : NativeCurvature rank b r →L[ℝ] GlobalSobolevGraph.Value rank :=
  (GlobalSmoothScalarProduct.value d).comp (sourceL b r i j)

include hs in
theorem cutoffL_ae (i j : Fin 4) (F : NativeCurvature rank b r) : cutoffL b r d i j F =ᵐ[volume]
    fun x => d.scalar.value x • F x i j := by
  have hF : ∀ᵐ x ∂volume,x∈ball b r → CurvatureScalarTestForms.tensorCoefficient b r i j F x=F x i j :=
    (ae_restrict_iff' measurableSet_ball).mp (CurvatureScalarTestForms.tensorCoefficient_ae b r i j F)
  filter_upwards [GlobalSmoothScalarProduct.value_ae d (sourceL b r i j F),
    LpZeroExtensionLinear.map_ae volume (ball b r) measurableSet_ball 2
      (CurvatureScalarTestForms.tensorCoefficient b r i j F),hF] with x hv he hF
  change cutoffL b r d i j F x=_ at hv
  change sourceL b r i j F x=_ at he
  rw [hv,he]
  by_cases hx : x∈ball b r
  · rw [indicator_of_mem hx _,hF hx]
  · have hz : d.scalar.value x=0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))
    rw [hz,zero_smul,zero_smul]

theorem norm_cutoffL_apply_le (i j : Fin 4) (F : NativeCurvature rank b r) :
    ‖cutoffL b r d i j F‖≤d.scalar.bound*‖F‖ := by
  have hcomponent : ‖CurvatureScalarTestForms.tensorCoefficient b r i j F‖≤‖F‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [CurvatureScalarTestForms.tensorCoefficient_ae b r i j F] with x hx
    rw [hx]
    exact (PiLp.norm_apply_le (F x i) j).trans (PiLp.norm_apply_le (F x) i)
  have he : ‖sourceL b r i j F‖=‖CurvatureScalarTestForms.tensorCoefficient b r i j F‖ :=
    LpZeroExtensionLinear.norm_map volume (ball b r) measurableSet_ball 2 _
  apply (BoundedScalarLpOperator.norm_multiply_le d.scalar 2 (sourceL b r i j F)).trans
  rw [he]
  exact mul_le_mul_of_nonneg_left hcomponent d.scalar.nonneg

def embed : GlobalSobolevGraph.Value rank →L[ℝ] StrongDual ℝ (GlobalSobolevGraph.Space rank) :=
  ((ContinuousLinearMap.compL ℝ (GlobalSobolevGraph.Space rank) (GlobalSobolevGraph.Value rank) ℝ).flip
    GlobalSobolevGraph.value).comp (innerSL ℝ)

theorem embed_apply (q : GlobalSobolevGraph.Value rank) (z : GlobalSobolevGraph.Space rank) :
    embed (rank := rank) q z=inner ℝ q (GlobalSobolevGraph.value z) := rfl

theorem norm_embed_apply_le (q : GlobalSobolevGraph.Value rank) : ‖embed (rank := rank) q‖≤‖q‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg q)
  intro z
  rw [embed_apply]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (GlobalSobolevGraph.norm_value_le z) (norm_nonneg q))

def localization : StrongDual ℝ (Test rank b r) →L[ℝ] StrongDual ℝ (GlobalSobolevGraph.Space rank) :=
  GlobalSobolevScalarOperator.dualLocalization d b r (hs.trans ball_subset_closedBall)

def localizationNorm : ℝ := ‖localization (rank := rank) b r d hs‖

theorem localizationNorm_nonneg : 0≤localizationNorm (rank := rank) b r d hs :=
  norm_nonneg (localization (rank := rank) b r d hs)

theorem localization_class_ae {ν : Measure ℝ} (Q : Lp (StrongDual ℝ (Test rank b r)) 2 ν)
    (f : ℝ → StrongDual ℝ (Test rank b r)) (hQ : Q =ᵐ[ν] f) :
    (localization (rank := rank) b r d hs).compLpL 2 ν Q =ᵐ[ν]
      fun t => localization (rank := rank) b r d hs (f t) :=
  ((localization (rank := rank) b r d hs).coeFn_compLpL Q).trans
    (hQ.fun_comp (localization (rank := rank) b r d hs))

theorem localization_class_norm_le {ν : Measure ℝ} (Q : Lp (StrongDual ℝ (Test rank b r)) 2 ν) :
    ‖(localization (rank := rank) b r d hs).compLpL 2 ν Q‖≤
      localizationNorm (rank := rank) b r d hs*‖Q‖ :=
  (localization (rank := rank) b r d hs).norm_compLp_le Q

theorem localization_value (i j : Fin 4) (F : NativeCurvature rank b r) :
    localization (rank := rank) b r d hs (NativeCurvatureDualPairing.valueL (rank := rank) b r i j F)=
      embed (rank := rank) (cutoffL b r d i j F) := by
  apply ContinuousLinearMap.ext
  intro z
  change inner ℝ (sourceL b r i j F)
    (GlobalSobolevGraph.value (GlobalSobolevScalarOperator.operator d z))=
      inner ℝ (GlobalSmoothScalarProduct.value d (sourceL b r i j F)) (GlobalSobolevGraph.value z)
  exact GlobalSobolevScalarOperator.inner_value d _ z

theorem test_product_ae (a : GlobalCovariantTestDual.Connection rank) (z : GlobalSobolevGraph.Space rank) :
    GlobalCovariantTestDual.testL a (GlobalSobolevScalarOperator.operator d z) =ᵐ[volume]
      WeakCutoff.cutoffGradient d.scalar.value (GlobalSobolevGraph.value z) (GlobalCovariantTestDual.testL a z) := by
  filter_upwards [GlobalCovariantTestDual.testL_ae a (GlobalSobolevScalarOperator.operator d z),
    GlobalSobolevScalarOperator.value_ae d z,GlobalSobolevScalarOperator.gradient_ae d z,
    GlobalCovariantTestDual.testL_ae a z] with x hT hv hg hC
  rw [hT,hv,hg]
  apply PiLp.ext
  intro i
  simp only [PiLp.add_apply,WeakNeumannSolver.coefficientBracket_apply,WeakCutoff.cutoffGradient_apply,lie_smul]
  rw [hC]
  simp only [PiLp.add_apply,WeakNeumannSolver.coefficientBracket_apply,Ring.lie_def,
    Reuse.mul_real_smul,Reuse.real_smul_mul,smul_sub,smul_add]
  abel

theorem localized_rate_apply (a : NativeFour rank b r) (i j : Fin 4) (X : NativeOne rank b r)
    (z : GlobalSobolevGraph.Space rank) :
    localization (rank := rank) b r d hs (NativeCurvatureDualPairing.rateL b r a i j X) z=
      inner ℝ (rotation i j (extend2 b r X))
        (GlobalCovariantTestDual.testL (extend4 b r a) (GlobalSobolevScalarOperator.operator d z)) := rfl

end
end YangMillsUniqueness.Spatial.LocalizedCurvatureDualPairing
