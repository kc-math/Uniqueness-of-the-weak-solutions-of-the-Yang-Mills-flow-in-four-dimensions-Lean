import YangMillsUniqueness.Spatial.NativeCurvatureDualPairing
import YangMillsUniqueness.Spatial.SupportedScalarTestGraph
import YangMillsUniqueness.Spatial.CoulombDriftPairing
import YangMillsUniqueness.Analysis.BilinearLimit

/-! Genuine bounded curvature-generator commutator functionals on
supported H1. Frobenius transposition supplies the exact adjoint without
assuming the generator is skew. Both native fields have actual Lp
classes, and their strong limits pass in the dual norm. -/
namespace YangMillsUniqueness.Spatial.NativeCurvatureGeneratorDual
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open GlobalCovariantTestDual NativeCurvatureDualPairing
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  convert Reuse.LpCommutator.holderTriple_double 2 using 1 <;> norm_num
variable {rank : ℕ}
abbrev Four := Lp (MatrixFiber rank) 4 (volume : Measure Domain)

def bracketFour : Four (rank := rank) →L[ℝ] Four (rank := rank) →L[ℝ] GlobalSobolevGraph.Value rank :=
  (Reuse.realCommutator (V := MatrixFiber rank)).holderL volume 4 4 2

theorem bracketFour_ae (q s : Four (rank := rank)) : bracketFour q s =ᵐ[volume] fun x => ⁅q x,s x⁆ :=
  (Reuse.realCommutator (V := MatrixFiber rank)).coeFn_holder q s

theorem norm_bracketFour_le (q s : Four (rank := rank)) : ‖bracketFour q s‖≤2*‖q‖*‖s‖ := by
  have hB : ‖Reuse.realCommutator (V := MatrixFiber rank)‖≤2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    exact Reuse.LpCommutator.norm_commutator_le u
  exact ((Reuse.realCommutator (V := MatrixFiber rank)).norm_holder_apply_apply_le (r := (2 : ℝ≥0∞)) q s).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (norm_nonneg q)) (norm_nonneg s))

def transposeFour : Four (rank := rank) →L[ℝ] Four (rank := rank) := MatrixFiber.transposeL.compLpL 4 volume

theorem norm_transposeFour_le (s : Four (rank := rank)) : ‖transposeFour s‖≤‖s‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [MatrixFiber.transposeL.coeFn_compLpL s] with x hx
  change transposeFour s x=_ at hx
  rw [hx,MatrixFiber.transposeL_apply,MatrixFiber.norm_transpose]

def testOperator : Four (rank := rank) →L[ℝ] H1 rank →L[ℝ] GlobalSobolevGraph.Value rank :=
  ((ContinuousLinearMap.compL ℝ (H1 rank) (Four (rank := rank)) (GlobalSobolevGraph.Value rank)).flip
    GlobalSobolevCritical.valueFour).comp ((bracketFour (rank := rank)).flip.comp transposeFour)

theorem testOperator_apply (s : Four (rank := rank)) (z : H1 rank) :
    testOperator (rank := rank) s z=bracketFour (GlobalSobolevCritical.valueFour z) (transposeFour s) := rfl

theorem testOperator_ae (s : Four (rank := rank)) (z : H1 rank) : testOperator (rank := rank) s z =ᵐ[volume]
    fun x => ⁅GlobalSobolevGraph.value z x,MatrixFiber.transpose (s x)⁆ := by
  filter_upwards [bracketFour_ae (GlobalSobolevCritical.valueFour z) (transposeFour s),
    GlobalSobolevCritical.valueFour_ae z,MatrixFiber.transposeL.coeFn_compLpL s] with x hB hv hs
  exact hB.trans (congrArg₂ (fun q s : MatrixFiber rank => ⁅q,s⁆) hv hs)

theorem norm_testOperator_apply_le (s : Four (rank := rank)) (z : H1 rank) :
    ‖testOperator (rank := rank) s z‖≤2*(SmoothBallSobolev.smoothConstant : ℝ)*‖s‖*‖z‖ := by
  apply (norm_bracketFour_le _ _).trans
  have hz : ‖GlobalSobolevCritical.valueFour z‖≤(SmoothBallSobolev.smoothConstant : ℝ)*‖z‖ :=
    (GlobalSobolevCritical.norm_valueFour_le_gradient z).trans
      (mul_le_mul_of_nonneg_left (GlobalSobolevGraph.norm_gradient_le z) (by positivity))
  calc
    _ ≤ 2*((SmoothBallSobolev.smoothConstant : ℝ)*‖z‖)*‖s‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num)) (norm_transposeFour_le s)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

def globalBilin : GlobalSobolevGraph.Value rank →L[ℝ] Four (rank := rank) →L[ℝ] StrongDual ℝ (H1 rank) :=
  (ContinuousLinearMap.compL ℝ (H1 rank) (GlobalSobolevGraph.Value rank) ℝ).bilinearComp (innerSL ℝ) testOperator

theorem globalBilin_apply (F : GlobalSobolevGraph.Value rank) (s : Four (rank := rank)) (z : H1 rank) :
    globalBilin (rank := rank) F s z=inner ℝ F (testOperator (rank := rank) s z) := rfl

theorem norm_globalBilin_apply_le (F : GlobalSobolevGraph.Value rank) (s : Four (rank := rank)) :
    ‖globalBilin (rank := rank) F s‖≤2*(SmoothBallSobolev.smoothConstant : ℝ)*‖F‖*‖s‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [globalBilin_apply]
  exact (norm_inner_le_norm F _).trans ((mul_le_mul_of_nonneg_left
    (norm_testOperator_apply_le s z) (norm_nonneg F)).trans_eq (by ring))

variable (b : Domain) (r : ℝ)
local notation "μ" => domainMeasure (ball b r)

def native (F : Lp (MatrixFiber rank) 2 μ) (s : Lp (MatrixFiber rank) 4 μ) : StrongDual ℝ (Test rank b r) :=
  restrictDual (rank := rank) b r (globalBilin (rank := rank)
    (LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 2 F)
    (LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 4 s))

theorem native_apply (F : Lp (MatrixFiber rank) 2 μ) (s : Lp (MatrixFiber rank) 4 μ) (z : Test rank b r) :
    native b r F s z=inner ℝ (LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 2 F)
      (testOperator (rank := rank) (LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 4 s) z.val) := rfl

theorem norm_native_le (F : Lp (MatrixFiber rank) 2 μ) (s : Lp (MatrixFiber rank) 4 μ) :
    ‖native b r F s‖≤2*(SmoothBallSobolev.smoothConstant : ℝ)*‖F‖*‖s‖ := by
  have hF := LpZeroExtensionLinear.norm_map volume (ball b r) measurableSet_ball 2 F
  have hs := LpZeroExtensionLinear.norm_map volume (ball b r) measurableSet_ball 4 s
  exact (norm_restrictDual_le b r _).trans ((norm_globalBilin_apply_le (rank := rank) _ _).trans_eq (by rw [hF,hs]))

theorem native_tendsto {J : Type*} {l : Filter J}
    {F : J → Lp (MatrixFiber rank) 2 μ} {s : J → Lp (MatrixFiber rank) 4 μ}
    {F₀ : Lp (MatrixFiber rank) 2 μ} {s₀ : Lp (MatrixFiber rank) 4 μ}
    (hF : Tendsto F l (𝓝 F₀)) (hs : Tendsto s l (𝓝 s₀)) :
    Tendsto (fun n => native b r (F n) (s n)) l (𝓝 (native b r F₀ s₀)) :=
  ((restrictDual (rank := rank) b r).continuous.tendsto _).comp
    (BilinearLimit.tendsto (globalBilin (rank := rank))
      (((LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 2).continuous.tendsto _).comp hF)
      (((LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 4).continuous.tendsto _).comp hs))

theorem native_test_ae (s : Lp (MatrixFiber rank) 4 μ) (z : Test rank b r) :
    testOperator (rank := rank) (LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 4 s) z.val =ᵐ[μ]
      fun x => ⁅GlobalSobolevGraph.value z.val x,MatrixFiber.transpose (s x)⁆ := by
  filter_upwards [ae_restrict_of_ae (testOperator_ae (rank := rank)
      (LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 4 s) z.val),
    ae_restrict_of_ae (LpZeroExtensionLinear.map_ae volume (ball b r) measurableSet_ball 4 s),
    self_mem_ae_restrict measurableSet_ball] with x ht hs hx
  exact ht.trans (congrArg (fun y : MatrixFiber rank =>
    ⁅GlobalSobolevGraph.value z.val x,MatrixFiber.transpose y⁆) (hs.trans (indicator_of_mem hx s)))

theorem native_integrable (F : Lp (MatrixFiber rank) 2 μ) (s : Lp (MatrixFiber rank) 4 μ) (z : Test rank b r) :
    Integrable (fun x => inner ℝ (F x) ⁅GlobalSobolevGraph.value z.val x,MatrixFiber.transpose (s x)⁆) μ := by
  have hQ : MemLp (testOperator (rank := rank)
      (LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 4 s) z.val) 2 μ :=
    (Lp.memLp (testOperator (rank := rank)
    (LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 4 s) z.val)).mono_measure Measure.restrict_le_self
  apply (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (Lp.memLp F) hQ)).congr
  filter_upwards [native_test_ae b r s z] with x hx
  exact congrArg (fun y : MatrixFiber rank => inner ℝ (F x) y) hx

theorem native_integral (F : Lp (MatrixFiber rank) 2 μ) (s : Lp (MatrixFiber rank) 4 μ) (z : Test rank b r) :
    native b r F s z=∫ x,inner ℝ (F x) ⁅GlobalSobolevGraph.value z.val x,MatrixFiber.transpose (s x)⁆ ∂μ := by
  refine (native_apply b r F s z).trans ((inner_extend (H := MatrixFiber rank) b r F
    (testOperator (rank := rank) (LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 4 s) z.val)).trans ?_)
  apply integral_congr_ae
  filter_upwards [native_test_ae b r s z] with x hx
  exact congrArg (fun y : MatrixFiber rank => inner ℝ (F x) y) hx

theorem native_scalar (F : Lp (MatrixFiber rank) 2 μ) (s : Lp (MatrixFiber rank) 4 μ)
    (τ : GlobalSobolevGraph.Test) (M : MatrixFiber rank) (hs : tsupport τ.fn⊆ball b r) :
    native b r F s (SupportedScalarTestGraph.test τ M b r hs)=
      ∫ x,τ.fn x*inner ℝ ⁅F x,s x⁆ M ∂μ := by
  rw [native_integral]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (SupportedScalarTestGraph.value_ae τ M b r hs)] with x hz
  change GlobalSobolevGraph.value (SupportedScalarTestGraph.test τ M b r hs).val x=_ at hz
  have hsmul : ⁅τ.fn x • M,MatrixFiber.transpose (s x)⁆ =
      τ.fn x • ⁅M,MatrixFiber.transpose (s x)⁆ := by
    simp only [Ring.lie_def,Reuse.real_smul_mul,Reuse.mul_real_smul,smul_sub]
  rw [hz,hsmul,real_inner_smul_right,←CoulombDriftPairing.inner_commutator_test]

end
end YangMillsUniqueness.Spatial.NativeCurvatureGeneratorDual
