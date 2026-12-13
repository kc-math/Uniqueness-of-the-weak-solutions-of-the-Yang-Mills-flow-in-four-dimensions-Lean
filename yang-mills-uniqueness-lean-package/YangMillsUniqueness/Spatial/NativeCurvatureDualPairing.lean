import YangMillsUniqueness.Spatial.GlobalCovariantTestDual
import YangMillsUniqueness.Spatial.SupportedGlobalSobolevGraph
import YangMillsUniqueness.Spatial.CurvatureScalarTestForms
import YangMillsUniqueness.Analysis.LpZeroExtensionLinear

/-! Actual H1-dual pairings for a native curvature component and its
covariant exterior velocity. All maps use the same native fields and
actual isometric zero extensions; no spatial derivative is extended. -/

namespace YangMillsUniqueness.Spatial.NativeCurvatureDualPairing
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment GlobalCovariantTestDual
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

def rotationFiber (i j : Fin 4) : CoefficientFiber rank →L[ℝ] CoefficientFiber rank :=
  (HilbertArrayLp.single j).comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i)-
    (HilbertArrayLp.single i).comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j)

theorem norm_rotationFiber_apply_le (i j : Fin 4) (X : CoefficientFiber rank) :
    ‖rotationFiber i j X‖≤2*‖X‖ := by
  change ‖HilbertArrayLp.single j (X i)-HilbertArrayLp.single i (X j)‖≤_
  have hi : ‖HilbertArrayLp.single j (X i)‖≤‖X‖ := by
    change ‖PiLp.single (β := fun _ : Fin 4 => MatrixFiber rank) 2 j (X i)‖ ≤ ‖X‖
    rw [PiLp.norm_single]
    exact PiLp.norm_apply_le X i
  have hj : ‖HilbertArrayLp.single i (X j)‖≤‖X‖ := by
    change ‖PiLp.single (β := fun _ : Fin 4 => MatrixFiber rank) 2 i (X j)‖ ≤ ‖X‖
    rw [PiLp.norm_single]
    exact PiLp.norm_apply_le X j
  exact (norm_sub_le _ _).trans ((add_le_add hi hj).trans_eq (two_mul _).symm)

theorem norm_rotationFiber_le (i j : Fin 4) : ‖rotationFiber (rank := rank) i j‖≤2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (norm_rotationFiber_apply_le i j)

theorem rotationFiber_inner (i j : Fin 4) (X D : CoefficientFiber rank) :
    inner ℝ (rotationFiber i j X) D=inner ℝ (X i) (D j)-inner ℝ (X j) (D i) := by
  have hs (k : Fin 4) (v : MatrixFiber rank) :
      inner ℝ (HilbertArrayLp.single k v) D=inner ℝ v (D k) := by
    rw [PiLp.inner_apply,Finset.sum_eq_single k]
    · simp [HilbertArrayLp.single_apply]
    · intro l _ hl
      simp [HilbertArrayLp.single_apply,hl]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  change inner ℝ (HilbertArrayLp.single j (X i)-HilbertArrayLp.single i (X j)) D=_
  rw [inner_sub_left,hs,hs]

def rotation (i j : Fin 4) : Flux rank →L[ℝ] Flux rank := (rotationFiber i j).compLpL 2 volume

theorem rotation_ae (i j : Fin 4) (X : Flux rank) : rotation i j X =ᵐ[volume]
    fun x => rotationFiber i j (X x) := (rotationFiber i j).coeFn_compLpL X

theorem norm_rotation_le (i j : Fin 4) (X : Flux rank) : ‖rotation i j X‖≤2*‖X‖ :=
  ((rotationFiber i j).norm_compLp_le X).trans
    (mul_le_mul_of_nonneg_right (norm_rotationFiber_le i j) (norm_nonneg X))

variable (b : Domain) (r : ℝ)
abbrev NativeOne (rank : ℕ) (b : Domain) (r : ℝ) := Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))
abbrev NativeFour (rank : ℕ) (b : Domain) (r : ℝ) := Lp (CoefficientFiber rank) 4 (domainMeasure (ball b r))
abbrev NativeCurvature (rank : ℕ) (b : Domain) (r : ℝ) := Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r))
abbrev Test (rank : ℕ) (b : Domain) (r : ℝ) := SupportedGlobalSobolevGraph.Space (rank := rank) b r

def extend2 : NativeOne rank b r →L[ℝ] Flux rank := LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 2
def extend4 : NativeFour rank b r →L[ℝ] GlobalCovariantTestDual.Connection rank :=
  LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 4

theorem inner_extend {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (q : Lp H 2 (domainMeasure (ball b r))) (Q : Lp H 2 (volume : Measure Domain)) :
    inner ℝ (LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 2 q) Q=
      ∫ x,inner ℝ (q x) (Q x) ∂domainMeasure (ball b r) := by
  rw [L2.inner_def]
  have he : (fun x => inner ℝ (LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 2 q x) (Q x)) =ᵐ[volume]
      (ball b r).indicator (fun x => inner ℝ (q x) (Q x)) := by
    filter_upwards [LpZeroExtensionLinear.map_ae volume (ball b r) measurableSet_ball 2 q] with x hx
    rw [hx]
    by_cases h : x∈ball b r
    · rw [indicator_of_mem h _,indicator_of_mem h _]
    · rw [indicator_of_notMem h _,indicator_of_notMem h _,inner_zero_left]
  rw [integral_congr_ae he,integral_indicator measurableSet_ball]
  rfl

def restrictDual : StrongDual ℝ (H1 rank) →L[ℝ] StrongDual ℝ (Test rank b r) :=
  (ContinuousLinearMap.compL ℝ (Test rank b r) (H1 rank) ℝ).flip (SupportedGlobalSobolevGraph.inclusion b r)

theorem norm_restrictDual_le (L : StrongDual ℝ (H1 rank)) : ‖restrictDual (rank := rank) b r L‖≤‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
  intro z
  exact L.le_opNorm z.val

def rateL (a : NativeFour rank b r) (i j : Fin 4) : NativeOne rank b r →L[ℝ] StrongDual ℝ (Test rank b r) :=
  (restrictDual b r).comp ((dualL (extend4 b r a)).comp ((rotation i j).comp (extend2 b r)))

theorem continuous_rateL (i j : Fin 4) : Continuous (fun a : NativeFour rank b r => rateL b r a i j) := by
  change Continuous (fun a : NativeFour rank b r => (restrictDual b r).comp
    ((dualL (extend4 b r a)).comp ((rotation i j).comp (extend2 b r))))
  exact continuous_const.clm_comp
    (((continuous_dualL (rank := rank)).comp (extend4 b r).continuous).clm_comp continuous_const)

theorem rateL_apply (a : NativeFour rank b r) (i j : Fin 4) (X : NativeOne rank b r) (z : Test rank b r) :
    rateL b r a i j X z=inner ℝ (rotation i j (extend2 b r X)) (testL (extend4 b r a) z.val) := rfl

theorem norm_rateL_apply_le (a : NativeFour rank b r) (i j : Fin 4) (X : NativeOne rank b r) :
    ‖rateL b r a i j X‖≤2*GlobalCovariantTestDual.bound (extend4 b r a)*‖X‖ := by
  apply (norm_restrictDual_le b r _).trans
  apply (norm_dualL_apply_le _ _).trans
  have hnorm : ‖extend2 b r X‖=‖X‖ := LpZeroExtensionLinear.norm_map volume (ball b r) measurableSet_ball 2 X
  calc
    _ ≤ GlobalCovariantTestDual.bound (extend4 b r a)*(2*‖extend2 b r X‖) :=
      mul_le_mul_of_nonneg_left (norm_rotation_le i j _) (GlobalCovariantTestDual.bound_nonneg _)
    _ = _ := by rw [hnorm]; ring

def valueL (i j : Fin 4) : NativeCurvature rank b r →L[ℝ] StrongDual ℝ (Test rank b r) :=
  ((ContinuousLinearMap.compL ℝ (Test rank b r) (GlobalSobolevGraph.Value rank) ℝ).flip
    (SupportedGlobalSobolevGraph.value b r)).comp ((innerSL ℝ).comp
      ((LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 2).comp
        (CurvatureScalarTestForms.tensorCoefficient b r i j)))

theorem valueL_apply (i j : Fin 4) (F : NativeCurvature rank b r) (z : Test rank b r) :
    valueL (rank := rank) b r i j F z=inner ℝ
      (LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 2
        (CurvatureScalarTestForms.tensorCoefficient b r i j F)) (SupportedGlobalSobolevGraph.value b r z) := rfl

end
end YangMillsUniqueness.Spatial.NativeCurvatureDualPairing
