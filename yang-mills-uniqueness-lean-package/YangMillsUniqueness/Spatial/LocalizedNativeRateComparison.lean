import YangMillsUniqueness.Spatial.GlobalCovariantDualDifference
import YangMillsUniqueness.Spatial.LocalizedCurvatureDualPairing

/-! Exact native localized covariant-rate comparison and its critical
connection commutator bound. The genuine cutoff operator retains all
its weak product derivatives; only the connection perturbation has no
ordinary derivative of the test. -/
namespace YangMillsUniqueness.Spatial.LocalizedNativeRateComparison
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open GlobalCovariantTestDual NativeCurvatureDualPairing
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (b : Domain) (r : ℝ) (d : GlobalSmoothScalarProduct.Data)

def pullDual : StrongDual ℝ (H1 rank) →L[ℝ] StrongDual ℝ (H1 rank) :=
  (ContinuousLinearMap.compL ℝ (H1 rank) (H1 rank) ℝ).flip (GlobalSobolevScalarOperator.operator d)

theorem pullDual_apply (L : StrongDual ℝ (H1 rank)) (z : H1 rank) :
    pullDual (rank := rank) d L z=L (GlobalSobolevScalarOperator.operator d z) := rfl

theorem norm_pullDual_apply_le (L : StrongDual ℝ (H1 rank)) :
    ‖pullDual (rank := rank) d L‖≤‖GlobalSobolevScalarOperator.operator (rank := rank) d‖*‖L‖ :=
  (L.opNorm_comp_le (GlobalSobolevScalarOperator.operator d)).trans_eq (mul_comm _ _)

theorem norm_pullDual_le : ‖pullDual (rank := rank) d‖≤‖GlobalSobolevScalarOperator.operator (rank := rank) d‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_pullDual_apply_le d)

def rateL (a : NativeFour rank b r) (i j : Fin 4) :
    NativeOne rank b r →L[ℝ] StrongDual ℝ (H1 rank) :=
  (pullDual (rank := rank) d).comp ((dualL (extend4 (rank := rank) b r a)).comp ((rotation (rank := rank) i j).comp (extend2 (rank := rank) b r)))

theorem rateL_apply (a : NativeFour rank b r) (i j : Fin 4)
    (X : NativeOne rank b r) (z : H1 rank) : rateL b r d a i j X z=
      inner ℝ (rotation (rank := rank) i j (extend2 (rank := rank) b r X))
        (testL (extend4 (rank := rank) b r a) (GlobalSobolevScalarOperator.operator d z)) := rfl

theorem rateL_eq_localized (hs : tsupport d.scalar.value⊆ball b r)
    (a : NativeFour rank b r) (i j : Fin 4) : rateL b r d a i j=
      (LocalizedCurvatureDualPairing.localization (rank := rank) b r d hs).comp
        (NativeCurvatureDualPairing.rateL b r a i j) := by
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro z
  rfl

def errorL (a₁ a₂ : NativeFour rank b r) (i j : Fin 4) :
    NativeOne rank b r →L[ℝ] StrongDual ℝ (H1 rank) :=
  (pullDual (rank := rank) d).comp ((GlobalCovariantDualDifference.perturbation (extend4 (rank := rank) b r (a₁-a₂))).comp
    ((rotation (rank := rank) i j).comp (extend2 (rank := rank) b r)))

theorem errorL_apply (a₁ a₂ : NativeFour rank b r) (i j : Fin 4)
    (Y : NativeOne rank b r) (z : H1 rank) : errorL b r d a₁ a₂ i j Y z=
      inner ℝ (rotation (rank := rank) i j (extend2 (rank := rank) b r Y))
        (WeakNeumannSolver.bracketL volume (extend4 (rank := rank) b r (a₁-a₂))
          (GlobalSobolevCritical.valueFour (GlobalSobolevScalarOperator.operator d z))) := rfl

theorem difference_apply (a₁ a₂ : NativeFour rank b r) (i j : Fin 4) (X Y : NativeOne rank b r) :
    rateL b r d a₁ i j X-rateL b r d a₂ i j Y=
      rateL b r d a₁ i j (X-Y)+errorL b r d a₁ a₂ i j Y := by
  let K := (rotation (rank := rank) i j).comp (extend2 (rank := rank) b r)
  let P := pullDual (rank := rank) d
  change P (dualL (extend4 (rank := rank) b r a₁) (K X))-P (dualL (extend4 (rank := rank) b r a₂) (K Y))=_
  calc
    _ = P (dualL (extend4 (rank := rank) b r a₁) (K X)-dualL (extend4 (rank := rank) b r a₂) (K Y)) := (P.map_sub _ _).symm
    _ = P (dualL (extend4 (rank := rank) b r a₁) (K X-K Y)+
        GlobalCovariantDualDifference.perturbation (extend4 (rank := rank) b r a₁-extend4 (rank := rank) b r a₂) (K Y)) :=
      congrArg P (GlobalCovariantDualDifference.dual_difference _ _ _ _)
    _ = P (dualL (extend4 (rank := rank) b r a₁) (K (X-Y)))+
        P (GlobalCovariantDualDifference.perturbation (extend4 (rank := rank) b r (a₁-a₂)) (K Y)) := by
      have hK : K (X-Y)=K X-K Y := K.map_sub X Y
      have hA : extend4 (rank := rank) b r (a₁-a₂)=extend4 (rank := rank) b r a₁-extend4 (rank := rank) b r a₂ := (extend4 (rank := rank) b r).map_sub a₁ a₂
      have hM := congrArg (dualL (extend4 (rank := rank) b r a₁)) hK.symm
      have hE := congrArg (fun a : Connection rank => GlobalCovariantDualDifference.perturbation a (K Y)) hA.symm
      exact (P.map_add _ _).trans (congrArg₂ (fun f g : StrongDual ℝ (H1 rank) => f+g)
        (congrArg P hM) (congrArg P hE))
    _ = _ := rfl

theorem norm_rateL_apply_le (a : NativeFour rank b r) (i j : Fin 4) (X : NativeOne rank b r) :
    ‖rateL b r d a i j X‖≤2*‖GlobalSobolevScalarOperator.operator (rank := rank) d‖*
      GlobalCovariantTestDual.bound (extend4 (rank := rank) b r a)*‖X‖ := by
  have hx : ‖rotation (rank := rank) i j (extend2 (rank := rank) b r X)‖≤2*‖X‖ := by
    have hX : ‖extend2 (rank := rank) b r X‖=‖X‖ := LpZeroExtensionLinear.norm_map volume (ball b r) measurableSet_ball 2 X
    exact (norm_rotation_le i j (extend2 (rank := rank) b r X)).trans_eq (congrArg (fun t : ℝ => 2*t) hX)
  calc
    _ ≤ ‖GlobalSobolevScalarOperator.operator (rank := rank) d‖*
        ‖dualL (extend4 (rank := rank) b r a) (rotation (rank := rank) i j (extend2 (rank := rank) b r X))‖ := norm_pullDual_apply_le d _
    _ ≤ ‖GlobalSobolevScalarOperator.operator (rank := rank) d‖*
        (GlobalCovariantTestDual.bound (extend4 (rank := rank) b r a)*(2*‖X‖)) :=
      mul_le_mul_of_nonneg_left ((norm_dualL_apply_le _ _).trans
        (mul_le_mul_of_nonneg_left hx (bound_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

theorem norm_errorL_apply_le (a₁ a₂ : NativeFour rank b r) (i j : Fin 4) (Y : NativeOne rank b r) :
    ‖errorL b r d a₁ a₂ i j Y‖≤4*(SmoothBallSobolev.smoothConstant : ℝ)*
      ‖GlobalSobolevScalarOperator.operator (rank := rank) d‖*‖a₁-a₂‖*‖Y‖ := by
  have hy : ‖rotation (rank := rank) i j (extend2 (rank := rank) b r Y)‖≤2*‖Y‖ := by
    have hY : ‖extend2 (rank := rank) b r Y‖=‖Y‖ := LpZeroExtensionLinear.norm_map volume (ball b r) measurableSet_ball 2 Y
    exact (norm_rotation_le i j (extend2 (rank := rank) b r Y)).trans_eq (congrArg (fun t : ℝ => 2*t) hY)
  have ha : ‖extend4 (rank := rank) b r (a₁-a₂)‖=‖a₁-a₂‖ := LpZeroExtensionLinear.norm_map volume (ball b r) measurableSet_ball 4 _
  calc
    _ ≤ ‖GlobalSobolevScalarOperator.operator (rank := rank) d‖*
        ‖GlobalCovariantDualDifference.perturbation (extend4 (rank := rank) b r (a₁-a₂)) (rotation (rank := rank) i j (extend2 (rank := rank) b r Y))‖ :=
      norm_pullDual_apply_le d _
    _ ≤ ‖GlobalSobolevScalarOperator.operator (rank := rank) d‖*
        (2*(SmoothBallSobolev.smoothConstant : ℝ)*‖extend4 (rank := rank) b r (a₁-a₂)‖*‖rotation (rank := rank) i j (extend2 (rank := rank) b r Y)‖) :=
      mul_le_mul_of_nonneg_left (GlobalCovariantDualDifference.norm_perturbation_apply_le _ _) (norm_nonneg _)
    _ ≤ ‖GlobalSobolevScalarOperator.operator (rank := rank) d‖*
        (2*(SmoothBallSobolev.smoothConstant : ℝ)*‖a₁-a₂‖*(2*‖Y‖)) := by
      rw [ha]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (by positivity)) (norm_nonneg _)
    _ = _ := by ring

theorem norm_difference_le (a₁ a₂ : NativeFour rank b r) (i j : Fin 4) (X Y : NativeOne rank b r) :
    ‖rateL b r d a₁ i j X-rateL b r d a₂ i j Y‖≤
      2*‖GlobalSobolevScalarOperator.operator (rank := rank) d‖*GlobalCovariantTestDual.bound (extend4 (rank := rank) b r a₁)*‖X-Y‖+
      4*(SmoothBallSobolev.smoothConstant : ℝ)*‖GlobalSobolevScalarOperator.operator (rank := rank) d‖*‖a₁-a₂‖*‖Y‖ := by
  rw [difference_apply]
  exact (norm_add_le _ _).trans (add_le_add (norm_rateL_apply_le b r d a₁ i j _) (norm_errorL_apply_le b r d a₁ a₂ i j Y))

end
end YangMillsUniqueness.Spatial.LocalizedNativeRateComparison
