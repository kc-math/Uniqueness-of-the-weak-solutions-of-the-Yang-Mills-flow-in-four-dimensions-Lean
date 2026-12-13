import YangMillsUniqueness.Spatial.NeumannForcingPerturbation
import YangMillsUniqueness.Spatial.BallNeumannCriticalGradient
import YangMillsUniqueness.Spatial.CoulombDriftCompatibility

/-!
# Constructed full-ball H2 inverse with a critical normal Coulomb drift

The actual L4 first derivative of the base Neumann inverse constructs
the L2 commutator drift. Full weak normal Coulomb testing proves its
zero integral. The geometric series thus acts on genuine compatible
forcing, with no assumed elliptic solver or compatibility conclusion.
The output retains the same H1 solution, full-ball Hessian and canonical
zero normal trace, and solves the literal strong drift equation.
-/

namespace YangMillsUniqueness.Spatial.BallCriticalNeumannInverse
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed NeumannSmoothIdentification NeumannHessianOperator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable (rank : ℕ) {r : ℝ}

abbrev Coefficient (rank : ℕ) (r : ℝ) := Lp (CoefficientFiber rank) 4 (domainMeasure (ball (0 : Domain) r))

def rawCorrection (hr : 0 < r) (a : Coefficient rank r) : Forcing rank r →L[ℝ] Value rank (0 : Domain) r :=
  (CoulombDriftCompatibility.contraction (domainMeasure (ball (0 : Domain) r)) a).comp
    (BallNeumannCriticalGradient.gradientFour hr)

theorem correction_mean (hr : 0 < r) (a : Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (f : Forcing rank r) :
    (∫ x, rawCorrection rank hr a f x ∂domainMeasure (ball (0 : Domain) r)) = 0 := by
  have hu : WeakGradient (ball (0 : Domain) r) (baseValue hr f.val) (baseGradient hr f.val) :=
    ((mem_meanZeroGraph_iff (ball (0 : Domain) r) (baseInverse hr f.val).val).mp (baseInverse hr f.val).property).1
  exact CoulombDriftCompatibility.integral_contraction_eq_zero (ball (0 : Domain) r) a
    (BallNeumannCriticalGradient.gradientFour hr f) (baseValue hr f.val) (baseGradient hr f.val)
    hu (BallNeumannCriticalGradient.gradientFour_ae hr f) ha

def correction (hr : 0 < r) (a : Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) : Forcing rank r →L[ℝ] Forcing rank r :=
  (rawCorrection rank hr a).codRestrict (compatibleForcing rank r) (fun f => by
    change NeumannBoundaryData.integralL (domainMeasure (ball (0 : Domain) r)) (rawCorrection rank hr a f) = 0
    rw [NeumannBoundaryData.integralL_apply]
    exact correction_mean rank hr a ha f)

def size (a : Coefficient rank r) : ℝ := 136*(SmoothBallSobolev.smoothConstant : ℝ)*‖a‖

theorem size_nonneg (a : Coefficient rank r) : 0 ≤ size rank a := by unfold size; positivity

theorem norm_correction_apply_le (hr : 0 < r) (a : Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (f : Forcing rank r) :
    ‖correction rank hr a ha f‖ ≤ size rank a*‖f‖ := by
  change ‖CoulombDriftCompatibility.contraction (domainMeasure (ball (0 : Domain) r)) a
    (BallNeumannCriticalGradient.gradientFour hr f)‖ ≤ _
  calc
    _ ≤ 2*‖a‖*‖BallNeumannCriticalGradient.gradientFour hr f‖ := CoulombDriftCompatibility.norm_contraction_le _ _ _
    _ ≤ 2*‖a‖*((68*(SmoothBallSobolev.smoothConstant : ℝ))*‖f‖) :=
      mul_le_mul_of_nonneg_left (BallNeumannCriticalGradient.norm_gradientFour_apply_le hr f) (by positivity)
    _ = _ := by unfold size; ring

theorem norm_correction_le (hr : 0 < r) (a : Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) : ‖correction rank hr a ha‖ ≤ size rank a :=
  ContinuousLinearMap.opNorm_le_bound _ (size_nonneg rank a) (norm_correction_apply_le rank hr a ha)

def effective (hr : 0 < r) (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size rank a < 1) : Forcing rank r →L[ℝ] Forcing rank r :=
  NeumannForcingPerturbation.inverse rank r (correction rank hr a ha) ((norm_correction_le rank hr a ha).trans_lt hs)

theorem effective_equation (hr : 0 < r) (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size rank a < 1) (f : Forcing rank r) :
    effective rank hr a ha hs f - correction rank hr a ha (effective rank hr a ha hs f) = f :=
  NeumannForcingPerturbation.inverse_sub rank r (correction rank hr a ha) _ f

theorem norm_effective_le (hr : 0 < r) (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size rank a < 1) : ‖effective rank hr a ha hs‖ ≤ 1/(1-size rank a) := by
  have hk : 0 < 1-size rank a := by linarith
  have hn := norm_correction_le rank hr a ha
  exact (NeumannForcingPerturbation.norm_inverse_le rank r (correction rank hr a ha) _).trans
    (div_le_div_of_nonneg_left (by norm_num) hk (by linarith))

def solution (hr : 0 < r) (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size rank a < 1) : Forcing rank r →L[ℝ] MeanZeroSpace (rank := rank) (ball (0 : Domain) r) :=
  (baseInverse hr).comp ((compatibleForcing rank r).subtypeL.comp (effective rank hr a ha hs))

def hessian (hr : 0 < r) (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size rank a < 1) : Forcing rank r →L[ℝ]
      Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  (NeumannHessianOperator.hessianL hr).comp (effective rank hr a ha hs)

def gradientFour (hr : 0 < r) (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size rank a < 1) : Forcing rank r →L[ℝ]
      Lp (CoefficientFiber rank) 4 (domainMeasure (ball (0 : Domain) r)) :=
  (BallNeumannCriticalGradient.gradientFour hr).comp (effective rank hr a ha hs)

theorem gradientFour_ae (hr : 0 < r) (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size rank a < 1) (f : Forcing rank r) :
    gradientFour rank hr a ha hs f =ᵐ[domainMeasure (ball (0 : Domain) r)]
      gradient (ball (0 : Domain) r) (solution rank hr a ha hs f) :=
  BallNeumannCriticalGradient.gradientFour_ae hr (effective rank hr a ha hs f)

theorem norm_gradientFour_le (hr : 0 < r) (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size rank a < 1) :
    ‖gradientFour rank hr a ha hs‖ ≤ (68*(SmoothBallSobolev.smoothConstant : ℝ))/(1-size rank a) := by
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (BallNeumannCriticalGradient.norm_gradientFour_le hr) (norm_effective_le rank hr a ha hs)
      (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem norm_hessian_le (hr : 0 < r) (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size rank a < 1) : ‖hessian rank hr a ha hs‖ ≤ 1/(1-size rank a) := by
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right (NeumannHessianOperator.norm_hessianL_le hr) (norm_nonneg _)).trans
      (by simpa only [one_mul] using norm_effective_le rank hr a ha hs))

theorem strong_equation (hr : 0 < r) (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size rank a < 1) (f : Forcing rank r) :
    (effective rank hr a ha hs f).val - CoulombDriftCompatibility.contraction (domainMeasure (ball (0 : Domain) r)) a
      (BallNeumannCriticalGradient.gradientFour hr (effective rank hr a ha hs f)) = f.val :=
  congrArg Subtype.val (effective_equation rank hr a ha hs f)

theorem hessian_weak (hr : 0 < r) (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size rank a < 1) (f : Forcing rank r) (j : Fin 4) :
    WeakGradient (ball (0 : Domain) r)
      (fun x => gradient (ball (0 : Domain) r) (solution rank hr a ha hs f) x j)
      (NeumannHessianOperator.selectedRows hr (effective rank hr a ha hs f) j) :=
  NeumannHessianOperator.selectedRows_weak hr (effective rank hr a ha hs f) j

theorem hessian_assemble (hr : 0 < r) (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size rank a < 1) (f : Forcing rank r) :
    hessian rank hr a ha hs f = HilbertArrayLp.assemble (domainMeasure (ball (0 : Domain) r)) 2
      (NeumannHessianOperator.selectedRows hr (effective rank hr a ha hs f)) :=
  NeumannHessianOperator.hessianL_assemble hr (effective rank hr a ha hs f)

theorem hessian_equation (hr : 0 < r) (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size rank a < 1) (f : Forcing rank r) :
    -Geometry.WeakNormalBallTrace.weakDivergence
      (NeumannHessianOperator.selectedRows hr (effective rank hr a ha hs f)) -
      CoulombDriftCompatibility.contraction (domainMeasure (ball (0 : Domain) r)) a
        (BallNeumannCriticalGradient.gradientFour hr (effective rank hr a ha hs f)) = f.val := by
  rw [NeumannBoundaryH2Trace.divergence_eq_neg hr _ (forcing_mean (effective rank hr a ha hs f)) _
    (NeumannHessianOperator.selectedRows_weak hr (effective rank hr a ha hs f)), neg_neg]
  exact strong_equation rank hr a ha hs f

theorem normalTrace_eq_zero (hr : 0 < r) (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size rank a < 1) (f : Forcing rank r) :
    let g := effective rank hr a ha hs f
    Geometry.WeakNormalBallTrace.normalTrace 0 hr (NeumannBoundaryH2Trace.gradientValues hr g.val)
      (NeumannHessianOperator.selectedRows hr g)
      (NeumannBoundaryH2Trace.gradientValues_weak hr g.val _ (NeumannHessianOperator.selectedRows_weak hr g)) = 0 := by
  intro g
  exact NeumannBoundaryH2Trace.normalTrace_eq_zero hr g.val (forcing_mean g) _ (NeumannHessianOperator.selectedRows_weak hr g)

end
end YangMillsUniqueness.Spatial.BallCriticalNeumannInverse
