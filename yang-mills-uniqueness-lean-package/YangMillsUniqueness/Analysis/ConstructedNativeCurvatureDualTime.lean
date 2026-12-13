import YangMillsUniqueness.Analysis.ConstructedCurvatureTestTimePrimitive
import YangMillsUniqueness.Analysis.CovariantDualTime
import YangMillsUniqueness.Spatial.NativeCurvatureDualPairing

/-! The SAME constructed connection and its literal temporal velocity
give genuine native H1-dual L2 time classes for the covariant exterior
rate. Their representative and quantitative bounds are constructed.
Identification as the curvature time derivative is a separate theorem. -/

namespace YangMillsUniqueness.ConstructedNativeCurvatureDualTime
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment HilbertCurvature NativeCurvatureDualPairing
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
local notation "μ" => domainMeasure (ball b r)
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)

def connection (t : ℝ) : NativeFour rank b r := (O.node (projIcc 0 T hT.le t)).connection.four

theorem continuous_connection : Continuous (connection O) := O.four_continuous.comp continuous_projIcc

theorem connection_ae_two (t : ℝ) : connection O t =ᵐ[μ] ConstructedCurvatureTestTimePrimitive.connection O t :=
  (O.node (projIcc 0 T hT.le t)).connection.four_ae.trans (O.node (projIcc 0 T hT.le t)).connection.two_ae.symm

theorem connection_skew (t : ℝ) : ∀ᵐ x ∂μ,∀ j,MatrixFiber.transpose (connection O t x j)= -connection O t x j :=
  (O.node (projIcc 0 T hT.le t)).lie.mono (fun _ hx j => G.lie_skew (hx j))

def globalConnection (t : ℝ) : GlobalCovariantTestDual.Connection rank := extend4 b r (connection O t)

theorem continuous_globalConnection : Continuous (globalConnection O) :=
  (extend4 b r).continuous.comp (continuous_connection O)

def rotatedVelocity (i j : Fin 4) (t : ℝ) : GlobalCovariantTestDual.Flux rank :=
  rotation i j (extend2 b r (O.temporal.velocity t))

theorem velocity_memLp : MemLp (fun t => O.temporal.velocity t) 2 ν :=
  (Lp.memLp O.temporal.velocity).mono_measure Measure.restrict_le_self

theorem rotatedVelocity_memLp (i j : Fin 4) : MemLp (rotatedVelocity O i j) 2 ν :=
  (velocity_memLp O).continuousLinearMap_comp ((rotation i j).comp (extend2 b r))

def velocityClass : Lp (NativeOne rank b r) 2 ν := (velocity_memLp O).toLp (fun t => O.temporal.velocity t)

theorem velocityClass_ae : velocityClass O =ᵐ[ν] fun t => O.temporal.velocity t := MemLp.coeFn_toLp _

def rate (i j : Fin 4) (t : ℝ) : StrongDual ℝ (Test rank b r) :=
  rateL b r (connection O t) i j (O.temporal.velocity t)

theorem rate_memLp (i j : Fin 4) : MemLp (rate O i j) 2 ν :=
  (CovariantDualTime.rate_memLp (globalConnection O) (continuous_globalConnection O).continuousOn
    (rotatedVelocity O i j) (rotatedVelocity_memLp O i j)).continuousLinearMap_comp (restrictDual b r)

def rateClass (i j : Fin 4) : Lp (StrongDual ℝ (Test rank b r)) 2 ν := (rate_memLp O i j).toLp (rate O i j)

theorem rateClass_ae (i j : Fin 4) : rateClass O i j =ᵐ[ν] rate O i j := MemLp.coeFn_toLp _

def bound : ℝ := 2*(1+2*ρ*(SmoothBallSobolev.smoothConstant : ℝ))

include O in
theorem smallness_nonneg : 0≤ρ := (norm_nonneg _).trans (O.small ⟨0,le_rfl,hT.le⟩)

include O in
theorem bound_nonneg : 0≤bound (ρ := ρ) := by
  have hρ := smallness_nonneg O
  unfold bound
  positivity

theorem norm_rate_le (i j : Fin 4) (t : ℝ) : ‖rate O i j t‖≤bound (ρ := ρ)*‖O.temporal.velocity t‖ := by
  have he : ‖extend4 b r (connection O t)‖=‖connection O t‖ :=
    LpZeroExtensionLinear.norm_map volume (ball b r) measurableSet_ball 4 (connection O t)
  apply (norm_rateL_apply_le b r (connection O t) i j (O.temporal.velocity t)).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold GlobalCovariantTestDual.bound
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ)≤2)
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (O.small (projIcc 0 T hT.le t)) (by norm_num)) (by positivity)) 1

theorem norm_rateClass_le (i j : Fin 4) : ‖rateClass O i j‖≤bound (ρ := ρ)*‖velocityClass O‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [rateClass_ae O i j,velocityClass_ae O] with t hr hv
  rw [hr,hv]
  exact norm_rate_le O i j t

end
end YangMillsUniqueness.ConstructedNativeCurvatureDualTime
