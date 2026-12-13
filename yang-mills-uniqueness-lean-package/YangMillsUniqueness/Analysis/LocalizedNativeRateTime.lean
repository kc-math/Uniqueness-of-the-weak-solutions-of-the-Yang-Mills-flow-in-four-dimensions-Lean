import YangMillsUniqueness.Spatial.LocalizedNativeRateComparison
import YangMillsUniqueness.Analysis.CovariantDualTime

/-! Actual localized native L2 dual time classes for a continuous L4
connection path and a genuine L2 velocity field. Compactness gives the
time bound. These classes do not presume any curvature time equation. -/
namespace YangMillsUniqueness.LocalizedNativeRateTime
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter WeakCoulombAlignment
open GlobalCovariantTestDual NativeCurvatureDualPairing LocalizedNativeRateComparison
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (b : Domain) (r : ℝ) (d : GlobalSmoothScalarProduct.Data)
  {T : ℝ} (a : ℝ → NativeFour rank b r) (ha : ContinuousOn a (Icc (0 : ℝ) T))

def globalConnection (t : ℝ) : Connection rank := extend4 (rank := rank) b r (a t)

include ha in
theorem continuousOn_globalConnection : ContinuousOn (globalConnection b r a) (Icc (0 : ℝ) T) :=
  (extend4 (rank := rank) b r).continuous.comp_continuousOn ha

def bound : ℝ := 2*‖GlobalSobolevScalarOperator.operator (rank := rank) d‖*
  CovariantDualTime.bound (globalConnection b r a) (continuousOn_globalConnection b r a ha)

theorem bound_nonneg : 0≤bound b r d a ha := by
  have h := CovariantDualTime.bound_nonneg (globalConnection b r a) (continuousOn_globalConnection b r a ha)
  exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) h

variable (X : ℝ → NativeOne rank b r)
  (hX : MemLp X 2 (volume.restrict (Icc (0 : ℝ) T)))

include ha in
theorem norm_rate_le (i j : Fin 4) {t : ℝ} (ht : t∈Icc 0 T) :
    ‖LocalizedNativeRateComparison.rateL b r d (a t) i j (X t)‖≤bound b r d a ha*‖X t‖ := by
  have hx : ‖rotation (rank := rank) i j (extend2 (rank := rank) b r (X t))‖≤2*‖X t‖ := by
    have hN : ‖extend2 (rank := rank) b r (X t)‖=‖X t‖ :=
      LpZeroExtensionLinear.norm_map volume (ball b r) measurableSet_ball 2 (X t)
    exact (norm_rotation_le i j (extend2 (rank := rank) b r (X t))).trans_eq (congrArg (fun s : ℝ => 2*s) hN)
  have hc := CovariantDualTime.norm_rate_le (globalConnection b r a)
    (continuousOn_globalConnection b r a ha) (fun s => rotation (rank := rank) i j (extend2 (rank := rank) b r (X s))) ht
  calc
    _ ≤ ‖GlobalSobolevScalarOperator.operator (rank := rank) d‖*
        ‖dualL (globalConnection b r a t) (rotation (rank := rank) i j (extend2 (rank := rank) b r (X t)))‖ := norm_pullDual_apply_le d _
    _ ≤ ‖GlobalSobolevScalarOperator.operator (rank := rank) d‖*
        (CovariantDualTime.bound (globalConnection b r a) (continuousOn_globalConnection b r a ha)*(2*‖X t‖)) :=
      mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hx
        (CovariantDualTime.bound_nonneg _ _))) (norm_nonneg _)
    _ = _ := by unfold bound; ring

include ha hX in
theorem rate_memLp (i j : Fin 4) :
    MemLp (fun t => LocalizedNativeRateComparison.rateL b r d (a t) i j (X t)) 2
      (volume.restrict (Icc (0 : ℝ) T)) :=
  (CovariantDualTime.rate_memLp (globalConnection b r a) (continuousOn_globalConnection b r a ha)
    (fun t => rotation (rank := rank) i j (extend2 (rank := rank) b r (X t)))
    (hX.continuousLinearMap_comp ((rotation (rank := rank) i j).comp (extend2 (rank := rank) b r)))).continuousLinearMap_comp (pullDual (rank := rank) d)

def classOf (i j : Fin 4) : Lp (StrongDual ℝ (H1 rank)) 2 (volume.restrict (Icc (0 : ℝ) T)) :=
  (rate_memLp b r d a ha X hX i j).toLp (fun t => LocalizedNativeRateComparison.rateL b r d (a t) i j (X t))

theorem classOf_ae (i j : Fin 4) : classOf b r d a ha X hX i j =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
    fun t => LocalizedNativeRateComparison.rateL b r d (a t) i j (X t) := MemLp.coeFn_toLp _

theorem norm_classOf_le (i j : Fin 4) :
    ‖classOf b r d a ha X hX i j‖≤bound b r d a ha*‖hX.toLp X‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [classOf_ae b r d a ha X hX i j,hX.coeFn_toLp,
    ae_restrict_mem measurableSet_Icc] with t hR hx ht
  rw [hR,hx]
  exact norm_rate_le b r d a ha X i j ht

include ha hX in
theorem rate_integrable (i j : Fin 4) :
    IntegrableOn (fun t => LocalizedNativeRateComparison.rateL b r d (a t) i j (X t)) (Icc 0 T) :=
  (rate_memLp b r d a ha X hX i j).integrable (by norm_num)

end
end YangMillsUniqueness.LocalizedNativeRateTime
