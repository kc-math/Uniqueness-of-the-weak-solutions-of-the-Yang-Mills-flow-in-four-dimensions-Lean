import YangMillsUniqueness.Spatial.BallCriticalNeumannInverse
import YangMillsUniqueness.Spatial.CoulombDriftPairing
import YangMillsUniqueness.Spatial.NeumannBoundaryH2Trace

/-!
# Full weak identification of the constructed critical Neumann inverse

The normal Coulomb integration identity identifies the literal L2 drift
with the divergence-form weak flux against every genuine H1 test. The
constructed strong solution is therefore the same existing unique
variational inverse. Its full-ball Hessian and zero canonical normal
trace pass to every weak solution, without a regularity premise.
-/

namespace YangMillsUniqueness.Spatial.BallCriticalNeumannRegularity
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed NeumannSmoothIdentification NeumannHessianOperator
open BallCriticalNeumannInverse
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable (rank : ℕ) {r : ℝ}

theorem energy_small (a : Coefficient rank r) (hs : size rank a < 1) :
    34*(SmoothBallSobolev.smoothConstant : ℝ)*‖a‖ < 1 := by
  have hn := mul_nonneg SmoothBallSobolev.smoothConstant.coe_nonneg (norm_nonneg a)
  change 136*(SmoothBallSobolev.smoothConstant : ℝ)*‖a‖ < 1 at hs
  nlinarith

theorem full_variational (hr : 0 < r) (a : Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (hs : size rank a < 1) (f : Forcing rank r)
    (w : SobolevTraceLinear.Space rank 0 r) :
    inner ℝ (NeumannBoundaryData.flux (SmoothBallSobolev.strongCriticalBound_ball rank 0 hr)
      (by positivity) a (solution rank hr a ha hs f)) (SobolevTraceLinear.graphGradient w) =
      inner ℝ f.val (SobolevTraceLinear.graphValue w) := by
  let g := effective rank hr a ha hs f
  let z := solution rank hr a ha hs f
  let q := value (ball (0 : Domain) r) z
  let D := gradient (ball (0 : Domain) r) z
  let v := SobolevTraceLinear.graphValue w
  let E := SobolevTraceLinear.graphGradient w
  have hu : WeakGradient (ball (0 : Domain) r) q D :=
    ((mem_meanZeroGraph_iff (ball (0 : Domain) r) z.val).mp z.property).1
  have hw : WeakGradient (ball (0 : Domain) r) v E := SobolevTraceLinear.weak_gradient w
  let u4 := WeakSobolevNeumann.valueL4L (ball (0 : Domain) r)
    (SmoothBallSobolev.strongCriticalBound_ball rank 0 hr) (by positivity) z
  let w4 := WeakBallCritical.valueFour 0 hr v E hw
  have hu4 : u4 =ᵐ[domainMeasure (ball (0 : Domain) r)] q :=
    WeakSobolevNeumann.valueL4_ae (ball (0 : Domain) r)
      (SmoothBallSobolev.strongCriticalBound_ball rank 0 hr) z
  have hw4 : w4 =ᵐ[domainMeasure (ball (0 : Domain) r)] v :=
    WeakBallCritical.valueFour_ae 0 hr v E hw
  have hD4 : BallNeumannCriticalGradient.gradientFour hr g =ᵐ[domainMeasure (ball (0 : Domain) r)] D :=
    BallNeumannCriticalGradient.gradientFour_ae hr g
  have hpair := CoulombDriftPairing.contraction_pairing hr a ha q v D E hu hw u4 w4
    (BallNeumannCriticalGradient.gradientFour hr g) hu4 hw4 hD4
  have hb : inner ℝ D E = inner ℝ g.val v := baseInverse_full_spec hr g.val (forcing_mean g) w
  have he : g.val - CoulombDriftCompatibility.contraction (domainMeasure (ball (0 : Domain) r)) a
      (BallNeumannCriticalGradient.gradientFour hr g) = f.val := strong_equation rank hr a ha hs f
  change inner ℝ (D + WeakNeumannSolver.bracketL (domainMeasure (ball (0 : Domain) r)) a u4) E = _
  calc
    _ = inner ℝ D E + inner ℝ (WeakNeumannSolver.bracketL (domainMeasure (ball (0 : Domain) r)) a u4) E :=
      inner_add_left _ _ _
    _ = inner ℝ g.val v - inner ℝ (CoulombDriftCompatibility.contraction (domainMeasure (ball (0 : Domain) r)) a
        (BallNeumannCriticalGradient.gradientFour hr g)) v := congrArg₂ (· + ·) hb hpair
    _ = inner ℝ (g.val-CoulombDriftCompatibility.contraction (domainMeasure (ball (0 : Domain) r)) a
        (BallNeumannCriticalGradient.gradientFour hr g)) v := (inner_sub_left _ _ _).symm
    _ = _ := congrArg (fun F : Value rank (0 : Domain) r => inner ℝ F v) he

theorem unique_energy_inverse (hr : 0 < r) (a : Coefficient rank r) (hs : size rank a < 1)
    (f : Forcing rank r) (z : MeanZeroSpace (rank := rank) (ball (0 : Domain) r))
    (hz : ∀ w : SobolevTraceLinear.Space rank 0 r,
      inner ℝ (NeumannBoundaryData.flux (SmoothBallSobolev.strongCriticalBound_ball rank 0 hr)
        (by positivity) a z) (SobolevTraceLinear.graphGradient w) = inner ℝ f.val (SobolevTraceLinear.graphValue w)) :
    z = NeumannBoundaryData.ballInverse hr a (energy_small rank a hs) (f.val,0) := by
  apply NeumannBoundaryData.inverse_unique (WeakBallPoincare.meanZeroPoincare_ball 0 hr) (by positivity)
    (SmoothBallSobolev.strongCriticalBound_ball rank 0 hr) (by positivity) hr a _ (f.val,0)
  intro w
  simpa only [NeumannBoundaryData.load_apply, inner_zero_left, mul_zero, add_zero] using hz w

theorem solution_eq_ballInverse (hr : 0 < r) (a : Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (hs : size rank a < 1) (f : Forcing rank r) :
    solution rank hr a ha hs f = NeumannBoundaryData.ballInverse hr a (energy_small rank a hs) (f.val,0) :=
  unique_energy_inverse rank hr a hs f _ (full_variational rank hr a ha hs f)

theorem full_weak_solution_eq (hr : 0 < r) (a : Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (hs : size rank a < 1)
    (f : Forcing rank r) (z : MeanZeroSpace (rank := rank) (ball (0 : Domain) r))
    (hz : ∀ w : SobolevTraceLinear.Space rank 0 r,
      inner ℝ (NeumannBoundaryData.flux (SmoothBallSobolev.strongCriticalBound_ball rank 0 hr)
        (by positivity) a z) (SobolevTraceLinear.graphGradient w) = inner ℝ f.val (SobolevTraceLinear.graphValue w)) :
    z = solution rank hr a ha hs f :=
  (unique_energy_inverse rank hr a hs f z hz).trans (solution_eq_ballInverse rank hr a ha hs f).symm

theorem normalTrace_solution (hr : 0 < r) (a : Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (hs : size rank a < 1) (f : Forcing rank r) :
    let g := effective rank hr a ha hs f
    WeakNormalBallTrace.normalTrace 0 hr
      (fun j => coefficientProjection (ball (0 : Domain) r) j (gradient (ball (0 : Domain) r) (solution rank hr a ha hs f)))
      (selectedRows hr g) (NeumannBoundaryH2Trace.gradientValues_weak hr g.val (selectedRows hr g) (selectedRows_weak hr g)) = 0 := by
  intro g
  exact NeumannBoundaryH2Trace.normalTrace_eq_zero hr g.val (forcing_mean g) (selectedRows hr g) (selectedRows_weak hr g)

theorem exists_hessian_of_full_weak_solution (hr : 0 < r) (a : Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (hs : size rank a < 1)
    (f : Forcing rank r) (z : MeanZeroSpace (rank := rank) (ball (0 : Domain) r))
    (hz : ∀ w : SobolevTraceLinear.Space rank 0 r,
      inner ℝ (NeumannBoundaryData.flux (SmoothBallSobolev.strongCriticalBound_ball rank 0 hr)
        (by positivity) a z) (SobolevTraceLinear.graphGradient w) = inner ℝ f.val (SobolevTraceLinear.graphValue w)) :
    ∃ H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)),
      (∀ j, WeakGradient (ball (0 : Domain) r) (fun x => gradient (ball (0 : Domain) r) z x j) (H j)) ∧
      ‖HilbertArrayLp.assemble (domainMeasure (ball (0 : Domain) r)) 2 H‖ ≤ (1/(1-size rank a))*‖f‖ := by
  let g := effective rank hr a ha hs f
  refine ⟨selectedRows hr g, ?_, ?_⟩
  · intro j
    rw [full_weak_solution_eq rank hr a ha hs f z hz]
    exact BallCriticalNeumannInverse.hessian_weak rank hr a ha hs f j
  · have he : hessian rank hr a ha hs f = HilbertArrayLp.assemble (domainMeasure (ball (0 : Domain) r)) 2 (selectedRows hr g) :=
      hessianL_assemble hr g
    rw [← he]
    exact ((hessian rank hr a ha hs).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (norm_hessian_le rank hr a ha hs) (norm_nonneg f))

end
end YangMillsUniqueness.Spatial.BallCriticalNeumannRegularity
