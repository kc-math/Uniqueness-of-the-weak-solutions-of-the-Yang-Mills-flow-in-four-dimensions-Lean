import YangMillsUniqueness.Spatial.WeakBallCritical
import YangMillsUniqueness.Spatial.WeakNeumannSolver
import YangMillsUniqueness.Spatial.SobolevTraceTransport
import YangMillsUniqueness.Spatial.SkewLieProjection
import YangMillsUniqueness.Spatial.SmoothMatrixMultiplier
import YangMillsUniqueness.Spatial.CoulombDriftCompatibility

/-!
# The weak normal Coulomb integration identity for the critical drift

The actual smooth potential [w,u transpose] is admissible in the full
normal Coulomb identity. Actual H1/L4 graph approximation passes the
result through genuine L2 Holder brackets. No derivative or trace of the
rough L4 connection, and no boundedness of either H1 potential, is used.
-/

namespace YangMillsUniqueness.Spatial.CoulombDriftPairing
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare WeakBallTrace
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance ballFinite (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {r : ℝ}

def transposeCoefficients (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) :
    Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)) :=
  (mapCoefficientsCLM MatrixFiber.transposeL).compLpL 4 (domainMeasure (ball c r)) a

theorem transposeCoefficients_ae (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) :
    transposeCoefficients a =ᵐ[domainMeasure (ball c r)] fun x => mapCoefficients MatrixFiber.transposeL (a x) :=
  (mapCoefficientsCLM MatrixFiber.transposeL).coeFn_compLpL a

theorem inner_commutator_test (a u w : MatrixFiber rank) :
    inner ℝ ⁅a,u⁆ w = inner ℝ a ⁅w,MatrixFiber.transpose u⁆ := by
  simp only [Ring.lie_def,inner_sub_left,inner_sub_right]
  rw [MatrixFiber.inner_mul_right a u w,MatrixFiber.inner_mul_left u a w]

def testPotential (u w : Domain → MatrixFiber rank) (x : Domain) : MatrixFiber rank :=
  ⁅w x,MatrixFiber.transpose (u x)⁆

theorem testPotential_smooth {u w : Domain → MatrixFiber rank}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (testPotential u w) := by
  let uT : Domain → MatrixFiber rank := fun x => MatrixFiber.transpose (u x)
  have hT : ContDiff ℝ (⊤ : ℕ∞) uT := MatrixFiber.transposeL.contDiff.comp hu
  change ContDiff ℝ (⊤ : ℕ∞) (fun x => w x*uT x-uT x*w x)
  have hL : ContDiff ℝ (⊤ : ℕ∞) (fun x => w x*uT x) := CoordinateGauge.Calculus.contDiff_mul hw hT
  have hR : ContDiff ℝ (⊤ : ℕ∞) (fun x => uT x*w x) := CoordinateGauge.Calculus.contDiff_mul hT hw
  exact hL.sub hR

theorem coordinateGradient_testPotential {u w : Domain → MatrixFiber rank}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (x : Domain) (i : Fin 4) :
    coordinateGradient (testPotential u w) x i =
      ⁅coordinateGradient w x i,MatrixFiber.transpose (u x)⁆ +
      ⁅w x,MatrixFiber.transpose (coordinateGradient u x i)⁆ := by
  let uT : Domain → MatrixFiber rank := fun x => MatrixFiber.transpose (u x)
  have hT : ContDiff ℝ 1 uT := MatrixFiber.transposeL.contDiff.comp (hu.of_le (by simp))
  have hTP : coordinateGradient uT x = mapCoefficients MatrixFiber.transposeL (coordinateGradient u x) :=
    SobolevTraceTransport.coordinateGradient_map MatrixFiber.transposeL u (hu.of_le (by simp)) x
  let f : Domain → MatrixFiber rank := fun y => w y*uT y
  let g : Domain → MatrixFiber rank := fun y => uT y*w y
  have hF : ContDiff ℝ 1 f := by
    simpa only [f,Function.comp_def,Reuse.realMultiplication_apply] using
      (((Reuse.realMultiplication (V := MatrixFiber rank)).contDiff.comp (hw.of_le (by simp))).clm_apply hT)
  have hG : ContDiff ℝ 1 g := by
    simpa only [g,Function.comp_def,Reuse.realMultiplication_apply] using
      (((Reuse.realMultiplication (V := MatrixFiber rank)).contDiff.comp hT).clm_apply (hw.of_le (by simp)))
  change coordinateGradient (f-g) x i = _
  rw [BallTraceEstimate.coordinateGradient_sub f g hF hG x]
  change coordinateGradient (fun y => w y*uT y) x i - coordinateGradient (fun y => uT y*w y) x i = _
  rw [SmoothMatrixMultiplier.coordinateGradient_mul uT w hT (hw.of_le (by simp)),
    SmoothMatrixMultiplier.coordinateGradient_mul w uT (hw.of_le (by simp)) hT,hTP,mapCoefficients_apply]
  change coordinateGradient w x i*MatrixFiber.transpose (u x) + w x*MatrixFiber.transpose (coordinateGradient u x i) -
    (MatrixFiber.transpose (coordinateGradient u x i)*w x + MatrixFiber.transpose (u x)*coordinateGradient w x i) = _
  simp only [Ring.lie_def]
  noncomm_ring

theorem fibre_pairing (a D E : CoefficientFiber rank) (u w : MatrixFiber rank) :
    inner ℝ (WeakNeumannSolver.coefficientBracket a u) E +
      inner ℝ D (WeakNeumannSolver.coefficientBracket (mapCoefficients MatrixFiber.transposeL a) w) =
    inner ℝ a (WithLp.toLp 2 (fun i : Fin 4 => ⁅E i,MatrixFiber.transpose u⁆ + ⁅w,MatrixFiber.transpose (D i)⁆)) := by
  simp only [PiLp.inner_apply,WeakNeumannSolver.coefficientBracket_apply,mapCoefficients_apply,
    MatrixFiber.transposeL_apply,PiLp.toLp_apply,inner_add_right,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_commutator_test]
  congr 1
  exact (SkewLieProjection.inner_commutator (a i) (D i) w).symm.trans (inner_commutator_test (a i) (D i) w)

theorem continuous_memLp_ball {V : Type*} [NormedAddCommGroup V]
    {f : Domain → V} (hf : Continuous f) : MemLp f 2 (domainMeasure (ball c r)) :=
  (CoordinateCurvature.memLp_restrict_compact f hf (closedBall c r) (isCompact_closedBall c r) 2).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

theorem smooth_pairing (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : WeakNormalCoulomb (ball c r) a)
    (u w : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (u4 w4 : Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)))
    (D E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hu4 : u4 =ᵐ[domainMeasure (ball c r)] u) (hw4 : w4 =ᵐ[domainMeasure (ball c r)] w)
    (hD : D =ᵐ[domainMeasure (ball c r)] coordinateGradient u)
    (hE : E =ᵐ[domainMeasure (ball c r)] coordinateGradient w) :
    inner ℝ (WeakNeumannSolver.bracketL (domainMeasure (ball c r)) a u4) E +
      inner ℝ D (WeakNeumannSolver.bracketL (domainMeasure (ball c r)) (transposeCoefficients a) w4) = 0 := by
  let Q := testPotential u w
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := testPotential_smooth hu hw
  have hQm : MemLp Q 2 (domainMeasure (ball c r)) := continuous_memLp_ball hQ.continuous
  have hGm : MemLp (coordinateGradient Q) 2 (domainMeasure (ball c r)) :=
    continuous_memLp_ball (continuous_coordinateGradient (hQ.of_le (by simp)))
  have ha2 : MemLp a 2 (domainMeasure (ball c r)) := (Lp.memLp a).mono_exponent (by norm_num)
  have hI : Integrable (fun x => inner ℝ (a x) (coordinateGradient Q x)) (domainMeasure (ball c r)) :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 ha2 hGm)
  have hz := ha Q (coordinateGradient Q) ⟨hQm,hGm,SmoothWeakGradient.weakGradient_coordinateGradient (hQ.of_le (by simp)) _⟩ hI
  have hL := L2.integrable_inner (𝕜 := ℝ) (WeakNeumannSolver.bracketL (domainMeasure (ball c r)) a u4) E
  have hR := L2.integrable_inner (𝕜 := ℝ) D (WeakNeumannSolver.bracketL (domainMeasure (ball c r)) (transposeCoefficients a) w4)
  rw [L2.inner_def,L2.inner_def,← integral_add hL hR]
  refine (integral_congr_ae ?_).trans hz
  filter_upwards [WeakNeumannSolver.bracketL_ae (domainMeasure (ball c r)) a u4,
    WeakNeumannSolver.bracketL_ae (domainMeasure (ball c r)) (transposeCoefficients a) w4,
    transposeCoefficients_ae a,hu4,hw4,hD,hE] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  apply (fibre_pairing (a x) (coordinateGradient u x) (coordinateGradient w x) (u x) (w x)).trans
  congr 1
  apply PiLp.ext
  intro i
  exact (coordinateGradient_testPotential hu hw x i).symm

theorem pairing (hr : 0 < r)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) (ha : WeakNormalCoulomb (ball c r) a)
    (q v : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hq : WeakGradient (ball c r) q D) (hv : WeakGradient (ball c r) v E)
    (u4 w4 : Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)))
    (hu4 : u4 =ᵐ[domainMeasure (ball c r)] q) (hw4 : w4 =ᵐ[domainMeasure (ball c r)] v) :
    inner ℝ (WeakNeumannSolver.bracketL (domainMeasure (ball c r)) a u4) E +
      inner ℝ D (WeakNeumannSolver.bracketL (domainMeasure (ball c r)) (transposeCoefficients a) w4) = 0 := by
  obtain ⟨A⟩ := WeakBallCritical.nonempty_criticalApproximation c hr q D hq
  obtain ⟨B⟩ := WeakBallCritical.nonempty_criticalApproximation c hr v E hv
  have hu : WeakBallCritical.valueFour c hr q D hq = u4 :=
    Lp.ext ((WeakBallCritical.valueFour_ae c hr q D hq).trans hu4.symm)
  have hw : WeakBallCritical.valueFour c hr v E hv = w4 :=
    Lp.ext ((WeakBallCritical.valueFour_ae c hr v E hv).trans hw4.symm)
  have hAu : Tendsto A.four atTop (𝓝 u4) := hu ▸ A.four_tendsto
  have hBw : Tendsto B.four atTop (𝓝 w4) := hw ▸ B.four_tendsto
  have hL := (((WeakNeumannSolver.bracketL (domainMeasure (ball c r)) a).continuous.tendsto u4).comp hAu).inner (𝕜 := ℝ) B.gradient_tendsto
  have hR := A.gradient_tendsto.inner (𝕜 := ℝ)
    (((WeakNeumannSolver.bracketL (domainMeasure (ball c r)) (transposeCoefficients a)).continuous.tendsto w4).comp hBw)
  have he (n : ℕ) := smooth_pairing a ha (A.field n) (B.field n) (A.smooth n) (B.smooth n)
    (A.four n) (B.four n) (A.gradient n) (B.gradient n) (A.four_ae n) (B.four_ae n) (A.gradient_ae n) (B.gradient_ae n)
  exact tendsto_nhds_unique (hL.add hR) (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).symm))

theorem contraction_adjoint (a D : CoefficientFiber rank) (w : MatrixFiber rank) :
    inner ℝ (CoulombDriftCompatibility.pointwise a D) w =
      inner ℝ D (WeakNeumannSolver.coefficientBracket (mapCoefficients MatrixFiber.transposeL a) w) := by
  simp only [CoulombDriftCompatibility.pointwise,sum_inner,PiLp.inner_apply,
    WeakNeumannSolver.coefficientBracket_apply,mapCoefficients_apply,MatrixFiber.transposeL_apply]
  exact Finset.sum_congr rfl fun i _ => SkewLieProjection.inner_commutator (a i) (D i) w

theorem contraction_pairing (hr : 0 < r)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) (ha : WeakNormalCoulomb (ball c r) a)
    (q v : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hq : WeakGradient (ball c r) q D) (hv : WeakGradient (ball c r) v E)
    (u4 w4 : Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)))
    (D4 : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (hu4 : u4 =ᵐ[domainMeasure (ball c r)] q) (hw4 : w4 =ᵐ[domainMeasure (ball c r)] v)
    (hD4 : D4 =ᵐ[domainMeasure (ball c r)] D) :
    inner ℝ (WeakNeumannSolver.bracketL (domainMeasure (ball c r)) a u4) E =
      -inner ℝ (CoulombDriftCompatibility.contraction (domainMeasure (ball c r)) a D4) v := by
  have hadj : inner ℝ (CoulombDriftCompatibility.contraction (domainMeasure (ball c r)) a D4) v =
      inner ℝ D (WeakNeumannSolver.bracketL (domainMeasure (ball c r)) (transposeCoefficients a) w4) := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [CoulombDriftCompatibility.contraction_ae (domainMeasure (ball c r)) a D4,
      WeakNeumannSolver.bracketL_ae (domainMeasure (ball c r)) (transposeCoefficients a) w4,
      transposeCoefficients_ae a,hw4,hD4] with x hc hb ht hw hd
    rw [hc,hb,ht,hw,hd]
    exact contraction_adjoint (a x) (D x) (v x)
  have he := pairing hr a ha q v D E hq hv u4 w4 hu4 hw4
  rw [← hadj] at he
  exact eq_neg_of_add_eq_zero_left he

end
end YangMillsUniqueness.Spatial.CoulombDriftPairing
