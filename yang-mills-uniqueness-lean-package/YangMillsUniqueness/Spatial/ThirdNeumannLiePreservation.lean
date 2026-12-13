import YangMillsUniqueness.Spatial.ThirdNeumannCompatibleDrift
import YangMillsUniqueness.Spatial.BallCriticalLieNeumann

/-!
# Actual Lie preservation for the strong critical Neumann equation

Lowering the same W2,3 solution faithfully gives the already constructed
L2 forcing correction equation. The actual inverse identity identifies
its H1 image with the previously proved Lie-valued weak solution. Actual
weak derivative uniqueness then retains Lie membership of its Hessian.
No Lie membership of the source Hessian or of the solution is assumed.
-/

namespace YangMillsUniqueness.Spatial.ThirdNeumannLiePreservation
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph ThirdNeumannOperator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)

def lowerForcing (f : ThirdNeumannOperator.Forcing rank r) : NeumannHessianOperator.Forcing rank r :=
  ⟨FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) f.val,f.property⟩

theorem lower_equation (a : ThirdNeumannCompatibleDrift.Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (f : ThirdNeumannOperator.Forcing rank r) (z : ThirdNeumannOperator.Space rank hr)
    (hz : ThirdNeumannCompatibleDrift.equation hr a ha z=f) :
    ThirdNeumannDriftInjectivity.lowerSource hr z-
        BallCriticalNeumannInverse.correction rank hr a ha (ThirdNeumannDriftInjectivity.lowerSource hr z) =
      lowerForcing f := by
  have hv : negativeLaplacian z.val-ThirdSobolevDrift.drift 0 hr a z.val=f.val := congrArg Subtype.val hz
  have hl := congrArg (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r))) hv
  rw [map_sub,ThirdNeumannDriftInjectivity.drift_lower_eq] at hl
  apply Subtype.ext
  exact hl

theorem lower_source_eq_effective (a : ThirdNeumannCompatibleDrift.Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : BallCriticalNeumannInverse.size rank a < 1)
    (f : ThirdNeumannOperator.Forcing rank r) (z : ThirdNeumannOperator.Space rank hr)
    (hz : ThirdNeumannCompatibleDrift.equation hr a ha z=f) :
    ThirdNeumannDriftInjectivity.lowerSource hr z=
      BallCriticalNeumannInverse.effective rank hr a ha hs (lowerForcing f) := by
  have h := NeumannForcingPerturbation.inverse_equation rank r
    (BallCriticalNeumannInverse.correction rank hr a ha)
    ((BallCriticalNeumannInverse.norm_correction_le rank hr a ha).trans_lt hs)
    (ThirdNeumannDriftInjectivity.lowerSource hr z)
  change BallCriticalNeumannInverse.effective rank hr a ha hs
    (ThirdNeumannDriftInjectivity.lowerSource hr z-
      BallCriticalNeumannInverse.correction rank hr a ha (ThirdNeumannDriftInjectivity.lowerSource hr z))=
        ThirdNeumannDriftInjectivity.lowerSource hr z at h
  rw [lower_equation hr a ha f z hz] at h
  exact h.symm

theorem energy_eq_solution (a : ThirdNeumannCompatibleDrift.Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : BallCriticalNeumannInverse.size rank a < 1)
    (f : ThirdNeumannOperator.Forcing rank r) (z : ThirdNeumannOperator.Space rank hr)
    (hz : ThirdNeumannCompatibleDrift.equation hr a ha z=f) :
    ThirdNeumannIdentification.energy hr z=
      BallCriticalNeumannInverse.solution rank hr a ha hs (lowerForcing f) := by
  rw [ThirdNeumannIdentification.energy_eq_baseInverse]
  change NeumannSmoothIdentification.baseInverse hr (ThirdNeumannDriftInjectivity.lowerSource hr z).val=
    NeumannSmoothIdentification.baseInverse hr
      (BallCriticalNeumannInverse.effective rank hr a ha hs (lowerForcing f)).val
  rw [lower_source_eq_effective hr a ha hs f z hz]

theorem solution_mem (G : ClosedMatrixGroup rank)
    (a : ThirdNeumannCompatibleDrift.Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : BallCriticalNeumannInverse.size rank a < 1)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (f : ThirdNeumannOperator.Forcing rank r)
    (hfLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), f.val x ∈ G.lie)
    (z : ThirdNeumannOperator.Space rank hr)
    (hz : ThirdNeumannCompatibleDrift.equation hr a ha z=f) :
    (∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), value (ball (0 : Domain) r) z.val x ∈ G.lie) ∧
    (∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, gradient (ball (0 : Domain) r) z.val x i ∈ G.lie) ∧
    (∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ j i : Fin 4, hessian (ball (0 : Domain) r) z.val x j i ∈ G.lie) := by
  have hf2 : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), (lowerForcing f).val x ∈ G.lie := by
    filter_upwards [hfLie,FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r)) f.val] with x hx he
    exact he.symm ▸ hx
  have hmem := BallCriticalLieNeumann.solution_mem hr G a ha hs haLie (lowerForcing f) hf2
  have he := energy_eq_solution hr a ha hs f z hz
  have hq : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), valueTwo z.val x ∈ G.lie := by
    have hv := congrArg (WeakSobolevClosed.value (ball (0 : Domain) r)) he
    change valueTwo z.val=WeakSobolevClosed.value (ball (0 : Domain) r)
      (BallCriticalNeumannInverse.solution rank hr a ha hs (lowerForcing f)) at hv
    rw [hv]
    exact hmem.1
  have hD : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, gradientTwo z.val x i ∈ G.lie := by
    have hv := congrArg (WeakSobolevClosed.gradient (ball (0 : Domain) r)) he
    change gradientTwo z.val=WeakSobolevClosed.gradient (ball (0 : Domain) r)
      (BallCriticalNeumannInverse.solution rank hr a ha hs (lowerForcing f)) at hv
    rw [hv]
    exact hmem.2
  have hrows (j : Fin 4) : WeakGradient (ball (0 : Domain) r)
      (fun x => gradientTwo z.val x j) (hessianRowTwo j z.val) := by
    apply SmoothWeakGradient.weakGradient_congr (weak_row_two z.val j) _ (EventuallyEq.refl _ _)
    filter_upwards [NonlinearCoulombGeometric.derivativeValueTwo_ae z.val j,
      FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r)) (gradient (ball (0 : Domain) r) z.val)] with x hj hg
    exact hj.trans (congrArg (fun v : CoefficientFiber rank => v j) hg).symm
  have hH := BallCriticalLieNeumann.hessian_mem_of_gradient_mem G.lie (gradientTwo z.val)
    (fun j => hessianRowTwo j z.val) hrows hD
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hq,FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r)) (value (ball (0 : Domain) r) z.val)] with x hx he
    exact he ▸ hx
  · filter_upwards [hD,FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r)) (gradient (ball (0 : Domain) r) z.val)] with x hx he
    intro i
    exact (congrArg (fun v : CoefficientFiber rank => v i) he) ▸ hx i
  · filter_upwards [hH,ae_all_iff.mpr (fun j => FiniteMeasureThree.lower_ae
        (domainMeasure (ball (0 : Domain) r)) (row (ball (0 : Domain) r) j (hessian (ball (0 : Domain) r) z.val))),
      ae_all_iff.mpr (fun j => row_ae (ball (0 : Domain) r) j (hessian (ball (0 : Domain) r) z.val))]
      with x hx hl hrw
    intro j i
    have he := congrArg (fun v : CoefficientFiber rank => v i) ((hl j).trans (hrw j))
    change hessianRowTwo j z.val x i=hessian (ball (0 : Domain) r) z.val x j i at he
    exact he ▸ hx j i

end
end YangMillsUniqueness.Spatial.ThirdNeumannLiePreservation
