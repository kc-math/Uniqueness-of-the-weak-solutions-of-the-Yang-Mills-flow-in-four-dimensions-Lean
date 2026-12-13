import YangMillsUniqueness.Analysis.SmallCoulombContinuity
import YangMillsUniqueness.Spatial.WeakConnectionSobolev
import YangMillsUniqueness.Analysis.FiniteMeasureLp

/-!
# Actual normal Coulomb Sobolev representatives

The fields carry their distributional derivatives, critical L4 class and
complete weak normal boundary condition. No curvature or regularity law
is postulated for a limit: these data describe each actual connection.
-/

namespace YangMillsUniqueness.Spatial.SmallCoulombClosure

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature CoulombBallSobolev
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

structure Representative (c : Domain) (r : ℝ) where
  values : Values (rank := rank) c r
  gradient : Gradients (rank := rank) c r
  four : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))
  weak_gradient : ∀ i, WeakGradient (ball c r) (values i) (gradient i)
  four_ae : four =ᵐ[domainMeasure (ball c r)] coefficientField values
  coulomb : WeakNormalCoulomb (ball c r) (coefficientField values)

namespace Representative
variable {c : Domain} {r : ℝ}

def two (A : Representative (rank := rank) c r) := valueTwo A.values

def tensor (A : Representative (rank := rank) c r) := gradientTensor A.gradient

def curvature (A : Representative (rank := rank) c r) := HilbertCurvature.curvature A.four A.gradient

def graph (A : Representative (rank := rank) c r) := SmallCoulombContinuity.graphState A.values A.gradient

theorem two_ae (A : Representative (rank := rank) c r) :
    A.two =ᵐ[domainMeasure (ball c r)] coefficientField A.values := valueTwo_ae A.values

theorem fourToTwo (A : Representative (rank := rank) c r) :
    FiniteMeasureLp.fourToTwo (domainMeasure (ball c r)) A.four = A.two :=
  Lp.ext ((FiniteMeasureLp.fourToTwo_ae _ A.four).trans (A.four_ae.trans A.two_ae.symm))

theorem weak_curvature (hr : 0 < r) (A : Representative (rank := rank) c r) :
    WeakExterior.WeakCurvature (ball c r) A.two A.curvature := by
  have he : WeakConnectionSobolev.valueFour c hr A.values A.gradient A.weak_gradient = A.four :=
    Lp.ext ((WeakConnectionSobolev.valueFour_ae c hr A.values A.gradient A.weak_gradient).trans A.four_ae.symm)
  have h := WeakConnectionSobolev.weakCurvature c hr A.values A.gradient A.weak_gradient
  change WeakExterior.WeakCurvature (ball c r) A.two
    (HilbertCurvature.curvature (WeakConnectionSobolev.valueFour c hr A.values A.gradient A.weak_gradient)
      A.gradient) at h
  simpa only [he, curvature] using h

theorem difference_bounds (hr : 0 < r) (A B : Representative (rank := rank) c r)
    (hsmall : 4*criticalConstant*(‖A.four‖+‖B.four‖) ≤ 1) :
    ‖A.tensor-B.tensor‖ ≤ 2*‖A.curvature-B.curvature‖ ∧
    ‖A.two-B.two‖ ≤ 16*r*‖A.curvature-B.curvature‖ ∧
    ‖A.four-B.four‖ ≤ 2*criticalConstant*‖A.curvature-B.curvature‖ :=
  SmallCoulombBall.difference_bounds c hr A.values B.values A.gradient B.gradient
    A.weak_gradient B.weak_gradient A.coulomb B.coulomb A.four B.four A.four_ae B.four_ae hsmall

theorem tendsto_of_curvature {ι : Type*} {l : Filter ι}
    (hr : 0 < r) (A : ι → Representative (rank := rank) c r)
    (A₀ : Representative (rank := rank) c r)
    (hsmall : ∀ᶠ t in l, 4*criticalConstant*(‖(A t).four‖+‖A₀.four‖) ≤ 1)
    (hF : Tendsto (fun t => (A t).curvature) l (𝓝 A₀.curvature)) :
    Tendsto (fun t => (A t).two) l (𝓝 A₀.two) ∧
    Tendsto (fun t => (A t).tensor) l (𝓝 A₀.tensor) ∧
    Tendsto (fun t => (A t).four) l (𝓝 A₀.four) ∧
    Tendsto (fun t => (A t).graph) l (𝓝 A₀.graph) :=
  SmallCoulombContinuity.tendsto_of_curvature_tendsto c hr
    (fun t => (A t).values) (fun t => (A t).gradient) A₀.values A₀.gradient
    (fun t => (A t).weak_gradient) A₀.weak_gradient (fun t => (A t).coulomb) A₀.coulomb
    (fun t => (A t).four) A₀.four (fun t => (A t).four_ae) A₀.four_ae hsmall hF

end Representative
end
end YangMillsUniqueness.Spatial.SmallCoulombClosure
