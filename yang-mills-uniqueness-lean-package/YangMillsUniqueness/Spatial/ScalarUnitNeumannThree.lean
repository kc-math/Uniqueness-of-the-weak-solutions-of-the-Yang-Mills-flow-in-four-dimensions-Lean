import YangMillsUniqueness.Spatial.KelvinBallHessianThree
import YangMillsUniqueness.Spatial.KelvinBallSourceEstimate
import YangMillsUniqueness.Spatial.ScalarNeumannLowerOrder

/-!
# A genuine uniform scalar L3 Neumann Hessian estimate on the unit ball

The actual compact Kelvin extension, weak Laplacian identity, normalized
mollifications and Fatou give Hessian control by the genuine glued
source. Its proved quantitative source estimate and the same constructed
L2 Neumann inverse control all lower-order terms by the actual L3
Laplacian. The resulting finite constant is independent of the smooth
potential, with no elliptic or extension estimate supplied as a premise.
-/

namespace YangMillsUniqueness.Spatial.ScalarUnitNeumannThree
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment NewtonFundamentalSolutionDistribution
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

def sourceConstant : ℝ := NewtonCompactHessianThree.constant*KelvinBallSourceEstimate.constant
def constant : ℝ := sourceConstant*(1+ScalarNeumannLowerOrder.gradientConstant+ScalarNeumannLowerOrder.valueConstant)

theorem sourceConstant_nonneg : 0 ≤ sourceConstant :=
  mul_nonneg NewtonCompactHessianThree.constant_nonneg KelvinBallSourceEstimate.constant_pos.le

theorem constant_nonneg : 0 ≤ constant := mul_nonneg sourceConstant_nonneg (by
  linarith [ScalarNeumannLowerOrder.gradientConstant_nonneg,ScalarNeumannLowerOrder.valueConstant_nonneg])

theorem hessian_eLpNorm_le_lower_order (u : Domain → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hν : ∀ x, ‖x‖=1 → fderiv ℝ u x x=0) :
    eLpNorm (NewtonCompactHessianThree.hessian u) 3 (domainMeasure (ball (0 : Domain) 1)) ≤
      ENNReal.ofReal sourceConstant*
        (eLpNorm (laplacian u) 3 (domainMeasure (ball (0 : Domain) 1))+
          eLpNorm (fderiv ℝ u) 3 (domainMeasure (ball (0 : Domain) 1))+
            eLpNorm u 3 (domainMeasure (ball (0 : Domain) 1))) := by
  calc
    _ ≤ ENNReal.ofReal NewtonCompactHessianThree.constant*
        eLpNorm (KelvinBallSourceEstimate.source u) 3 volume :=
      KelvinBallHessianThree.hessian_eLpNorm_le_source hu hν (KelvinBallSourceEstimate.source_memLp hu)
    _ ≤ ENNReal.ofReal NewtonCompactHessianThree.constant*
        (ENNReal.ofReal KelvinBallSourceEstimate.constant*
          (eLpNorm (laplacian u) 3 (domainMeasure (ball (0 : Domain) 1))+
            eLpNorm (fderiv ℝ u) 3 (domainMeasure (ball (0 : Domain) 1))+
              eLpNorm u 3 (domainMeasure (ball (0 : Domain) 1)))) :=
      mul_le_mul_right (KelvinBallSourceEstimate.source_eLpNorm_le hu) _
    _ = _ := by
      rw [← mul_assoc,← ENNReal.ofReal_mul NewtonCompactHessianThree.constant_nonneg]
      rfl

/-- Uniform full Hessian control for actual smooth normalized Neumann potentials. -/
theorem hessian_eLpNorm_le (u : Domain → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hν : ∀ x, ‖x‖=1 → fderiv ℝ u x x=0)
    (hm : (∫ x in ball (0 : Domain) 1, u x)=0) :
    eLpNorm (NewtonCompactHessianThree.hessian u) 3 (domainMeasure (ball (0 : Domain) 1)) ≤
      ENNReal.ofReal constant*eLpNorm (laplacian u) 3 (domainMeasure (ball (0 : Domain) 1)) := by
  have hnormal := ScalarNeumannGluing.normalZero_of_radial u hν
  have hD := ScalarNeumannLowerOrder.fderiv_eLpNorm_le u hu hnormal hm
  have hU := ScalarNeumannLowerOrder.value_eLpNorm_le u hu hnormal hm
  calc
    _ ≤ ENNReal.ofReal sourceConstant*
        (eLpNorm (laplacian u) 3 (domainMeasure (ball (0 : Domain) 1))+
          eLpNorm (fderiv ℝ u) 3 (domainMeasure (ball (0 : Domain) 1))+
            eLpNorm u 3 (domainMeasure (ball (0 : Domain) 1))) := hessian_eLpNorm_le_lower_order u hu hν
    _ ≤ ENNReal.ofReal sourceConstant*
        (eLpNorm (laplacian u) 3 (domainMeasure (ball (0 : Domain) 1))+
          ENNReal.ofReal ScalarNeumannLowerOrder.gradientConstant*
            eLpNorm (laplacian u) 3 (domainMeasure (ball (0 : Domain) 1))+
          ENNReal.ofReal ScalarNeumannLowerOrder.valueConstant*
            eLpNorm (laplacian u) 3 (domainMeasure (ball (0 : Domain) 1))) :=
      mul_le_mul_right (add_le_add (add_le_add_right hD _) hU) _
    _ = _ := by
      rw [constant,ENNReal.ofReal_mul sourceConstant_nonneg,
        ENNReal.ofReal_add (by linarith [ScalarNeumannLowerOrder.gradientConstant_nonneg])
          ScalarNeumannLowerOrder.valueConstant_nonneg,
        ENNReal.ofReal_add zero_le_one ScalarNeumannLowerOrder.gradientConstant_nonneg,
        ENNReal.ofReal_one,mul_assoc]
      congr 1
      rw [add_mul,add_mul,one_mul]

end
end YangMillsUniqueness.Spatial.ScalarUnitNeumannThree
