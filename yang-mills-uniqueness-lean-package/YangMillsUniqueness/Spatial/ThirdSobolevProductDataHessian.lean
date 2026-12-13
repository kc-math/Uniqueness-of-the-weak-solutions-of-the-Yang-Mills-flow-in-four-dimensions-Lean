import YangMillsUniqueness.Spatial.ThirdSobolevProductData

/-!
# Literal Hessian representatives of the W2,3 multiplication data

The actual Holder product classes retain each ordered matrix product in
the full four-term Hessian formula. Finite Euclidean assembly gives the
same genuine L3 row and tensor classes.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevProductData
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph ThirdSobolevProductDataLp
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance factThreeHessian : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance factSixHessian : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
local instance factInfinityHessian : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance holderTripleSixSixThreeHessian : ENNReal.HolderTriple (6 : ℝ≥0∞) 6 3 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num⟩
local instance finite_ball_hessian (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

theorem hessianEntry_ae (i j : Fin 4) (z w : BallSpace rank c r) :
    hessianEntry (rank := rank) c hr i j z w =ᵐ[domainMeasure (ball c r)] fun x =>
      hessian (ball c r) z x i j*value (ball c r) w x +
        gradient (ball c r) z x i*gradient (ball c r) w x j +
        gradient (ball c r) z x j*gradient (ball c r) w x i +
        value (ball c r) z x*hessian (ball c r) w x i j := by
  let A := mulLp (rank := rank) (domainMeasure (ball c r)) 3 ∞ 3
    (hessianComponent (rank := rank) c i j z) (ThirdSobolevBounded.valueInfinityL c hr w)
  let B := mulLp (rank := rank) (domainMeasure (ball c r)) 6 6 3 (componentSix (rank := rank) c hr i z) (componentSix (rank := rank) c hr j w)
  let C := mulLp (rank := rank) (domainMeasure (ball c r)) 6 6 3 (componentSix (rank := rank) c hr j z) (componentSix (rank := rank) c hr i w)
  let D := mulLp (rank := rank) (domainMeasure (ball c r)) ∞ 3 3
    (ThirdSobolevBounded.valueInfinityL c hr z) (hessianComponent (rank := rank) c i j w)
  filter_upwards [Lp.coeFn_add (A+B+C) D,Lp.coeFn_add (A+B) C,Lp.coeFn_add A B,
    mulLp_ae (rank := rank) (domainMeasure (ball c r)) 3 ∞ 3
      (hessianComponent (rank := rank) c i j z) (ThirdSobolevBounded.valueInfinityL c hr w),
    mulLp_ae (rank := rank) (domainMeasure (ball c r)) 6 6 3 (componentSix (rank := rank) c hr i z) (componentSix (rank := rank) c hr j w),
    mulLp_ae (rank := rank) (domainMeasure (ball c r)) 6 6 3 (componentSix (rank := rank) c hr j z) (componentSix (rank := rank) c hr i w),
    mulLp_ae (rank := rank) (domainMeasure (ball c r)) ∞ 3 3
      (ThirdSobolevBounded.valueInfinityL c hr z) (hessianComponent (rank := rank) c i j w),
    hessianComponent_ae c i j z,hessianComponent_ae c i j w,
    componentSix_ae c hr i z,componentSix_ae c hr j w,componentSix_ae c hr j z,componentSix_ae c hr i w,
    ThirdSobolevBounded.valueInfinityL_ae c hr z,ThirdSobolevBounded.valueInfinityL_ae c hr w]
    with x hs h2 h1 ha hb hc hd hHz hHw hzi hwj hzj hwi hz hw
  change (A+B+C+D : MatrixThree rank c r) x = _
  rw [hs]
  change (A+B+C) x+D x = _
  rw [h2]
  change (A+B) x+C x+D x = _
  rw [h1]
  change A x+B x+C x+D x = _
  have hA : A x = hessian (ball c r) z x i j*value (ball c r) w x :=
    ha.trans (congrArg₂ (· * ·) hHz hw)
  have hB : B x = gradient (ball c r) z x i*gradient (ball c r) w x j :=
    hb.trans (congrArg₂ (· * ·) hzi hwj)
  have hC : C x = gradient (ball c r) z x j*gradient (ball c r) w x i :=
    hc.trans (congrArg₂ (· * ·) hzj hwi)
  have hD : D x = value (ball c r) z x*hessian (ball c r) w x i j :=
    hd.trans (congrArg₂ (· * ·) hz hHw)
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) hA hB) hC) hD

theorem hessianRowProduct_ae (i : Fin 4) (z w : BallSpace rank c r) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ j : Fin 4,
      hessianRowProduct (rank := rank) c hr i z w x j =
        hessian (ball c r) z x i j*value (ball c r) w x +
          gradient (ball c r) z x i*gradient (ball c r) w x j +
          gradient (ball c r) z x j*gradient (ball c r) w x i +
          value (ball c r) z x*hessian (ball c r) w x i j := by
  rw [hessianRowProduct_assemble]
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 3
      (fun j => hessianEntry (rank := rank) c hr i j z w),
    ae_all_iff.mpr (fun j => hessianEntry_ae (rank := rank) c hr i j z w)] with x hs hj
  intro j
  exact (congrArg (fun v : CoefficientFiber rank => v j) hs).trans (hj j)

theorem hessianProduct_ae (z w : BallSpace rank c r) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i j : Fin 4,
      hessianProduct (rank := rank) c hr z w x i j =
        hessian (ball c r) z x i j*value (ball c r) w x +
          gradient (ball c r) z x i*gradient (ball c r) w x j +
          gradient (ball c r) z x j*gradient (ball c r) w x i +
          value (ball c r) z x*hessian (ball c r) w x i j := by
  rw [hessianProduct_assemble]
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 3
      (fun i => hessianRowProduct (rank := rank) c hr i z w),
    ae_all_iff.mpr (fun i => hessianRowProduct_ae (rank := rank) c hr i z w)] with x hs hij
  intro i j
  exact (congrArg (fun v : HilbertCurvature.TensorFiber rank => v i j) hs).trans (hij i j)

theorem row_hessianProduct (i : Fin 4) (z w : BallSpace rank c r) :
    row (ball c r) i (hessianProduct (rank := rank) c hr z w) = hessianRowProduct (rank := rank) c hr i z w := by
  rw [hessianProduct_assemble]
  exact HilbertArrayLp.project_assemble _ _ _ i

end
end YangMillsUniqueness.Spatial.ThirdSobolevProductData
