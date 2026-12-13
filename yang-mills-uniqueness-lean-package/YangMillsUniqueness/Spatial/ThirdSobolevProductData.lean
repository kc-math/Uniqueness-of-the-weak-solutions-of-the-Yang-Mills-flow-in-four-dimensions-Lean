import YangMillsUniqueness.Spatial.ThirdSobolevProductDataLp

/-!
# Actual bounded bilinear multiplication data on the W2,3 graph

These are genuine L3 value, gradient and Hessian classes with the literal
matrix Leibniz formulas. Weak derivative identities are proved separately.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevProductData
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph ThirdSobolevProductDataLp
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance : ENNReal.HolderTriple (6 : ℝ≥0∞) 6 3 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

abbrev BallSpace (rank : ℕ) (c : Domain) (r : ℝ) := ThirdSobolevGraph.Space (rank := rank) (ball c r)
abbrev MatrixThree (rank : ℕ) (c : Domain) (r : ℝ) := Lp (MatrixFiber rank) 3 (domainMeasure (ball c r))

def componentThree (i : Fin 4) : BallSpace rank c r →L[ℝ] MatrixThree rank c r :=
  (component (ball c r) i).comp (gradient (ball c r))

def hessianComponent (i j : Fin 4) : BallSpace rank c r →L[ℝ] MatrixThree rank c r :=
  (component (ball c r) j).comp ((row (ball c r) i).comp (hessian (ball c r)))

def componentSix (i : Fin 4) : BallSpace rank c r →L[ℝ]
    Lp (MatrixFiber rank) 6 (domainMeasure (ball c r)) :=
  (lowerSix (domainMeasure (ball c r))).comp (ThirdSobolevDrift.componentL c hr i)

theorem componentThree_ae (i : Fin 4) (z : BallSpace rank c r) :
    componentThree (rank := rank) (r := r) c i z =ᵐ[domainMeasure (ball c r)] fun x => gradient (ball c r) z x i :=
  component_ae (ball c r) i (gradient (ball c r) z)

theorem componentSix_ae (i : Fin 4) (z : BallSpace rank c r) :
    componentSix (rank := rank) (r := r) c hr i z =ᵐ[domainMeasure (ball c r)] fun x => gradient (ball c r) z x i :=
  (lowerSix_ae _ _).trans (ThirdSobolevDrift.componentTwelve_gradient_ae c hr i z)

theorem hessianComponent_ae (i j : Fin 4) (z : BallSpace rank c r) :
    hessianComponent (rank := rank) (r := r) c i j z =ᵐ[domainMeasure (ball c r)] fun x => hessian (ball c r) z x i j := by
  filter_upwards [component_ae (ball c r) j (row (ball c r) i (hessian (ball c r) z)),
    row_ae (ball c r) i (hessian (ball c r) z)] with x hc hH
  exact hc.trans (congrArg (fun v : CoefficientFiber rank => v j) hH)

def valueProduct : BallSpace rank c r →L[ℝ] BallSpace rank c r →L[ℝ] MatrixThree rank c r :=
  (mulLp (rank := rank) (domainMeasure (ball c r)) ∞ 3 3).bilinearComp
    (ThirdSobolevBounded.valueInfinityL (rank := rank) c hr) (value (ball c r))

def gradientComponent (i : Fin 4) :
    BallSpace rank c r →L[ℝ] BallSpace rank c r →L[ℝ] MatrixThree rank c r :=
  (mulLp (rank := rank) (domainMeasure (ball c r)) 3 ∞ 3).bilinearComp
    (componentThree (rank := rank) (r := r) c i) (ThirdSobolevBounded.valueInfinityL (rank := rank) c hr) +
  (mulLp (rank := rank) (domainMeasure (ball c r)) ∞ 3 3).bilinearComp
    (ThirdSobolevBounded.valueInfinityL (rank := rank) c hr) (componentThree (rank := rank) (r := r) c i)

def hessianEntry (i j : Fin 4) :
    BallSpace rank c r →L[ℝ] BallSpace rank c r →L[ℝ] MatrixThree rank c r :=
  (mulLp (rank := rank) (domainMeasure (ball c r)) 3 ∞ 3).bilinearComp
    (hessianComponent (rank := rank) (r := r) c i j) (ThirdSobolevBounded.valueInfinityL (rank := rank) c hr) +
  (mulLp (rank := rank) (domainMeasure (ball c r)) 6 6 3).bilinearComp (componentSix (rank := rank) (r := r) c hr i) (componentSix (rank := rank) (r := r) c hr j) +
  (mulLp (rank := rank) (domainMeasure (ball c r)) 6 6 3).bilinearComp (componentSix (rank := rank) (r := r) c hr j) (componentSix (rank := rank) (r := r) c hr i) +
  (mulLp (rank := rank) (domainMeasure (ball c r)) ∞ 3 3).bilinearComp
    (ThirdSobolevBounded.valueInfinityL (rank := rank) c hr) (hessianComponent (rank := rank) (r := r) c i j)

private def postBilinear {Z V W : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : Z →L[ℝ] Z →L[ℝ] V) (S : V →L[ℝ] W) : Z →L[ℝ] Z →L[ℝ] W :=
  (ContinuousLinearMap.compL ℝ Z V W S).comp B

def gradientProduct : BallSpace rank c r →L[ℝ] BallSpace rank c r →L[ℝ]
    Lp (CoefficientFiber rank) 3 (domainMeasure (ball c r)) :=
  ∑ i : Fin 4, postBilinear (gradientComponent (rank := rank) (r := r) c hr i)
    ((HilbertArrayLp.single (V := MatrixFiber rank) i).compLpL 3 (domainMeasure (ball c r)))

def hessianRowProduct (i : Fin 4) : BallSpace rank c r →L[ℝ] BallSpace rank c r →L[ℝ]
    Lp (CoefficientFiber rank) 3 (domainMeasure (ball c r)) :=
  ∑ j : Fin 4, postBilinear (hessianEntry (rank := rank) (r := r) c hr i j)
    ((HilbertArrayLp.single (V := MatrixFiber rank) j).compLpL 3 (domainMeasure (ball c r)))

def hessianProduct : BallSpace rank c r →L[ℝ] BallSpace rank c r →L[ℝ]
    Lp (HilbertCurvature.TensorFiber rank) 3 (domainMeasure (ball c r)) :=
  ∑ i : Fin 4, postBilinear (hessianRowProduct (rank := rank) (r := r) c hr i)
    ((HilbertArrayLp.single (V := CoefficientFiber rank) i).compLpL 3 (domainMeasure (ball c r)))

theorem gradientProduct_assemble (z w : BallSpace rank c r) :
    gradientProduct (rank := rank) (r := r) c hr z w = HilbertArrayLp.assemble (domainMeasure (ball c r)) 3
      (fun i => gradientComponent (rank := rank) (r := r) c hr i z w) := by
  rw [HilbertArrayLp.assemble_eq_sum]
  simp only [gradientProduct,sum_apply,ContinuousLinearMap.comp_apply,postBilinear,
    ContinuousLinearMap.compL_apply]

theorem hessianRowProduct_assemble (i : Fin 4) (z w : BallSpace rank c r) :
    hessianRowProduct (rank := rank) (r := r) c hr i z w = HilbertArrayLp.assemble (domainMeasure (ball c r)) 3
      (fun j => hessianEntry (rank := rank) (r := r) c hr i j z w) := by
  rw [HilbertArrayLp.assemble_eq_sum]
  simp only [hessianRowProduct,sum_apply,ContinuousLinearMap.comp_apply,postBilinear,
    ContinuousLinearMap.compL_apply]

theorem hessianProduct_assemble (z w : BallSpace rank c r) :
    hessianProduct (rank := rank) (r := r) c hr z w = HilbertArrayLp.assemble (domainMeasure (ball c r)) 3
      (fun i => hessianRowProduct (rank := rank) (r := r) c hr i z w) := by
  rw [HilbertArrayLp.assemble_eq_sum]
  simp only [hessianProduct,sum_apply,ContinuousLinearMap.comp_apply,postBilinear,
    ContinuousLinearMap.compL_apply]

theorem valueProduct_ae (z w : BallSpace rank c r) :
    valueProduct (rank := rank) (r := r) c hr z w =ᵐ[domainMeasure (ball c r)]
      fun x => value (ball c r) z x*value (ball c r) w x := by
  filter_upwards [mulLp_ae (domainMeasure (ball c r)) ∞ 3 3
      (ThirdSobolevBounded.valueInfinityL (rank := rank) c hr z) (value (ball c r) w),
    ThirdSobolevBounded.valueInfinityL_ae c hr z] with x hp hq
  exact hp.trans (congrArg (fun v : MatrixFiber rank => v*value (ball c r) w x) hq)

theorem gradientComponent_ae (i : Fin 4) (z w : BallSpace rank c r) :
    gradientComponent (rank := rank) (r := r) c hr i z w =ᵐ[domainMeasure (ball c r)] fun x =>
      gradient (ball c r) z x i*value (ball c r) w x + value (ball c r) z x*gradient (ball c r) w x i := by
  filter_upwards [Lp.coeFn_add
      (mulLp (rank := rank) (domainMeasure (ball c r)) 3 ∞ 3 (componentThree (rank := rank) (r := r) c i z) (ThirdSobolevBounded.valueInfinityL (rank := rank) c hr w))
      (mulLp (rank := rank) (domainMeasure (ball c r)) ∞ 3 3 (ThirdSobolevBounded.valueInfinityL (rank := rank) c hr z) (componentThree (rank := rank) (r := r) c i w)),
    mulLp_ae (domainMeasure (ball c r)) 3 ∞ 3 (componentThree (rank := rank) (r := r) c i z) (ThirdSobolevBounded.valueInfinityL (rank := rank) c hr w),
    mulLp_ae (domainMeasure (ball c r)) ∞ 3 3 (ThirdSobolevBounded.valueInfinityL (rank := rank) c hr z) (componentThree (rank := rank) (r := r) c i w),
    componentThree_ae c i z,componentThree_ae c i w,
    ThirdSobolevBounded.valueInfinityL_ae c hr z,ThirdSobolevBounded.valueInfinityL_ae c hr w]
      with x hs hl hright hDz hDw hz hw
  change ((mulLp _ 3 ∞ 3 _ _)+(mulLp _ ∞ 3 3 _ _) : MatrixThree rank c r) x = _
  exact hs.trans (by
    simp only [Pi.add_apply]
    rw [hl,hright,hDz,hDw,hz,hw])

theorem gradientProduct_ae (z w : BallSpace rank c r) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
      gradientProduct (rank := rank) (r := r) c hr z w x i =
        gradient (ball c r) z x i*value (ball c r) w x + value (ball c r) z x*gradient (ball c r) w x i := by
  rw [gradientProduct_assemble]
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 3 (fun i => gradientComponent (rank := rank) (r := r) c hr i z w),
    ae_all_iff.mpr (fun i => gradientComponent_ae c hr i z w)] with x hs hi
  intro i
  exact (congrArg (fun v : CoefficientFiber rank => v i) hs).trans (hi i)

end
end YangMillsUniqueness.Spatial.ThirdSobolevProductData
