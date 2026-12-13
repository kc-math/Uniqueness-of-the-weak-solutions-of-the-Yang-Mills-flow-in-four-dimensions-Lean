import YangMillsUniqueness.Spatial.ThirdSobolevH1Multiplier
import YangMillsUniqueness.Spatial.ThirdSobolevProductData
import YangMillsUniqueness.Spatial.WeakConnectionSobolev

/-!
# Actual H1 connection action by strong matrix fields

Each coefficient and each first derivative of the same W2,3 field is a
genuine full H1 test. The proved Sobolev multipliers construct the actual
H1 coefficients T q_i S + T D_i S and all their weak first derivatives.
The existing critical Sobolev map supplies the same coefficient in L4.
-/

namespace YangMillsUniqueness.Spatial.H1StrongGaugeAction
noncomputable section
open MeasureTheory Geometry Set Metric Filter WithLp
open WeakCoulombAlignment WeakNormalBallTrace ThirdSobolevGraph
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

abbrev Strong (rank : ℕ) (c : Domain) (r : ℝ) := ThirdSobolevGraph.Space (rank := rank) (ball c r)

def derivativeTest (z : Strong rank c r) (i : Fin 4) : SobolevTraceLinear.Space rank c r :=
  ⟨toLp 2 (FiniteMeasureThree.lower (domainMeasure (ball c r)) (ThirdSobolevProductData.componentThree c i z),
      FiniteMeasureThree.lower (domainMeasure (ball c r)) (row (ball c r) i (hessian (ball c r) z))),
    (WeakSobolevClosed.mem_weakGraph_iff _ _).mpr (by
      apply SmoothWeakGradient.weakGradient_congr (ThirdSobolevGraph.weak_hessian (ball c r) z i)
      · exact ((FiniteMeasureThree.lower_ae _ _).trans (ThirdSobolevProductData.componentThree_ae c i z)).symm
      · exact (FiniteMeasureThree.lower_ae _ _).symm)⟩

theorem derivativeTest_value_ae (z : Strong rank c r) (i : Fin 4) :
    SobolevTraceLinear.graphValue (derivativeTest c z i) =ᵐ[domainMeasure (ball c r)]
      fun x => ThirdSobolevGraph.gradient (ball c r) z x i :=
  (FiniteMeasureThree.lower_ae _ _).trans (ThirdSobolevProductData.componentThree_ae c i z)

theorem derivativeTest_gradient_ae (z : Strong rank c r) (i : Fin 4) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ j : Fin 4,
      SobolevTraceLinear.graphGradient (derivativeTest c z i) x j = hessian (ball c r) z x i j := by
  filter_upwards [FiniteMeasureThree.lower_ae (domainMeasure (ball c r)) (row (ball c r) i (hessian (ball c r) z)),
    row_ae (ball c r) i (hessian (ball c r) z)] with x hl hr
  intro j
  exact congrArg (fun v : CoefficientFiber rank => v j) (hl.trans hr)

def componentTest (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) (i : Fin 4) : SobolevTraceLinear.Space rank c r :=
  ⟨toLp 2 (q i,D i),(WeakSobolevClosed.mem_weakGraph_iff _ _).mpr (hw i)⟩

def actionTest (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) (T S : Strong rank c r) (i : Fin 4) :
    SobolevTraceLinear.Space rank c r :=
  ThirdSobolevH1Multiplier.rightProduct c hr
      (ThirdSobolevH1Multiplier.leftProduct c hr T (componentTest c q D hw i)) S +
    ThirdSobolevH1Multiplier.leftProduct c hr T (derivativeTest c S i)

def values (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) (T S : Strong rank c r) : Values (rank := rank) c r :=
  fun i => SobolevTraceLinear.graphValue (actionTest c hr q D hw T S i)

def gradient (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) (T S : Strong rank c r) : Gradients (rank := rank) c r :=
  fun i => SobolevTraceLinear.graphGradient (actionTest c hr q D hw T S i)

theorem weak_gradient (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) (T S : Strong rank c r) (i : Fin 4) :
    WeakGradient (ball c r) (values c hr q D hw T S i) (gradient c hr q D hw T S i) :=
  SobolevTraceLinear.weak_gradient _

theorem values_ae (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) (T S : Strong rank c r) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
      values c hr q D hw T S i x =
        value (ball c r) T x*q i x*value (ball c r) S x +
          value (ball c r) T x*ThirdSobolevGraph.gradient (ball c r) S x i := by
  apply ae_all_iff.mpr
  intro i
  let W := componentTest c q D hw i
  let L := ThirdSobolevH1Multiplier.leftProduct c hr T W
  let R := ThirdSobolevH1Multiplier.rightProduct c hr L S
  let K := ThirdSobolevH1Multiplier.leftProduct c hr T (derivativeTest c S i)
  filter_upwards [Lp.coeFn_add (SobolevTraceLinear.graphValue R) (SobolevTraceLinear.graphValue K),
    ThirdSobolevH1Multiplier.rightValue_ae c hr L S,
    ThirdSobolevH1Multiplier.leftValue_ae c hr T W,
    ThirdSobolevH1Multiplier.leftValue_ae c hr T (derivativeTest c S i),derivativeTest_value_ae c S i]
      with x ha hR hL hK hDS
  change SobolevTraceLinear.graphValue R x = SobolevTraceLinear.graphValue L x*value (ball c r) S x at hR
  change SobolevTraceLinear.graphValue L x = value (ball c r) T x*q i x at hL
  change SobolevTraceLinear.graphValue K x =
    value (ball c r) T x*SobolevTraceLinear.graphValue (derivativeTest c S i) x at hK
  change (SobolevTraceLinear.graphValue R+SobolevTraceLinear.graphValue K) x = _
  exact ha.trans (congrArg₂ (· + ·) (hR.trans (congrArg (· * value (ball c r) S x) hL))
    (hK.trans (congrArg (value (ball c r) T x * ·) hDS)))

theorem gradient_ae (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) (T S : Strong rank c r) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i j : Fin 4,
      gradient c hr q D hw T S i x j =
        ((ThirdSobolevGraph.gradient (ball c r) T x j*q i x+value (ball c r) T x*D i x j)*value (ball c r) S x+
          (value (ball c r) T x*q i x)*ThirdSobolevGraph.gradient (ball c r) S x j)+
        (ThirdSobolevGraph.gradient (ball c r) T x j*ThirdSobolevGraph.gradient (ball c r) S x i+
          value (ball c r) T x*hessian (ball c r) S x i j) := by
  apply ae_all_iff.mpr
  intro i
  let W := componentTest c q D hw i
  let L := ThirdSobolevH1Multiplier.leftProduct c hr T W
  let R := ThirdSobolevH1Multiplier.rightProduct c hr L S
  let K := ThirdSobolevH1Multiplier.leftProduct c hr T (derivativeTest c S i)
  filter_upwards [Lp.coeFn_add (SobolevTraceLinear.graphGradient R) (SobolevTraceLinear.graphGradient K),
    ThirdSobolevH1Multiplier.rightGradient_ae c hr L S,
    ThirdSobolevH1Multiplier.leftGradient_ae c hr T W,
    ThirdSobolevH1Multiplier.leftValue_ae c hr T W,
    ThirdSobolevH1Multiplier.leftGradient_ae c hr T (derivativeTest c S i),
    derivativeTest_value_ae c S i,derivativeTest_gradient_ae c S i] with x ha hR hL hLv hK hDS hHS
  intro j
  have hRj := congrArg (fun v : CoefficientFiber rank => v j) hR
  have hLj := congrArg (fun v : CoefficientFiber rank => v j) hL
  have hKj := congrArg (fun v : CoefficientFiber rank => v j) hK
  change SobolevTraceLinear.graphGradient R x j =
    SobolevTraceLinear.graphGradient L x j*value (ball c r) S x+
      SobolevTraceLinear.graphValue L x*ThirdSobolevGraph.gradient (ball c r) S x j at hRj
  change SobolevTraceLinear.graphGradient L x j =
    ThirdSobolevGraph.gradient (ball c r) T x j*q i x+value (ball c r) T x*D i x j at hLj
  change SobolevTraceLinear.graphValue L x = value (ball c r) T x*q i x at hLv
  change SobolevTraceLinear.graphGradient K x j =
    ThirdSobolevGraph.gradient (ball c r) T x j*SobolevTraceLinear.graphValue (derivativeTest c S i) x+
      value (ball c r) T x*SobolevTraceLinear.graphGradient (derivativeTest c S i) x j at hKj
  change (SobolevTraceLinear.graphGradient R+SobolevTraceLinear.graphGradient K) x j = _
  exact (congrArg (fun v : CoefficientFiber rank => v j) ha).trans
    (congrArg₂ (· + ·)
      (hRj.trans (congrArg₂ (· + ·) (congrArg (· * value (ball c r) S x) hLj)
        (congrArg (· * ThirdSobolevGraph.gradient (ball c r) S x j) hLv)))
      (hKj.trans (congrArg₂ (· + ·)
        (congrArg (ThirdSobolevGraph.gradient (ball c r) T x j * ·) hDS)
        (congrArg (value (ball c r) T x * ·) (hHS j)))))

def four (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) (T S : Strong rank c r) :
    Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)) :=
  WeakConnectionSobolev.valueFour c hr (values c hr q D hw T S) (gradient c hr q D hw T S)
    (weak_gradient c hr q D hw T S)

theorem four_ae (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) (T S : Strong rank c r) :
    four c hr q D hw T S =ᵐ[domainMeasure (ball c r)] coefficientField (values c hr q D hw T S) :=
  WeakConnectionSobolev.valueFour_ae c hr _ _ _

theorem four_formula_ae (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) (T S : Strong rank c r) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
      four c hr q D hw T S x i = value (ball c r) T x*q i x*value (ball c r) S x +
        value (ball c r) T x*ThirdSobolevGraph.gradient (ball c r) S x i := by
  filter_upwards [four_ae c hr q D hw T S,values_ae c hr q D hw T S] with x hf hv
  intro i
  exact (congrArg (fun v : CoefficientFiber rank => v i) hf).trans (hv i)

end
end YangMillsUniqueness.Spatial.H1StrongGaugeAction
