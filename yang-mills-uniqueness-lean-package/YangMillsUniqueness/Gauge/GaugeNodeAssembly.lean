import YangMillsUniqueness.Gauge.SobolevGroupGauge
import YangMillsUniqueness.Spatial.SmallGaugeBranch

/-!
# Actual weak gauge and curvature assembly into Coulomb nodes

An actual H1 normal Coulomb representative and an identified weak gauge
action construct the literal node equation. Its curvature covariance is
then a conclusion of weak curvature uniqueness for actual H1 physical
coefficients, rather than an additional node-construction premise.
-/

namespace YangMillsUniqueness.Gauge.GaugeNodeAssembly
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace SobolevGroupGauge
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}

def ofNode (P : DiscreteRelativeGenerator.Node G c r) : Data G c r where
  value := P.gauge
  derivative := P.derivative
  weak_gradient := P.weak_gradient

theorem ofNode_gauged (P : DiscreteRelativeGenerator.Node G c r) :
    (ofNode P).gauged P.physical=P.connection.two := SmallGaugeBranch.node_gauged_eq P

private theorem first_order_algebra {K : Type*} [Ring K] (s t d A a : K)
    (hst : s*t=1) (ha : t*d+t*A*s=a) : d=s*a-A*s := by
  rw [← ha]
  calc
    d = (s*t)*d+((s*t)*A)*s-A*s := by rw [hst,one_mul,one_mul,add_sub_cancel_right]
    _ = s*(t*d+t*A*s)-A*s := by noncomm_ring

theorem first_order (W : Data G c r)
    (A a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (he : W.gauged A=a) : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      W.derivative x i=W.value.val x*a x i-A x i*W.value.val x := by
  filter_upwards [W.gauged_ae A,W.orthogonal] with x hg ho
  intro i
  have hi := hg i
  rw [he] at hi
  exact first_order_algebra _ _ _ _ _ ho hi.symm

def node (W : Data G c r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (C : SmallCoulombClosure.Representative (rank := rank) c r)
    (hLie : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, C.four x i ∈ G.lie)
    (he : W.gauged A=C.two) : DiscreteRelativeGenerator.Node G c r where
  gauge := W.value
  physical := A
  connection := C
  weak_equation := SmoothWeakGradient.weakGradient_congr W.weak_gradient (EventuallyEq.refl _ _)
    (by
      filter_upwards [first_order W A C.two he] with x hx
      exact PiLp.ext hx)
  lie := hLie

theorem curvature_eq (hr : 0 < r) (W : Data G c r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (C : SmallCoulombClosure.Representative (rank := rank) c r)
    (he : W.gauged (WeakConnectionSobolev.valueTwo q)=C.two) :
    C.curvature=TensorCurvatureTransfer.conjugate W.value.val
      (WeakConnectionSobolev.curvature c hr q D hw) W.orthogonal := by
  have h := SobolevConnectionGauge.weakCurvature_gauged hr q D hw W.value.val W.derivative W.weak_gradient W.orthogonal
  change WeakExterior.WeakCurvature (ball c r) (W.gauged (WeakConnectionSobolev.valueTwo q)) _ at h
  rw [he] at h
  exact WeakExterior.weakCurvature_unique C.two C.curvature _ (C.weak_curvature hr) h

theorem admits (hr : 0 < r) (W : Data G c r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (C : SmallCoulombClosure.Representative (rank := rank) c r)
    (hLie : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, C.four x i ∈ G.lie)
    (he : W.gauged (WeakConnectionSobolev.valueTwo q)=C.two)
    {ρ : ℝ} (hsmall : ‖C.four‖≤ρ) :
    SmallGaugeBranch.Admits G c r ρ (WeakConnectionSobolev.valueTwo q)
      (WeakConnectionSobolev.curvature c hr q D hw) :=
  ⟨node W _ C hLie he,rfl,hsmall,curvature_eq hr W q D hw C he⟩

end
end YangMillsUniqueness.Gauge.GaugeNodeAssembly
