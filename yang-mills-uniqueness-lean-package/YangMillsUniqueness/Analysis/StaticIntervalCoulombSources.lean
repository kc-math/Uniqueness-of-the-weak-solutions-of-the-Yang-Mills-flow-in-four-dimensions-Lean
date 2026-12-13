import YangMillsUniqueness.Gauge.SmallCoulombSmoothOrbit
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Actual static Coulomb nodes for interval sources with rough smooth images

The initial physical field has genuine H1 data. Each positive-time field
has an actual weak proper-group gauge to a smooth Lie representative.
The supplied continuous curvature is required to be the genuine weak
curvature at every time. The proved uniform gauge theorem therefore
gives admissibility at every interval point, without a static node or
curvature-covariance premise. No geometric Struwe realization is asserted.
-/

namespace YangMillsUniqueness.StaticIntervalCoulombSources
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (G : ClosedMatrixGroup rank) (c : Domain) {r T : ℝ}

def HasSmoothGaugeRepresentative
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) : Prop :=
  ∃ (R : Gauge.SobolevGroupGauge.Data G c r) (B : MatrixConnection rank)
    (hB : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i)),
    (∀ x i, B x i ∈ G.lie) ∧ R.gauged A=Gauge.SmoothConnectionGauge.valueLp c r B hB

variable (hr : 0<r) (hT : 0<T)
variable (A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))))
variable (F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball c r))))
variable (q0 : Values (rank := rank) c r) (D0 : Gradients (rank := rank) c r)
variable (hw0 : ∀ i, WeakGradient (ball c r) (q0 i) (D0 i))
variable (hA0 : A ⟨0,le_rfl,hT.le⟩=WeakConnectionSobolev.valueTwo q0)

include hA0 in
theorem initial_curvature_eq
    (hF0 : WeakExterior.WeakCurvature (ball c r) (A ⟨0,le_rfl,hT.le⟩) (F ⟨0,le_rfl,hT.le⟩)) :
    F ⟨0,le_rfl,hT.le⟩=WeakConnectionSobolev.curvature c hr q0 D0 hw0 := by
  rw [hA0] at hF0
  exact WeakExterior.weakCurvature_unique _ _ _ hF0 (WeakConnectionSobolev.weakCurvature c hr q0 D0 hw0)

include hr D0 hw0 hA0 in
theorem admits_initial
    (hLie0 : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, q0 i x ∈ G.lie)
    (hF0 : WeakExterior.WeakCurvature (ball c r) (A ⟨0,le_rfl,hT.le⟩) (F ⟨0,le_rfl,hT.le⟩))
    (hsmall0 : ‖F ⟨0,le_rfl,hT.le⟩‖<Gauge.UniformSmoothCoulombBall.epsilon rank) :
    SmallGaugeBranch.Admits G c r (Gauge.UniformSmoothCoulombBall.rho rank)
      (A ⟨0,le_rfl,hT.le⟩) (F ⟨0,le_rfl,hT.le⟩) := by
  have hcurv := initial_curvature_eq c hr hT A F q0 D0 hw0 hA0 hF0
  rw [hA0,hcurv]
  exact Gauge.UhlenbeckFourBall.admits G c hr q0 D0 hw0 hLie0 (hcurv ▸ hsmall0)

include hr D0 hw0 hA0 in
theorem admits_all
    (hLie0 : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, q0 i x ∈ G.lie)
    (hweak : ∀ t, WeakExterior.WeakCurvature (ball c r) (A t) (F t))
    (hpositive : ∀ t : Icc (0 : ℝ) T, 0<(t : ℝ) → HasSmoothGaugeRepresentative G c (A t))
    (hsmall : ∀ t, ‖F t‖<Gauge.UniformSmoothCoulombBall.epsilon rank) :
    ∀ t, SmallGaugeBranch.Admits G c r (Gauge.UniformSmoothCoulombBall.rho rank) (A t) (F t) := by
  intro t
  by_cases ht : (t : ℝ)=0
  · have he : t=⟨0,le_rfl,hT.le⟩ := Subtype.ext ht
    subst t
    exact admits_initial G c hr hT A F q0 D0 hw0 hA0 hLie0 (hweak _) (hsmall _)
  · obtain ⟨R,B,hB,hLie,himage⟩ := hpositive t (lt_of_le_of_ne t.property.1 (Ne.symm ht))
    exact Gauge.SmallCoulombSmoothOrbit.admits hr R (A t) (F t) (hweak t) B hB hLie himage (hsmall t)

end
end YangMillsUniqueness.StaticIntervalCoulombSources
