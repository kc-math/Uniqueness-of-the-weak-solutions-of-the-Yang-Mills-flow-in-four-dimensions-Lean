import YangMillsUniqueness.Gauge.ChartSobolevGauge
import YangMillsUniqueness.Gauge.OpenGaugeConnectionPreimage

/-! Native L2 inverse affine action on connection deviations. The total
potential identity is derived from proper orthogonality and actual L2
multiplications, with the reference commutator retained. -/
namespace YangMillsUniqueness.Gauge.InverseAffineGaugeNative
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem total_algebra {R : Type*} [Ring R] (S Si D A a : R) (hS : S*Si=1) :
    A+(S*a*Si-(D+A*S-S*A)*Si)=S*(A+a)*Si-D*Si := by
  calc
    _ = S*a*Si-D*Si-A*(S*Si)+S*A*Si+A := by noncomm_ring
    _ = _ := by rw [hS,mul_one];noncomm_ring

variable {rank : ℕ} {U : Set Domain} {G : ClosedMatrixGroup rank}
  (Q : ChartSobolevGauge.OnDomain G U)
local notation "μ" => domainMeasure U
local notation "hQ" => (Q.value.property.mono fun _ hx => G.orthogonal _ hx)
local notation "Qi" => FixedOrthogonalConjugationInverse.inverseValue Q.value.val
local notation "hQi" => FixedOrthogonalConjugationInverse.inverse_orthogonal Q.value.val hQ

/-- The same D+[reference,Q] expression used by the actual global
reference derivative; no equation or derivative-compatibility premise. -/
def covariant (A : Lp (CoefficientFiber rank) 2 μ) : Lp (CoefficientFiber rank) 2 μ :=
  Q.derivative-OrthogonalLpAction.firstOrder (Lp.aestronglyMeasurable Q.value.val) hQ A A

theorem covariant_ae (A : Lp (CoefficientFiber rank) 2 μ) : ∀ᵐ x ∂μ,∀ i : Fin 4,
    covariant Q A x i=Q.derivative x i+A x i*Q.value.val x-Q.value.val x*A x i := by
  filter_upwards [Lp.coeFn_sub Q.derivative
      (OrthogonalLpAction.firstOrder (Lp.aestronglyMeasurable Q.value.val) hQ A A),
    OrthogonalLpAction.firstOrder_ae (Lp.aestronglyMeasurable Q.value.val) hQ A A] with x hs hf
  intro i
  change covariant Q A x=_ at hs
  rw [hs]
  change Q.derivative x i-
    OrthogonalLpAction.firstOrder (Lp.aestronglyMeasurable Q.value.val) hQ A A x i = _
  rw [hf i]
  abel

/-- A native deviation action with a genuine supplied L2 covariant
derivative C; its later specialization uses the constructed global C. -/
def value (C a : Lp (CoefficientFiber rank) 2 μ) : Lp (CoefficientFiber rank) 2 μ :=
  FixedOrthogonalConjugationInverse.coefficient Q.value.val hQ a-
    OrthogonalLpAction.right (Lp.aestronglyMeasurable Qi) hQi C

theorem value_ae (C a : Lp (CoefficientFiber rank) 2 μ) : ∀ᵐ x ∂μ,∀ i : Fin 4,
    value Q C a x i=Q.value.val x*a x i*MatrixFiber.transpose (Q.value.val x)-C x i*MatrixFiber.transpose (Q.value.val x) := by
  filter_upwards [Lp.coeFn_sub (FixedOrthogonalConjugationInverse.coefficient Q.value.val hQ a)
      (OrthogonalLpAction.right (Lp.aestronglyMeasurable Qi) hQi C),
    FixedOrthogonalConjugation.coefficient_ae (FixedOrthogonalConjugationInverse.inverseValue Q.value.val)
      (FixedOrthogonalConjugationInverse.inverse_orthogonal Q.value.val hQ) a,
    FixedOrthogonalConjugationInverse.inverseValue_ae Q.value.val,
    OrthogonalLpAction.right_ae (Lp.aestronglyMeasurable Qi) hQi C] with x hs hc ht hr
  intro i
  change value Q C a x=_ at hs
  rw [hs]
  change FixedOrthogonalConjugationInverse.coefficient Q.value.val hQ a x i-
    OrthogonalLpAction.right (Lp.aestronglyMeasurable Qi) hQi C x i = _
  change FixedOrthogonalConjugationInverse.coefficient Q.value.val hQ a x=_ at hc
  rw [hc,GaugeForcing.action_apply,hr i,ht,MatrixFiber.transpose_transpose]

theorem norm_value_le (C a : Lp (CoefficientFiber rank) 2 μ) : ‖value Q C a‖≤‖a‖+‖C‖ := by
  apply (norm_sub_le _ _).trans_eq
  change ‖FixedOrthogonalConjugation.coefficient (FixedOrthogonalConjugationInverse.inverseValue Q.value.val)
    (FixedOrthogonalConjugationInverse.inverse_orthogonal Q.value.val hQ) a‖+
    ‖OrthogonalLpAction.right (Lp.aestronglyMeasurable Qi) hQi C‖=_
  rw [FixedOrthogonalConjugation.norm_coefficient,OrthogonalLpAction.norm_right]

/-- Adding the SAME reference converts the derived deviation action
exactly into the existing actual inverse affine connection action. -/
theorem total_potential (A a : Lp (CoefficientFiber rank) 2 μ) :
    A+value Q (covariant Q A) a=OpenGaugeConnectionPreimage.connection Q.value.val Q.derivative hQ (A+a) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add A (value Q (covariant Q A) a),value_ae Q (covariant Q A) a,
    covariant_ae Q A,OpenGaugeConnectionPreimage.connection_ae Q.value.val Q.derivative hQ (A+a),
    Lp.coeFn_add A a,Q.value.property] with x hs hv hc ht ha hgroup
  apply PiLp.ext
  intro i
  rw [hs]
  change A x i+value Q (covariant Q A) a x i=_
  rw [hv i,hc i,ht i,ha]
  exact total_algebra (Q.value.val x) (MatrixFiber.transpose (Q.value.val x)) (Q.derivative x i)
    (A x i) (a x i) (G.orthogonal _ hgroup)

end
end YangMillsUniqueness.Gauge.InverseAffineGaugeNative
