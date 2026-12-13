import YangMillsUniqueness.Spatial.WeakGaugeLimit
import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness

/-!
# The actual variational gauge functional

Gauge values lie almost everywhere in a specified orthogonal matrix
target. For an actual weak derivative D, the residual is D + A S and the
transformed connection is S-transpose times that residual. Orthogonality
proves its exact energy norm and the literal first-order gauge equation.
No Coulomb condition or gauge-fixing regularity is asserted here.
-/

namespace YangMillsUniqueness.Gauge.VariationalGauge

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment GaugeGradientBound
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

abbrev Value (c : Domain) (r : ℝ) (G : Set (MatrixFiber rank)) :=
  {S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) //
    ∀ᵐ x ∂domainMeasure (ball c r), S x ∈ G}

variable {c : Domain} {r : ℝ} {G : Set (MatrixFiber rank)}
    (horth : ∀ g ∈ G, g * MatrixFiber.transpose g = 1)

include horth in
theorem orthogonal (S : Value c r G) :
    ∀ᵐ x ∂domainMeasure (ball c r), S.val x * MatrixFiber.transpose (S.val x) = 1 :=
  S.property.mono (fun _ hx => horth _ hx)

def connectionProduct (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (S : Value c r G) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  rightLp (Lp.aestronglyMeasurable S.val) (orthogonal horth S) A

theorem connectionProduct_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (S : Value c r G) : connectionProduct horth A S =ᵐ[domainMeasure (ball c r)]
      fun x => WithLp.toLp 2 (fun i => A x i * S.val x) := by
  filter_upwards [rightLp_ae (Lp.aestronglyMeasurable S.val) (orthogonal horth S) A] with x hx
  change connectionProduct horth A S x = _ at hx
  rw [hx]
  ext i
  simp only [GaugeForcing.action_apply, MatrixFiber.transpose_one, one_mul, PiLp.toLp_apply]

theorem norm_connectionProduct (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (S : Value c r G) : ‖connectionProduct horth A S‖ = ‖A‖ :=
  norm_rightLp (Lp.aestronglyMeasurable S.val) (orthogonal horth S) A

/-- The fixed-connection product is genuinely continuous in the strong
L2 topology of orthogonal target-valued gauges. -/
theorem continuous_connectionProduct (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    Continuous (connectionProduct horth A) := by
  have hz (S : Value c r G) : leftLp (Lp.aestronglyMeasurable S.val) (orthogonal horth S)
      (0 : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) = 0 := by
    apply norm_eq_zero.mp
    rw [norm_leftLp, norm_zero]
  apply continuous_iff_seqContinuous.mpr
  intro S S₀ hS
  have hv : Tendsto (fun n => (S n).val) atTop (𝓝 S₀.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hS
  have ht := WeakGaugeLimit.tendsto_gradientLp_fixed
    (fun n => orthogonal horth (S n)) (orthogonal horth S₀) A 0 hv
  have he (T : Value c r G) : gradientLp (Lp.aestronglyMeasurable T.val) (orthogonal horth T) A 0 =
      -connectionProduct horth A T := by simp only [gradientLp, hz, connectionProduct, zero_sub]
  simp_rw [he] at ht
  simpa only [Function.comp_def, neg_neg] using ht.neg

def residual (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (S : Value c r G) (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) := D + connectionProduct horth A S

theorem residual_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (S : Value c r G) (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    residual horth A S D =ᵐ[domainMeasure (ball c r)]
      fun x => WithLp.toLp 2 (fun i => D x i + A x i*S.val x) := by
  filter_upwards [Lp.coeFn_add D (connectionProduct horth A S), connectionProduct_ae horth A S]
    with x hx hy
  change (D+connectionProduct horth A S : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) x = _
  rw [hx]
  change D x + connectionProduct horth A S x = _
  rw [hy]
  rfl

theorem gradient_norm_le_residual (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (S : Value c r G) (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ‖D‖ ≤ ‖residual horth A S D‖ + ‖A‖ := by
  have he : D = residual horth A S D - connectionProduct horth A S := by
    simp only [residual, add_sub_cancel_right]
  have h := norm_sub_le (residual horth A S D) (connectionProduct horth A S)
  rw [← he, norm_connectionProduct] at h
  exact h

private theorem transpose_measurable (S : Value c r G) :
    AEStronglyMeasurable (fun x => MatrixFiber.transpose (S.val x)) (domainMeasure (ball c r)) :=
  MatrixFiber.transposeL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable S.val)

def transformed (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (S : Value c r G) (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  leftLp (transpose_measurable S)
    ((orthogonal horth S).mono (fun _ hx => transpose_orthogonal _ hx)) (residual horth A S D)

theorem norm_transformed (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (S : Value c r G) (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ‖transformed horth A S D‖ = ‖residual horth A S D‖ := norm_leftLp _ _ _

theorem transformed_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (S : Value c r G) (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      transformed horth A S D x i = MatrixFiber.transpose (S.val x) * (D x i + A x i*S.val x) := by
  have ht := leftLp_ae (transpose_measurable S)
    ((orthogonal horth S).mono (fun _ hx => transpose_orthogonal _ hx)) (residual horth A S D)
  filter_upwards [ht, residual_ae horth A S D] with x hx hy
  intro i
  change transformed horth A S D x = _ at hx
  rw [hx, hy]
  simp only [GaugeForcing.action_apply, MatrixFiber.transpose_transpose, mul_one, PiLp.toLp_apply]

/-- The literal spatial gauge equation holds for the constructed
transformed connection. When D is the actual weak derivative, so is the
left side of this identity. -/
theorem gauge_equation (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (S : Value c r G) (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      D x i = S.val x * transformed horth A S D x i - A x i*S.val x := by
  filter_upwards [transformed_ae horth A S D, orthogonal horth S] with x hx hS
  intro i
  rw [hx i, ← mul_assoc, hS, one_mul, add_sub_cancel_right]

end
end YangMillsUniqueness.Gauge.VariationalGauge
