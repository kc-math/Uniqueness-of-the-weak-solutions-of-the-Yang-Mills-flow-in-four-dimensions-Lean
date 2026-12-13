import YangMillsUniqueness.Spatial.GaugeGradientBound
import YangMillsUniqueness.Spatial.WeakSobolevClosed
import YangMillsUniqueness.Analysis.ClosedTargetLimit

/-!
# Strong limits of the actual spatial gauge equation

Orthogonal L2 gauges and connection coefficients may all vary. Strong
L2 convergence of the gauges and both connections preserves the actual
distributional equation dS = S a - A S. Product convergence is proved:
for fixed coefficients the orthogonal actions supply an L2 dominator,
and for varying coefficients their isometry bounds control the error.

The final theorem does not construct gauges or prove convergence of
connection coefficients. Those are explicit analytic inputs. It does
not require an assumed convergence of the nonlinear products.
-/

namespace YangMillsUniqueness.Spatial.WeakGaugeLimit
noncomputable section
open MeasureTheory Geometry Filter Set
open WeakCoulombAlignment GaugeGradientBound
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 800000

variable {rank : ℕ}

/-- The full Euclidean coefficient array satisfies the dimension-free
pointwise estimate, by the actual orthogonal matrix isometries. -/
theorem norm_firstOrder_le (S : MatrixFiber rank) (A a : CoefficientFiber rank)
    (hS : S * MatrixFiber.transpose S = 1) :
    ‖firstOrder S A a‖ ≤ ‖a‖ + ‖A‖ := by
  rw [firstOrder_eq_action]
  apply (norm_sub_le _ _).trans_eq
  rw [GaugeForcing.norm_action _ _ _ (transpose_orthogonal S hS)
    (by simp only [MatrixFiber.transpose_one, mul_one]),
    GaugeForcing.norm_action _ _ _ (by simp only [MatrixFiber.transpose_one, mul_one]) hS]

theorem continuous_firstOrder : Continuous
    (fun p : MatrixFiber rank × (CoefficientFiber rank × CoefficientFiber rank) =>
      firstOrder p.1 p.2.1 p.2.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => MatrixFiber rank)).comp
  apply continuous_pi
  intro i
  exact (continuous_fst.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 => MatrixFiber rank) i).comp
      (continuous_snd.comp continuous_snd))).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 4 => MatrixFiber rank) i).comp
        (continuous_fst.comp continuous_snd)).mul
        continuous_fst)

/-- Linearity in the two connection coefficients holds for the actual
coordinate formula, with the gauge fixed. -/
theorem firstOrder_sub (S : MatrixFiber rank) (A A' a a' : CoefficientFiber rank) :
    firstOrder S A a - firstOrder S A' a' = firstOrder S (A - A') (a - a') := by
  ext i
  simp only [PiLp.sub_apply, firstOrder_apply, mul_sub, sub_mul]
  abel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Orthogonality is closed under strong L2 convergence. The exceptional
set may depend on the sequence index; countability is handled internally. -/
theorem orthogonal_ae_of_tendsto
    {S : ℕ → Lp (MatrixFiber rank) 2 μ} {S₀ : Lp (MatrixFiber rank) 2 μ}
    (horth : ∀ n, ∀ᵐ x ∂μ, S n x * MatrixFiber.transpose (S n x) = 1)
    (hS : Tendsto S atTop (𝓝 S₀)) :
    ∀ᵐ x ∂μ, S₀ x * MatrixFiber.transpose (S₀ x) = 1 := by
  apply ClosedTargetLimit.ae_mem_of_tendsto
    (G := {s : MatrixFiber rank | s * MatrixFiber.transpose s = 1})
    (isClosed_eq (continuous_id.mul MatrixFiber.transposeL.continuous) continuous_const)
    horth hS

/-- The constructed L2 field is linear in the connection coefficients. -/
theorem gradientLp_sub {S : X → MatrixFiber rank} (hSm : AEStronglyMeasurable S μ)
    (horth : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1)
    (A A' a a' : Lp (CoefficientFiber rank) 2 μ) :
    gradientLp hSm horth A a - gradientLp hSm horth A' a' =
      gradientLp hSm horth (A - A') (a - a') := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (gradientLp hSm horth A a) (gradientLp hSm horth A' a'),
    gradientLp_ae hSm horth A a, gradientLp_ae hSm horth A' a',
    gradientLp_ae hSm horth (A - A') (a - a'), Lp.coeFn_sub A A', Lp.coeFn_sub a a']
    with x hsub h₁ h₂ h₃ hA ha
  rw [hsub, Pi.sub_apply, h₁, h₂, h₃, hA, ha, Pi.sub_apply, Pi.sub_apply,
    firstOrder_sub]

/-- For fixed L2 connection coefficients, convergence of the orthogonal
gauges gives genuine strong L2 convergence of the full nonlinear array. -/
theorem tendsto_firstOrder_fixed
    {S : ℕ → Lp (MatrixFiber rank) 2 μ} {S₀ : Lp (MatrixFiber rank) 2 μ}
    (horth : ∀ n, ∀ᵐ x ∂μ, S n x * MatrixFiber.transpose (S n x) = 1)
    (horth₀ : ∀ᵐ x ∂μ, S₀ x * MatrixFiber.transpose (S₀ x) = 1)
    (A a : Lp (CoefficientFiber rank) 2 μ) (hS : Tendsto S atTop (𝓝 S₀)) :
    Tendsto (fun n => eLpNorm
      (fun x => firstOrder (S n x) (A x) (a x) - firstOrder (S₀ x) (A x) (a x)) 2 μ)
      atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, _hms, hmsae⟩ :=
      ((tendstoInMeasure_of_tendsto_Lp hS).comp hns).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    apply BoundedMultiplierLimit.tendsto_l2_of_dominated_ae
      (f := fun n x => firstOrder (S (ns (ms n)) x) (A x) (a x))
      (g := fun x => firstOrder (S₀ x) (A x) (a x))
      (b := fun x => ‖a x‖ + ‖A x‖)
      (fun n => (firstOrder_memLp (Lp.aestronglyMeasurable (S (ns (ms n))))
        (horth (ns (ms n))) A a).aestronglyMeasurable)
      (firstOrder_memLp (Lp.aestronglyMeasurable S₀) horth₀ A a)
      ((Lp.memLp a).norm.add (Lp.memLp A).norm)
    · intro n
      filter_upwards [horth (ns (ms n))] with x hx
      simpa only [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using
        norm_firstOrder_le (S (ns (ms n)) x) (A x) (a x) hx
    · filter_upwards [hmsae] with x hx
      change Tendsto (fun n => firstOrder (S (ns (ms n)) x) (A x) (a x)) atTop
        (𝓝 (firstOrder (S₀ x) (A x) (a x)))
      unfold firstOrder
      apply ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => MatrixFiber rank)).tendsto _).comp
      apply tendsto_pi_nhds.mpr
      intro i
      exact (hx.mul_const (a x i)).sub ((tendsto_const_nhds (x := A x i)).mul hx)

/-- Strong convergence of the actual L2 classes of the fixed-coefficient products. -/
theorem tendsto_gradientLp_fixed
    {S : ℕ → Lp (MatrixFiber rank) 2 μ} {S₀ : Lp (MatrixFiber rank) 2 μ}
    (horth : ∀ n, ∀ᵐ x ∂μ, S n x * MatrixFiber.transpose (S n x) = 1)
    (horth₀ : ∀ᵐ x ∂μ, S₀ x * MatrixFiber.transpose (S₀ x) = 1)
    (A a : Lp (CoefficientFiber rank) 2 μ) (hS : Tendsto S atTop (𝓝 S₀)) :
    Tendsto (fun n => gradientLp (Lp.aestronglyMeasurable (S n)) (horth n) A a)
      atTop (𝓝 (gradientLp (Lp.aestronglyMeasurable S₀) horth₀ A a)) := by
  have hraw := tendsto_firstOrder_fixed horth horth₀ A a hS
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  apply hraw.congr'
  apply Eventually.of_forall
  intro n
  apply eLpNorm_congr_ae
  filter_upwards [gradientLp_ae (Lp.aestronglyMeasurable (S n)) (horth n) A a,
    gradientLp_ae (Lp.aestronglyMeasurable S₀) horth₀ A a] with x hx hy
  simp only [Pi.sub_apply, hx, hy]

/-- All three input fields may vary strongly in L2. The gradient/product
convergence is a conclusion, rather than a premise. -/
theorem tendsto_gradientLp
    {S : ℕ → Lp (MatrixFiber rank) 2 μ} {S₀ : Lp (MatrixFiber rank) 2 μ}
    (horth : ∀ n, ∀ᵐ x ∂μ, S n x * MatrixFiber.transpose (S n x) = 1)
    (horth₀ : ∀ᵐ x ∂μ, S₀ x * MatrixFiber.transpose (S₀ x) = 1)
    {A a : ℕ → Lp (CoefficientFiber rank) 2 μ}
    {A₀ a₀ : Lp (CoefficientFiber rank) 2 μ}
    (hS : Tendsto S atTop (𝓝 S₀))
    (hA : Tendsto A atTop (𝓝 A₀)) (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n => gradientLp (Lp.aestronglyMeasurable (S n)) (horth n) (A n) (a n))
      atTop (𝓝 (gradientLp (Lp.aestronglyMeasurable S₀) horth₀ A₀ a₀)) := by
  have herr : Tendsto (fun n =>
      gradientLp (Lp.aestronglyMeasurable (S n)) (horth n) (A n) (a n) -
        gradientLp (Lp.aestronglyMeasurable (S n)) (horth n) A₀ a₀) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hbound : Tendsto (fun n => ‖a n - a₀‖ + ‖A n - A₀‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero, add_zero] using
        (ha.sub (tendsto_const_nhds (x := a₀))).norm.add
          (hA.sub (tendsto_const_nhds (x := A₀))).norm
    apply squeeze_zero (fun _ => norm_nonneg _) _ hbound
    intro n
    rw [gradientLp_sub]
    exact norm_gradientLp_le _ _ _ _
  simpa only [sub_add_cancel, zero_add] using
    herr.add (tendsto_gradientLp_fixed horth horth₀ A₀ a₀ hS)

section Spatial
variable (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]

/-- The actual weak gauge equation survives strong L2 convergence of the
gauge and its two connection coefficient fields. Limit orthogonality is
also derived. No product-limit or gradient-limit assumption is supplied. -/
theorem weakGauge_of_strong_tendsto
    {S : ℕ → Lp (MatrixFiber rank) 2 (domainMeasure U)}
    {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure U)}
    {A a : ℕ → Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    {A₀ a₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    (horth : ∀ n, ∀ᵐ x ∂domainMeasure U, S n x * MatrixFiber.transpose (S n x) = 1)
    (hweak : ∀ n, WeakGradient U (S n)
      (fun x => firstOrder (S n x) (A n x) (a n x)))
    (hS : Tendsto S atTop (𝓝 S₀))
    (hA : Tendsto A atTop (𝓝 A₀)) (ha : Tendsto a atTop (𝓝 a₀)) :
    (∀ᵐ x ∂domainMeasure U, S₀ x * MatrixFiber.transpose (S₀ x) = 1) ∧
      WeakGradient U S₀ (fun x => firstOrder (S₀ x) (A₀ x) (a₀ x)) := by
  have horth₀ := orthogonal_ae_of_tendsto horth hS
  refine ⟨horth₀, ?_⟩
  have hclosed := WeakSobolevClosed.weakGradient_of_L2_tendsto U S
    (fun n => gradientLp (Lp.aestronglyMeasurable (S n)) (horth n) (A n) (a n))
    (fun n => weakGradient_gradientLp (Lp.aestronglyMeasurable (S n)) (horth n)
      (A n) (a n) (hweak n)) hS (tendsto_gradientLp horth horth₀ hS hA ha)
  exact SmoothWeakGradient.weakGradient_congr hclosed (EventuallyEq.refl _ _)
    (gradientLp_ae (Lp.aestronglyMeasurable S₀) horth₀ A₀ a₀)

end Spatial
end
end YangMillsUniqueness.Spatial.WeakGaugeLimit
