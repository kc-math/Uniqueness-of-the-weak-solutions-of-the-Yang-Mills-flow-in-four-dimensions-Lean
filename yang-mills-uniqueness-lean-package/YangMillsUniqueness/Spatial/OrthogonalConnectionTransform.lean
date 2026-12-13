import YangMillsUniqueness.Spatial.WeakCoulombGaugeCompactness

/-!
# Canonical L2 transformed connections and measurable dependence

The literal formula S-transpose D plus S-transpose A S constructs the
transformed connection from the same gauge, derivative and physical
field. The first-order transformations are inverse to each other. Joint
continuity gives actual measurable time families, without selecting a
time-dependent spatial weak limit as their definition.
-/

namespace YangMillsUniqueness.Spatial.OrthogonalConnectionTransform

noncomputable section
open MeasureTheory Geometry Filter Set
open OrthogonalCoefficientAction
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {rank : ℕ}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def gauged (S : Value (rank := rank) (μ := μ)) (A D : Lp (CoefficientFiber rank) 2 μ) :
    Lp (CoefficientFiber rank) 2 μ :=
  action S OrthogonalFirstOrderLimit.one D+action S S A

theorem gauged_ae (S : Value (rank := rank) (μ := μ)) (A D : Lp (CoefficientFiber rank) 2 μ) :
    ∀ᵐ x ∂μ, ∀ i, gauged S A D x i =
      MatrixFiber.transpose (S.val x)*D x i+MatrixFiber.transpose (S.val x)*A x i*S.val x := by
  filter_upwards [Lp.coeFn_add (action S OrthogonalFirstOrderLimit.one D) (action S S A),
    action_ae S OrthogonalFirstOrderLimit.one D, action_ae S S A,
    OrthogonalFirstOrderLimit.one_ae (rank := rank) (μ := μ)] with x hx hd ha h1
  intro i
  change (action S OrthogonalFirstOrderLimit.one D+action S S A) x i = _
  rw [hx]
  change action S OrthogonalFirstOrderLimit.one D x i+action S S A x i = _
  rw [hd i, ha i, h1, mul_one]

theorem norm_gauged_le (S : Value (rank := rank) (μ := μ)) (A D : Lp (CoefficientFiber rank) 2 μ) :
    ‖gauged S A D‖ ≤ ‖D‖+‖A‖ :=
  (norm_add_le _ _).trans_eq (by rw [norm_action, norm_action])

private theorem forward_algebra {K : Type*} [Ring K] (s t d A : K) (hst : s*t = 1) :
    s*(t*d+t*A*s)-A*s = d := by
  have hc (z : K) : s*(t*z) = z := by rw [← mul_assoc, hst, one_mul]
  simp only [mul_add, mul_assoc, hc, add_sub_cancel_right]

private theorem reverse_algebra {K : Type*} [Ring K] (s t a A : K) (hts : t*s = 1) :
    t*(s*a-A*s)+t*A*s = a := by
  rw [mul_sub, ← mul_assoc t s a, hts, one_mul, mul_assoc t A s, sub_add_cancel]

theorem firstOrder_gauged (S : Value (rank := rank) (μ := μ)) (A D : Lp (CoefficientFiber rank) 2 μ) :
    OrthogonalFirstOrderLimit.firstOrder S A (gauged S A D) = D := by
  apply Lp.ext
  filter_upwards [OrthogonalFirstOrderLimit.firstOrder_ae S A (gauged S A D), gauged_ae S A D,
    S.property] with x hf hg hS
  rw [hf]
  ext i
  rw [GaugeGradientBound.firstOrder_apply, hg i]
  exact forward_algebra _ _ _ _ hS

theorem gauged_firstOrder (S : Value (rank := rank) (μ := μ)) (A a : Lp (CoefficientFiber rank) 2 μ) :
    gauged S A (OrthogonalFirstOrderLimit.firstOrder S A a) = a := by
  apply Lp.ext
  filter_upwards [gauged_ae S A (OrthogonalFirstOrderLimit.firstOrder S A a),
    OrthogonalFirstOrderLimit.firstOrder_ae S A a, S.property] with x hg hf hS
  ext i
  rw [hg i, hf, GaugeGradientBound.firstOrder_apply]
  have hleft : MatrixFiber.transpose (S.val x)*S.val x = 1 := by
    simpa only [MatrixFiber.transpose_transpose] using GaugeGradientBound.transpose_orthogonal _ hS
  exact reverse_algebra _ _ _ _ hleft

theorem tendsto_gauged {ι : Type*} {l : Filter ι}
    {S : ι → Value (rank := rank) (μ := μ)} {S₀ : Value (rank := rank) (μ := μ)}
    {A D : ι → Lp (CoefficientFiber rank) 2 μ} {A₀ D₀ : Lp (CoefficientFiber rank) 2 μ}
    (hS : Tendsto S l (𝓝 S₀)) (hA : Tendsto A l (𝓝 A₀)) (hD : Tendsto D l (𝓝 D₀)) :
    Tendsto (fun i => gauged (S i) (A i) (D i)) l (𝓝 (gauged S₀ A₀ D₀)) := by
  exact (OrthogonalCoefficientLimit.tendsto_action hS
    (tendsto_const_nhds (x := OrthogonalFirstOrderLimit.one)) hD).add
      (OrthogonalCoefficientLimit.tendsto_action hS hS hA)

theorem continuous_gauged : Continuous
    (fun z : Value (rank := rank) (μ := μ) × Lp (CoefficientFiber rank) 2 μ × Lp (CoefficientFiber rank) 2 μ =>
      gauged z.1 z.2.1 z.2.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro z z₀ hz
  exact tendsto_gauged hz.fst_nhds hz.snd_nhds.fst_nhds hz.snd_nhds.snd_nhds

theorem stronglyMeasurable_gauged {Time : Type*} [MeasurableSpace Time]
    (S : Time → Value (rank := rank) (μ := μ))
    (A D : Time → Lp (CoefficientFiber rank) 2 μ)
    (hS : StronglyMeasurable S) (hA : StronglyMeasurable A) (hD : StronglyMeasurable D) :
    StronglyMeasurable (fun t => gauged (S t) (A t) (D t)) := by
  exact Continuous.comp_stronglyMeasurable
    (g := fun z : Value (rank := rank) (μ := μ) × Lp (CoefficientFiber rank) 2 μ × Lp (CoefficientFiber rank) 2 μ =>
      gauged z.1 z.2.1 z.2.2)
    (f := fun t => (S t, A t, D t))
    (continuous_gauged (rank := rank) (μ := μ)) (hS.prodMk (hA.prodMk hD))

end
end YangMillsUniqueness.Spatial.OrthogonalConnectionTransform
