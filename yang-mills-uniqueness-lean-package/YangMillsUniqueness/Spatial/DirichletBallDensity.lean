import YangMillsUniqueness.Spatial.SupportedSobolevDensity

/-!
# Smooth density for the actual zero-trace space on a ball

Zero trace, supported global zero extension, and approximation by compact
smooth fields inside the ball are proved equivalent. The approximation
converges in both L2 graph components and retains the actual derivatives.
-/

namespace YangMillsUniqueness.Spatial.DirichletBallDensity

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare WeakBallTrace WeakBallSmoothDensity
open Geometry.BallTraceEstimate
open scoped Topology ENNReal ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

/-- Strong graph approximation with actual smooth supports strictly
inside the ball. -/
structure InteriorApproximation (c : Domain) (r : ℝ)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) where
  approximation : SmoothApproximation c r q D
  compact : ∀ n, HasCompactSupport (approximation.field n)
  supported : ∀ n, tsupport (approximation.field n) ⊆ ball c r

/-- A supported global weak pair restricts to an actual interior smooth
approximation of any matching local representatives. -/
theorem nonempty_interiorApproximation_of_extension (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (qg : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (Dg : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hw : WeakGradient univ qg Dg)
    (hs : ∀ᵐ x ∂volume, x ∉ closedBall c r → qg x = 0)
    (hq : qg =ᵐ[domainMeasure (ball c r)] q) (hD : Dg =ᵐ[domainMeasure (ball c r)] D) :
    Nonempty (InteriorApproximation c r q D) := by
  obtain ⟨f, v, G, hf, hcompact, hsupport, hv, hG, hvlim, hGlim⟩ :=
    SupportedSobolevDensity.exists_compact_smooth_approximation c hr qg Dg hw hs
  let Rq := LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 2 (ball c r)
  let RD := LpToLpRestrictCLM Domain (CoefficientFiber rank) ℝ volume 2 (ball c r)
  have heq : Rq qg = q := Lp.ext ((LpToLpRestrictCLM_coeFn ℝ (ball c r) qg).trans hq)
  have heD : RD Dg = D := Lp.ext ((LpToLpRestrictCLM_coeFn ℝ (ball c r) Dg).trans hD)
  refine ⟨⟨⟨f, (fun n => Rq (v n)), (fun n => RD (G n)), hf, ?_, ?_, ?_, ?_⟩,
    hcompact, hsupport⟩⟩
  · intro n
    exact (LpToLpRestrictCLM_coeFn ℝ (ball c r) (v n)).trans (ae_restrict_of_ae (hv n))
  · intro n
    exact (LpToLpRestrictCLM_coeFn ℝ (ball c r) (G n)).trans (ae_restrict_of_ae (hG n))
  · simpa only [heq, Function.comp_def] using Rq.continuous.tendsto qg |>.comp hvlim
  · simpa only [heD, Function.comp_def] using RD.continuous.tendsto Dg |>.comp hGlim

theorem zeroExtension_supported {V : Type*} [NormedAddCommGroup V]
    (c : Domain) (r : ℝ) (q : Lp V 2 (domainMeasure (ball c r))) :
    ∀ᵐ x ∂volume, x ∉ closedBall c r → zeroExtension c r q x = 0 := by
  have hm := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (Lp.memLp q)
  have he : zeroExtension c r q =ᵐ[volume] (ball c r).indicator q := hm.coeFn_toLp
  filter_upwards [he] with x hx
  intro hnx
  rw [hx, indicator_of_notMem (fun h => hnx (ball_subset_closedBall h))]

/-- Actual zero trace supplies a constructed compact smooth interior
approximation of every weak Sobolev pair. -/
theorem nonempty_interiorApproximation (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) (hτ : trace c hr q D hw = 0) :
    Nonempty (InteriorApproximation c r q D) :=
  nonempty_interiorApproximation_of_extension c hr q D (zeroExtension c r q) (zeroExtension c r D)
    (ZeroTraceExtension.weakGradient_zeroExtension c hr q D hw hτ)
    (zeroExtension_supported c r q) (zeroExtension_ae_ball c r q) (zeroExtension_ae_ball c r D)

/-- A smooth field whose support lies inside the ball has zero actual
sphere restriction, hence zero L2 smooth trace. -/
theorem smoothTrace_eq_zero_of_supported (c : Domain) {r : ℝ} (hr : 0 < r)
    (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ ball c r) :
    smoothTrace c r f hf = 0 := by
  apply Lp.ext
  filter_upwards [smoothTrace_coe_ae c r f hf, Lp.coeFn_zero (MatrixFiber rank) 2 sphereMeasure]
    with θ hx hz
  rw [hx, hz]
  apply image_eq_zero_of_notMem_tsupport
  intro ht
  have hm := hs ht
  have hn : ‖(θ : Domain)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.prop
  simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, hn, mul_one, lt_self_iff_false] at hm

/-- Interior compact smooth graph approximation forces the canonical
trace to vanish. The approximants' trace is identically zero. -/
theorem trace_eq_zero_of_interiorApproximation (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) (A : InteriorApproximation c r q D) :
    trace c hr q D hw = 0 := by
  have he (n : ℕ) : A.approximation.boundary n = 0 :=
    smoothTrace_eq_zero_of_supported c hr (A.approximation.field n)
      ((A.approximation.smooth n).of_le (by simp)) (A.supported n)
  exact tendsto_nhds_unique (trace_isTrace c hr q D hw A.approximation)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).symm))

/-- The canonical zero-trace space is exactly the strong graph closure
of compact smooth fields supported inside the ball. -/
theorem trace_eq_zero_iff_interiorApproximation (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) :
    trace c hr q D hw = 0 ↔ Nonempty (InteriorApproximation c r q D) :=
  ⟨nonempty_interiorApproximation c hr q D hw,
    fun ⟨A⟩ => trace_eq_zero_of_interiorApproximation c hr q D hw A⟩

/-- Zero extension preserves the weak derivative exactly for the actual
zero-trace pairs. No extension or boundary characterization is assumed. -/
theorem trace_eq_zero_iff_weakGradient_zeroExtension (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) :
    trace c hr q D hw = 0 ↔ WeakGradient univ (zeroExtension c r q) (zeroExtension c r D) := by
  constructor
  · exact ZeroTraceExtension.weakGradient_zeroExtension c hr q D hw
  · intro hglobal
    obtain ⟨A⟩ := nonempty_interiorApproximation_of_extension c hr q D
      (zeroExtension c r q) (zeroExtension c r D) hglobal (zeroExtension_supported c r q)
      (zeroExtension_ae_ball c r q) (zeroExtension_ae_ball c r D)
    exact trace_eq_zero_of_interiorApproximation c hr q D hw A

end
end YangMillsUniqueness.Spatial.DirichletBallDensity
