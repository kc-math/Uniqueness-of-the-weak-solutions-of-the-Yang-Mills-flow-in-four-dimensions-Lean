import YangMillsUniqueness.Spatial.RelativeGaugeDifference
import YangMillsUniqueness.Analysis.SpatialGradientMeasurability
import YangMillsUniqueness.Analysis.TimePrimitiveDifferences
import YangMillsUniqueness.Analysis.TemporalGroupActionLimits
import YangMillsUniqueness.Analysis.BoundedPathTimeField

/-!
# Actual relative time quotients along a chosen small Coulomb path

Each time slice is an actual spatial gauge and a small normal Coulomb
representative. Only the gauge and physical-connection velocities have
Bochner primitive hypotheses. Relative spatial derivatives are constructed
measurably and bounded by the actual physical time difference quotient.
No temporal derivative of the Coulomb connection is assumed.
-/

namespace YangMillsUniqueness.RelativeGaugePath

noncomputable section
open MeasureTheory Geometry Spatial Filter Set Metric
open WeakCoulombAlignment DiscreteRelativeGenerator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r M ρ : ℝ} (G : ClosedMatrixGroup rank)

structure Path (c : Domain) (r M ρ : ℝ) where
  node : ℝ → Node G c r
  gauge_continuous : Continuous (fun t => (node t).gauge)
  physical_continuous : Continuous (fun t => (node t).physical)
  four_continuous : Continuous (fun t => (node t).connection.four)
  physical_bound : ∀ t, ‖(node t).physical‖ ≤ M
  four_bound : ∀ t, ‖(node t).connection.four‖ ≤ ρ

variable {G} (P : Path G c r M ρ)

theorem two_continuous : Continuous (fun t => (P.node t).connection.two) := by
  have hc := (FiniteMeasureLp.fourToTwo (V := CoefficientFiber rank) (domainMeasure (ball c r))).continuous.comp P.four_continuous
  simpa only [Function.comp_def, SmallCoulombClosure.Representative.fourToTwo] using hc

theorem two_bound (t : ℝ) : ‖(P.node t).connection.two‖ ≤
    ‖FiniteMeasureLp.fourToTwo (V := CoefficientFiber rank) (domainMeasure (ball c r))‖*ρ := by
  rw [← (P.node t).connection.fourToTwo]
  exact ((FiniteMeasureLp.fourToTwo (V := CoefficientFiber rank) (domainMeasure (ball c r))).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (P.four_bound t) (norm_nonneg _))

theorem small_pair (hρ : (34*(SmoothBallSobolev.smoothConstant : ℝ))*ρ ≤ 1/2) (s t : ℝ) :
    (17*(SmoothBallSobolev.smoothConstant : ℝ))*
      (‖(P.node s).connection.four‖+‖(P.node t).connection.four‖) ≤ 1/2 := by
  have hb := mul_le_mul_of_nonneg_left (add_le_add (P.four_bound s) (P.four_bound t))
    (mul_nonneg (show (0 : ℝ) ≤ 17 by norm_num) SmoothBallSobolev.smoothConstant.coe_nonneg)
  nlinarith

def relativeValue (h t : ℝ) := RelativeGaugeDifference.value G (P.node (t-h)) (P.node t) h

theorem relativeValue_eq (h t : ℝ) : relativeValue P h t =
    ClosedGroupLogarithmLp.logarithm G (P.node (t-h)).gauge
      (h⁻¹ • ((P.node t).gauge.val-(P.node (t-h)).gauge.val)) :=
  (ClosedGroupLogarithmCalculus.logarithm_smul G (P.node (t-h)).gauge h⁻¹ _).symm

theorem relativeValue_continuous (h : ℝ) : Continuous (relativeValue P h) := by
  have hshift : Continuous (fun t : ℝ => t-h) := continuous_id.sub continuous_const
  have hp := P.gauge_continuous.comp hshift
  have hv := continuous_subtype_val.comp P.gauge_continuous
  have hw : Continuous (fun t : ℝ => h⁻¹ • ((P.node t).gauge.val-(P.node (t-h)).gauge.val)) :=
    by simpa only [Pi.smul_def', Pi.sub_def, Function.comp_def] using
      (continuous_const (y := h⁻¹)).smul (hv.sub (hv.comp hshift))
  exact ((ClosedGroupLogarithmLp.continuous_logarithm (μ := domainMeasure (ball c r)) G).comp
    (hp.prodMk hw)).congr (fun t => (relativeValue_eq P h t).symm)

theorem exists_measurable_derivative (hr : 0 < r)
    (hρ : (34*(SmoothBallSobolev.smoothConstant : ℝ))*ρ ≤ 1/2) (h : ℝ) :
    ∃ d : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)), StronglyMeasurable d ∧
      ∀ t, d t = RelativeGaugeDifference.derivative G (P.node (t-h)) (P.node t) h := by
  have hg (t : ℝ) : ∃ d : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)),
      WeakGradient (ball c r) (relativeValue P h t) d ∧ ‖d‖ ≤ 4*‖h⁻¹‖*M := by
    refine ⟨RelativeGaugeDifference.derivative G (P.node (t-h)) (P.node t) h,
      RelativeGaugeDifference.weakGradient G _ _ hr h, ?_⟩
    have he := RelativeGaugeDifference.norm_derivative_le G (P.node (t-h)) (P.node t) hr h (small_pair P hρ _ _)
    have hb : ‖(P.node t).physical-(P.node (t-h)).physical‖ ≤ M+M :=
      (norm_sub_le _ _).trans (add_le_add (P.physical_bound t) (P.physical_bound (t-h)))
    rw [norm_smul] at he
    exact he.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb (norm_nonneg h⁻¹)) (by norm_num)).trans_eq (by ring))
  obtain ⟨d, hm, hd, _hb⟩ := SpatialGradientMeasurability.exists_stronglyMeasurable_gradient
    isOpen_ball (relativeValue P h) (relativeValue_continuous P h).stronglyMeasurable hg
  refine ⟨d, hm, fun t => ?_⟩
  exact LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball (relativeValue P h t) _ _ (hd t)
    (RelativeGaugeDifference.weakGradient G _ _ hr h)

variable (U : Set ℝ)

def quotient (v : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ)) (h : ℝ) :
    Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) 2 (volume.restrict U) :=
  ClosedGroupTimeAction.action (volume.restrict U) G (fun t => (P.node (t-h)).gauge)
    (P.gauge_continuous.comp (continuous_id.sub continuous_const)).stronglyMeasurable
    (TimePrimitiveDifferences.quotient U v h)

theorem quotient_ae (v : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ))
    (hv : ∀ t, (P.node t).gauge.val-(P.node 0).gauge.val = ∫ u in 0..t, v u)
    {h : ℝ} (hh : 0 < h) : quotient P U v h =ᵐ[volume.restrict U] relativeValue P h := by
  filter_upwards [ClosedGroupTimeAction.action_ae (volume.restrict U) G
    (fun t => (P.node (t-h)).gauge)
    (P.gauge_continuous.comp (continuous_id.sub continuous_const)).stronglyMeasurable
    (TimePrimitiveDifferences.quotient U v h), TimePrimitiveDifferences.quotient_ae U v hv hh] with t ht hvt
  change quotient P U v h t = _ at ht
  rw [ht, hvt, relativeValue_eq]

theorem norm_quotient_le (v : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ))
    {h : ℝ} (hh : 0 < h) : ‖quotient P U v h‖ ≤ ‖v‖ := by
  rw [quotient, ClosedGroupTimeAction.norm_action]
  exact TimePrimitiveDifferences.norm_quotient_le U v hh

theorem tendsto_quotient (v : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ))
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => quotient P U v (h n)) atTop
      (𝓝 (ClosedGroupTimeAction.action (volume.restrict U) G (fun t => (P.node t).gauge)
        P.gauge_continuous.stronglyMeasurable
        (LpToLpRestrictCLM ℝ (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) ℝ volume 2 U v))) := by
  apply TemporalGroupActionLimits.logarithmic_tendsto
  · exact Eventually.of_forall fun t => (P.gauge_continuous.tendsto t).comp
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hlim)
  · exact TimePrimitiveDifferences.tendsto_quotient U v (Eventually.of_forall hh) hlim

theorem exists_quotient_derivative (hr : 0 < r)
    (hρ : (34*(SmoothBallSobolev.smoothConstant : ℝ))*ρ ≤ 1/2)
    (W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ))
    (hW : ∀ t, (P.node t).physical-(P.node 0).physical = ∫ u in 0..t, W u)
    {h : ℝ} (hh : 0 < h) :
    ∃ D : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 (volume.restrict U),
      (∀ᵐ t ∂volume.restrict U, D t = RelativeGaugeDifference.derivative G (P.node (t-h)) (P.node t) h) ∧
      ‖D‖ ≤ 2*‖W‖ := by
  obtain ⟨d, hm, hd⟩ := exists_measurable_derivative P hr hρ h
  have hb : ∀ᵐ t ∂volume.restrict U, ‖d t‖ ≤ 2*‖TimePrimitiveDifferences.quotient U W h t‖ := by
    filter_upwards [TimePrimitiveDifferences.quotient_ae U W hW hh] with t ht
    rw [hd t, ht]
    exact RelativeGaugeDifference.norm_derivative_le G _ _ hr h (small_pair P hρ _ _)
  have hmD : MemLp d 2 (volume.restrict U) := (Lp.memLp (TimePrimitiveDifferences.quotient U W h)).of_le_mul
    hm.aestronglyMeasurable hb
  let D := hmD.toLp d
  refine ⟨D, hmD.coeFn_toLp.mono (fun t ht => ht.trans (hd t)), ?_⟩
  have hbd : ∀ᵐ t ∂volume.restrict U, ‖D t‖ ≤ 2*‖TimePrimitiveDifferences.quotient U W h t‖ :=
    hmD.coeFn_toLp.and hb |>.mono fun t ht => by rw [ht.1]; exact ht.2
  exact (Lp.norm_le_mul_norm_of_ae_le_mul hbd).trans
    (mul_le_mul_of_nonneg_left (TimePrimitiveDifferences.norm_quotient_le U W hh) (by norm_num))

end
end YangMillsUniqueness.RelativeGaugePath
