import YangMillsUniqueness.Analysis.RelativeGaugePath

/-!
# Time-space fields of the chosen Coulomb path

Shifted Coulomb connections have actual bounded-in-time spatial L4 and
L2-in-time spatial L2 classes with the same representatives. Their L2
classes converge strongly under time shifts. The physical difference
forcing is constructed using the two genuine orthogonal gauge factors.
-/

namespace YangMillsUniqueness.CoulombPathTimeFields

noncomputable section
open MeasureTheory Geometry Spatial Filter Set Metric
open WeakCoulombAlignment RelativeGaugePath
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r M ρ : ℝ} {G : ClosedMatrixGroup rank}
    (P : Path G c r M ρ) (T : ℝ)
local notation "μₓ" => domainMeasure (ball c r)
local notation "νₜ" => volume.restrict (Icc (0 : ℝ) T)

def connectionFour (τ : ℝ) : Lp (Lp (CoefficientFiber rank) 4 μₓ) ∞ νₜ :=
  CoulombEvolutionRHS.boundedConnection νₜ (fun t => (P.node (t-τ)).connection.four)
    (P.four_continuous.comp (continuous_id.sub continuous_const)).stronglyMeasurable
    ρ (Eventually.of_forall fun t => P.four_bound (t-τ))

theorem connectionFour_ae (τ : ℝ) : connectionFour P T τ =ᵐ[νₜ] fun t => (P.node (t-τ)).connection.four :=
  CoulombEvolutionRHS.boundedConnection_ae νₜ _ _ _ _

theorem norm_connectionFour_le (τ : ℝ) : ‖connectionFour P T τ‖ ≤ ρ :=
  CoulombEvolutionRHS.norm_boundedConnection_le νₜ _ _
    ((norm_nonneg (P.node 0).connection.four).trans (P.four_bound 0)) _

def connectionTwo (τ : ℝ) : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 νₜ :=
  BoundedPathTimeField.field νₜ (fun t => (P.node (t-τ)).connection.two)
    ((two_continuous P).comp (continuous_id.sub continuous_const)).stronglyMeasurable
    (‖FiniteMeasureLp.fourToTwo (V := CoefficientFiber rank) μₓ‖*ρ) (fun t => two_bound P (t-τ))

theorem connectionTwo_ae (τ : ℝ) : connectionTwo P T τ =ᵐ[νₜ] fun t => (P.node (t-τ)).connection.two :=
  BoundedPathTimeField.field_ae νₜ _ _ _ _

theorem connection_compatible (τ : ℝ) : ∀ᵐ t ∂νₜ, connectionFour P T τ t =ᵐ[μₓ] connectionTwo P T τ t := by
  filter_upwards [connectionFour_ae P T τ, connectionTwo_ae P T τ] with t hfour htwo
  rw [hfour, htwo]
  exact (P.node (t-τ)).connection.four_ae.trans (P.node (t-τ)).connection.two_ae.symm

theorem tendsto_connectionTwo {h : ℕ → ℝ} (hlim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => connectionTwo P T (h n)) atTop (𝓝 (connectionTwo P T 0)) := by
  apply BoundedPathTimeField.tendsto_field
  exact Eventually.of_forall fun t => ((two_continuous P).tendsto (t-0)).comp
    (tendsto_const_nhds.sub hlim)

def orthogonal (t : ℝ) : OrthogonalCoefficientAction.Value (rank := rank) (μ := μₓ) := (P.node t).orthogonal

theorem continuous_orthogonal : Continuous (orthogonal P) :=
  (continuous_subtype_val.comp P.gauge_continuous).subtype_mk _

def forcing (W : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ)) (h : ℝ) :
    Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 νₜ :=
  TemporalGroupActionLimits.act νₜ (fun t => orthogonal P (t-h)) (orthogonal P)
    ((continuous_orthogonal P).comp (continuous_id.sub continuous_const)).stronglyMeasurable
    (continuous_orthogonal P).stronglyMeasurable (TimePrimitiveDifferences.quotient (Icc (0 : ℝ) T) W h)

theorem norm_forcing_le (W : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    {h : ℝ} (hh : 0 < h) : ‖forcing P T W h‖ ≤ ‖W‖ := by
  rw [forcing, TemporalGroupActionLimits.norm_act]
  exact TimePrimitiveDifferences.norm_quotient_le _ W hh

theorem tendsto_forcing (W : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => forcing P T W (h n)) atTop
      (𝓝 (CoulombEvolutionRHS.conjugate νₜ (orthogonal P) (continuous_orthogonal P).stronglyMeasurable
        (LpToLpRestrictCLM ℝ (Lp (CoefficientFiber rank) 2 μₓ) ℝ volume 2 (Icc (0 : ℝ) T) W))) := by
  rw [← TemporalGroupActionLimits.act_self]
  apply TemporalGroupActionLimits.tendsto_act
  · exact Eventually.of_forall fun t => ((continuous_orthogonal P).tendsto t).comp
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hlim)
  · exact Eventually.of_forall fun _ => tendsto_const_nhds
  · exact TimePrimitiveDifferences.tendsto_quotient _ W (Eventually.of_forall hh) hlim

theorem forcing_ae (W : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (hW : ∀ t, (P.node t).physical-(P.node 0).physical = ∫ u in 0..t, W u)
    {h : ℝ} (hh : 0 < h) :
    ∀ᵐ t ∂νₜ, ∀ᵐ x ∂μₓ, ∀ i, forcing P T W h t x i =
      MatrixFiber.transpose ((P.node (t-h)).gauge.val x)*
        (h⁻¹ • ((P.node t).physical x i-(P.node (t-h)).physical x i))*(P.node t).gauge.val x := by
  filter_upwards [TemporalGroupActionLimits.act_ae νₜ (fun t => orthogonal P (t-h)) (orthogonal P)
    ((continuous_orthogonal P).comp (continuous_id.sub continuous_const)).stronglyMeasurable
    (continuous_orthogonal P).stronglyMeasurable (TimePrimitiveDifferences.quotient (Icc (0 : ℝ) T) W h),
    TimePrimitiveDifferences.quotient_ae (Icc (0 : ℝ) T) W hW hh] with t ht hq
  change forcing P T W h t = _ at ht
  rw [ht, hq]
  filter_upwards [OrthogonalCoefficientAction.action_ae (orthogonal P (t-h)) (orthogonal P t)
    (h⁻¹ • ((P.node t).physical-(P.node (t-h)).physical)),
    Lp.coeFn_smul h⁻¹ ((P.node t).physical-(P.node (t-h)).physical),
    Lp.coeFn_sub (P.node t).physical (P.node (t-h)).physical] with x hx hs hd
  intro i
  rw [hx i, hs]
  change MatrixFiber.transpose ((P.node (t-h)).gauge.val x)*
    (h⁻¹ • (((P.node t).physical-(P.node (t-h)).physical) x) i)*(P.node t).gauge.val x = _
  rw [hd]
  rfl

end
end YangMillsUniqueness.CoulombPathTimeFields
