import YangMillsUniqueness.Gauge.VariationalCompactness
import YangMillsUniqueness.Analysis.CompactLowerSemicontinuous

/-!
# Existence of an energy-minimizing weak gauge map

For a compact orthogonal target containing the identity, the actual
functional ‖dS + A S‖₂ attains its global minimum among target-valued
W1,2 maps. Its transformed L2 connection satisfies the literal gauge
equation and has norm at most ‖A‖₂. No stationarity, Coulomb equation,
critical regularity or Uhlenbeck small-curvature existence is asserted.
-/

namespace YangMillsUniqueness.Gauge.VariationalGauge

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball_min (c : Domain) (r : ℝ) :
    IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

variable {rank : ℕ} {c : Domain} {r : ℝ} {G : Set (MatrixFiber rank)}
    (horth : ∀ g ∈ G, g * MatrixFiber.transpose g = 1)

def identityValue (hOne : (1 : MatrixFiber rank) ∈ G) : Value c r G := by
  refine ⟨Lp.const 2 (domainMeasure (ball c r)) 1, ?_⟩
  filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞))
    (μ := domainMeasure (ball c r)) (c := (1 : MatrixFiber rank))] with x hx
  simpa only [hx, Function.const_apply] using hOne

theorem identityValue_ae (hOne : (1 : MatrixFiber rank) ∈ G) :
    (identityValue (c := c) (r := r) hOne).val =ᵐ[domainMeasure (ball c r)] fun _ => 1 :=
  Lp.coeFn_const 2 (domainMeasure (ball c r)) 1

theorem weakGradient_identityValue (hOne : (1 : MatrixFiber rank) ∈ G) :
    WeakGradient (ball c r) (identityValue (c := c) (r := r) hOne).val
      (0 : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) := by
  apply SmoothWeakGradient.weakGradient_congr
    (SmoothWeakGradient.weakGradient_coordinateGradient
      (f := fun _ : Domain => (1 : MatrixFiber rank)) contDiff_const (ball c r))
    (identityValue_ae hOne).symm
  filter_upwards [Lp.coeFn_zero (CoefficientFiber rank) 2 (domainMeasure (ball c r))]
    with x hx
  rw [hx]
  ext i
  simp only [SmoothWeakGradient.coordinateGradient_apply, fderiv_const_apply,
    zero_apply, PiLp.zero_apply, Pi.zero_apply]

theorem nonempty_sublevel_norm (hOne : (1 : MatrixFiber rank) ∈ G)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    (sublevel horth A ‖A‖).Nonempty := by
  refine ⟨identityValue hOne, 0, weakGradient_identityValue hOne, ?_⟩
  simp only [residual, zero_add, norm_connectionProduct, le_refl]

def chosenGradient (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (R : ℝ) (S : sublevel horth A R) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  Classical.choose S.property

theorem chosenGradient_weak (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (R : ℝ) (S : sublevel horth A R) :
    WeakGradient (ball c r) S.val.val (chosenGradient horth A R S) :=
  (Classical.choose_spec S.property).1

def energyOnSublevel (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (R : ℝ) (S : sublevel horth A R) : ℝ :=
  ‖residual horth A S.val (chosenGradient horth A R S)‖

theorem energyOnSublevel_nonneg (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (R : ℝ) (S : sublevel horth A R) : 0 ≤ energyOnSublevel horth A R S := norm_nonneg _

theorem energyOnSublevel_le (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (R : ℝ) (S : sublevel horth A R) : energyOnSublevel horth A R S ≤ R :=
  (Classical.choose_spec S.property).2

/-- Uniqueness of the genuine distributional derivative makes the
energy independent of the chosen witness in the sublevel definition. -/
theorem energyOnSublevel_le_iff
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (R t : ℝ) (S : sublevel horth A R) :
    energyOnSublevel horth A R S ≤ t ↔ S.val ∈ sublevel horth A t := by
  constructor
  · intro h
    exact ⟨chosenGradient horth A R S, chosenGradient_weak horth A R S, h⟩
  · rintro ⟨D, hw, hb⟩
    have he : chosenGradient horth A R S = D :=
      LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball S.val.val _ _
        (chosenGradient_weak horth A R S) hw
    simpa only [energyOnSublevel, he] using hb

theorem lowerSemicontinuous_energyOnSublevel
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) (R : ℝ) :
    LowerSemicontinuous (energyOnSublevel horth A R) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro t
  have he : energyOnSublevel horth A R ⁻¹' Iic t =
      Subtype.val ⁻¹' sublevel horth A t :=
    Set.ext (fun S => energyOnSublevel_le_iff horth A R t S)
  rw [he]
  exact (isClosed_sublevel horth A t).preimage continuous_subtype_val

/-- The actual residual energy attains its global minimum. The identity
competitor proves the stated L2 residual and weak derivative bounds. -/
theorem exists_minimizer (hr : 0 < r) (hG : IsCompact G)
    (hOne : (1 : MatrixFiber rank) ∈ G)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ∃ (S : Value c r G) (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))),
      WeakGradient (ball c r) S.val D ∧ ‖residual horth A S D‖ ≤ ‖A‖ ∧
      ‖D‖ ≤ 2 * ‖A‖ ∧
      ∀ (T : Value c r G) (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))),
        WeakGradient (ball c r) T.val E →
        ‖residual horth A S D‖ ≤ ‖residual horth A T E‖ := by
  letI : CompactSpace (sublevel horth A ‖A‖) :=
    isCompact_iff_compactSpace.mp (isCompact_sublevel horth hr hG A ‖A‖)
  letI : Nonempty (sublevel horth A ‖A‖) :=
    (nonempty_sublevel_norm horth hOne A).to_subtype
  obtain ⟨S, hmin⟩ := CompactLowerSemicontinuous.exists_minimizer
    (energyOnSublevel horth A ‖A‖) (lowerSemicontinuous_energyOnSublevel horth A ‖A‖)
    (energyOnSublevel_nonneg horth A ‖A‖) (energyOnSublevel_le horth A ‖A‖)
  let D := chosenGradient horth A ‖A‖ S
  have hb : ‖residual horth A S.val D‖ ≤ ‖A‖ := energyOnSublevel_le horth A ‖A‖ S
  refine ⟨S.val, D, chosenGradient_weak horth A ‖A‖ S, hb, ?_, ?_⟩
  · calc
      ‖D‖ ≤ ‖residual horth A S.val D‖ + ‖A‖ := gradient_norm_le_residual horth A S.val D
      _ ≤ ‖A‖ + ‖A‖ := add_le_add_left hb _
      _ = 2 * ‖A‖ := (two_mul _).symm
  · intro T E hE
    by_cases ht : ‖residual horth A T E‖ ≤ ‖A‖
    · let T' : sublevel horth A ‖A‖ := ⟨T, E, hE, ht⟩
      have he : chosenGradient horth A ‖A‖ T' = E :=
        LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball T.val _ _
          (chosenGradient_weak horth A ‖A‖ T') hE
      have hm := hmin T'
      simpa only [energyOnSublevel, he] using hm
    · exact hb.trans (not_le.mp ht).le

/-- The minimizer provides a target-valued weak gauge map and an actual
L2 transformed connection satisfying the spatial gauge equation. This
does not assert the Coulomb condition or higher regularity. -/
theorem exists_minimizing_transformed (hr : 0 < r) (hG : IsCompact G)
    (hOne : (1 : MatrixFiber rank) ∈ G)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ∃ (S : Value c r G)
      (D a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))),
      WeakGradient (ball c r) S.val D ∧ ‖a‖ ≤ ‖A‖ ∧ ‖D‖ ≤ 2 * ‖A‖ ∧
      (∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
        D x i = S.val x * a x i - A x i*S.val x) ∧
      ∀ (T : Value c r G) (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))),
        WeakGradient (ball c r) T.val E → ‖a‖ ≤ ‖transformed horth A T E‖ := by
  obtain ⟨S, D, hw, hb, hd, hm⟩ := exists_minimizer horth hr hG hOne A
  refine ⟨S, D, transformed horth A S D, hw, ?_, hd, gauge_equation horth A S D, ?_⟩
  · simpa only [norm_transformed] using hb
  · intro T E hE
    simpa only [norm_transformed] using hm T E hE

end
end YangMillsUniqueness.Gauge.VariationalGauge
