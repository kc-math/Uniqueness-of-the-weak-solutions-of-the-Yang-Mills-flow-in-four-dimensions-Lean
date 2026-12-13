import YangMillsUniqueness.Analysis.ConstructedCoulombTemporal
import YangMillsUniqueness.Gauge.FixedOrthogonalConjugation

/-! Actual interval L2 forcing and covariant generator derivative for
the same constructed temporal output. The evolution identity, literal
bracket representatives and energy bounds are proved for these classes. -/

namespace YangMillsUniqueness.ConstructedTemporalEvolutionFields
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball c r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G c r T ρ hT A F S₀ W)
local notation "μₓ" => domainMeasure (ball c r)
local notation "νₜ" => volume.restrict (Icc (0 : ℝ) T)

def forcing : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 νₜ :=
  CoulombEvolutionRHS.conjugate νₜ (CoulombPathTimeFields.orthogonal O.intervalPath)
    (CoulombPathTimeFields.continuous_orthogonal O.intervalPath).stronglyMeasurable
    (LpToLpRestrictCLM ℝ (Lp (CoefficientFiber rank) 2 μₓ) ℝ volume 2 (Icc (0 : ℝ) T) (ClampedPrimitive.cut T W))

def bracket : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 νₜ :=
  CoulombEvolutionRHS.bracket νₜ (CoulombPathTimeFields.connectionFour O.intervalPath T 0) O.temporal.critical

def covariant : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 νₜ := O.temporal.spatial+bracket O

theorem evolution_eq :
    CoulombTemporalIdentity.evolution O.intervalPath T (ClampedPrimitive.cut T W) O.temporal.spatial O.temporal.critical=
      forcing O+covariant O := by
  change forcing O+O.temporal.spatial+bracket O=forcing O+(O.temporal.spatial+bracket O)
  abel

theorem velocity_eq : ∀ᵐ t ∂νₜ, O.temporal.velocity t=forcing O t+covariant O t := by
  have hv := O.temporal.velocity_ae
  change ∀ᵐ t ∂νₜ, O.temporal.velocity t=
    CoulombTemporalIdentity.evolution O.intervalPath T (ClampedPrimitive.cut T W) O.temporal.spatial O.temporal.critical t at hv
  rw [evolution_eq O] at hv
  filter_upwards [hv,Lp.coeFn_add (forcing O) (covariant O)] with t ht ha
  exact ht.trans ha

theorem forcing_ae : ∀ᵐ t ∂νₜ, forcing O t=
    Gauge.FixedOrthogonalConjugation.coefficient (O.node (projIcc 0 T hT.le t)).gauge.val
      (O.node (projIcc 0 T hT.le t)).orthogonal.property (W t) := by
  have hc := CoulombEvolutionRHS.conjugate_ae νₜ (CoulombPathTimeFields.orthogonal O.intervalPath)
    (CoulombPathTimeFields.continuous_orthogonal O.intervalPath).stronglyMeasurable
    (LpToLpRestrictCLM ℝ (Lp (CoefficientFiber rank) 2 μₓ) ℝ volume 2 (Icc (0 : ℝ) T) (ClampedPrimitive.cut T W))
  filter_upwards [hc,LpToLpRestrictCLM_coeFn ℝ (Icc (0 : ℝ) T) (ClampedPrimitive.cut T W),
    ae_restrict_of_ae (ClampedPrimitive.cut_ae T W),ae_restrict_mem measurableSet_Icc] with t ht hr hcut hI
  change forcing O t=OrthogonalCoefficientAction.action
    (O.node (projIcc 0 T hT.le t)).orthogonal (O.node (projIcc 0 T hT.le t)).orthogonal
    (LpToLpRestrictCLM ℝ (Lp (CoefficientFiber rank) 2 μₓ) ℝ volume 2 (Icc (0 : ℝ) T) (ClampedPrimitive.cut T W) t) at ht
  rw [hr,hcut,indicator_of_mem hI W] at ht
  exact ht

theorem bracket_ae : ∀ᵐ t ∂νₜ, bracket O t=WeakNeumannSolver.bracketL μₓ
    (O.node (projIcc 0 T hT.le t)).connection.four (O.temporal.critical t) := by
  filter_upwards [CoulombEvolutionRHS.bracket_ae νₜ
      (CoulombPathTimeFields.connectionFour O.intervalPath T 0) O.temporal.critical,
    CoulombPathTimeFields.connectionFour_ae O.intervalPath T 0] with t hb ha
  change bracket O t=_ at hb
  change CoulombPathTimeFields.connectionFour O.intervalPath T 0 t=(O.node (projIcc 0 T hT.le (t-0))).connection.four at ha
  simpa only [ha,sub_zero] using hb

theorem generator_weak_gradient : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    WeakGradient (ball c r) (O.generator t) (O.temporal.spatial t) := by
  have hw := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self) O.temporal.weak_spatial
  filter_upwards [hw,O.temporalGenerator_eq] with t ht he
  change WeakGradient (ball c r) (O.temporalGenerator t) (O.temporal.spatial t) at ht
  rwa [he] at ht

theorem covariant_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ∀ᵐ x ∂μₓ, ∀ j,
    covariant O t x j=O.temporal.spatial t x j+
      ⁅(O.node (projIcc 0 T hT.le t)).connection.two x j,O.generator t x⁆ := by
  have hc := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self) (Lp.coeFn_add O.temporal.spatial (bracket O))
  have hb := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self) (bracket_ae O)
  filter_upwards [hc,hb,O.critical_generator_ae] with t hc hb hs
  change covariant O t=O.temporal.spatial t+bracket O t at hc
  filter_upwards [Lp.coeFn_add (O.temporal.spatial t) (bracket O t),
    WeakNeumannSolver.bracketL_ae μₓ (O.node (projIcc 0 T hT.le t)).connection.four (O.temporal.critical t),hs,
    (O.node (projIcc 0 T hT.le t)).connection.four_ae.trans
      (O.node (projIcc 0 T hT.le t)).connection.two_ae.symm] with x ha hbr hsx hconn
  intro j
  rw [hc,ha]
  change O.temporal.spatial t x j+bracket O t x j=_
  rw [hb,hbr,WeakNeumannSolver.coefficientBracket_apply,hconn,hsx]

theorem norm_forcing_le : ‖forcing O‖≤‖W‖ := by
  rw [forcing,CoulombEvolutionRHS.norm_conjugate]
  exact (norm_Lp_toLp_restrict_le (Icc (0 : ℝ) T) (ClampedPrimitive.cut T W)).trans
    (ClampedPrimitive.norm_cut_le T W)

theorem norm_covariant_le : ‖covariant O‖≤‖O.temporal.spatial‖+2*ρ*‖O.temporal.critical‖ := by
  have hb := CoulombEvolutionRHS.norm_bracket_le νₜ
    (CoulombPathTimeFields.connectionFour O.intervalPath T 0) O.temporal.critical
  have hn := CoulombPathTimeFields.norm_connectionFour_le O.intervalPath T 0
  change ‖bracket O‖≤_ at hb
  exact (norm_add_le _ _).trans (add_le_add_right (hb.trans (by gcongr)) _)

end
end YangMillsUniqueness.ConstructedTemporalEvolutionFields
