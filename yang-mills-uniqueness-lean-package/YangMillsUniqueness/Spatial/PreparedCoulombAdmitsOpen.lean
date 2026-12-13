import YangMillsUniqueness.Gauge.PreparedNodePerturbation
import YangMillsUniqueness.Spatial.PreparedCoulombFluxMargin
import YangMillsUniqueness.Spatial.CoulombChartSmallness
import YangMillsUniqueness.Spatial.CoulombRepresentativeStrictMargin

/-!
# Actual local openness of prepared smooth small-gauge admissibility

The base admissible witness supplies an actual H1 Coulomb representative
and its actual curvature covariance. A bound on the physical curvature
at that base point gives strict L4 slack for that same representative.
The constructed prepared Coulomb branch preserves the strict bound
locally, and the actual H1 and composed-gauge construction supplies each
new admissible node. No target node, inverse or curvature law is assumed.

Only the curvature bound at the base point is needed by the local
theorem. The relative openness theorem consequently applies to arbitrary
parameter subsets with curvature bounds only on that subset.
-/

namespace YangMillsUniqueness.Spatial.PreparedCoulombAdmitsOpen
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment LieNeumannSpaces
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (G : ClosedMatrixGroup rank) (hr : 0 < r) (ρ : ℝ)
variable (hρpos : 0 < ρ) (hρ : ρ ≤ CoulombChartSmallness.threshold rank hr)
variable (A : X → MatrixConnection rank)
variable (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : X × Domain => A z.1 z.2 i))
variable (hLie : ∀ t x i, A t x i ∈ G.lie)
include hρpos hρ hLie

theorem eventually_admits_at (t₀ : X)
    (hbase : SmallGaugeBranch.Admits G (0 : Domain) r ρ
      (Gauge.PreparedNodePerturbation.physical r A hA t₀)
      (Gauge.PreparedNodePerturbation.curvature r A hA t₀))
    (hFbase : ‖Gauge.PreparedNodePerturbation.curvature r A hA t₀‖ ≤
      CoulombRepresentativeStrictMargin.curvatureThreshold ρ) :
    ∀ᶠ t in 𝓝 t₀, SmallGaugeBranch.Admits G (0 : Domain) r ρ
      (Gauge.PreparedNodePerturbation.physical r A hA t)
      (Gauge.PreparedNodePerturbation.curvature r A hA t) := by
  obtain ⟨Q,hQ,hsmall,hcov⟩ := hbase
  obtain ⟨hs3,hs2,habsorb⟩ := CoulombChartSmallness.bounds_of_norm_le rank hr hρ Q.connection.four hsmall
  have hFQ : ‖Q.connection.curvature‖ ≤ CoulombRepresentativeStrictMargin.curvatureThreshold ρ := by
    calc
      _ = ‖Gauge.PreparedNodePerturbation.curvature r A hA t₀‖ := by
        rw [hcov,Gauge.TensorCurvatureTransfer.norm_conjugate]
      _ ≤ _ := hFbase
  have hstrict : ‖Q.connection.four‖ < ρ := by
    have h := CoulombRepresentativeStrictMargin.norm_four_lt_half_of_curvature_threshold hr
      Q.connection hρpos habsorb hsmall hFQ
    linarith
  have ha : WeakNormalCoulomb (ball (0 : Domain) r) Q.connection.four :=
    WeakCoulombSubtraction.weakNormalCoulomb_congr Q.connection.coulomb Q.connection.four_ae.symm
  let A4 := Gauge.PreparedNodePerturbation.baseFour r A hA t₀
  have hA4 : A4 =ᵐ[domainMeasure (ball (0 : Domain) r)] Q.physical :=
    Gauge.PreparedNodePerturbation.baseFour_node_ae r A hA t₀ Q hQ
  let S := BoundedCriticalGaugeField.ofNode Q A4 hA4
  have hS : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), S.value x ∈ G.carrier :=
    BoundedGaugeConjugationLie.ofNode_mem G Q A4 hA4
  let u := PreparedPhysicalCoulombBranch.solution G hr Q.connection.four ha Q.lie hs3 hs2 S hS A hA hLie t₀
  have hV : ∀ᶠ t in 𝓝 t₀,
      t ∈ PreparedPhysicalCoulombBranch.parameterSet G hr Q.connection.four ha Q.lie hs3 hs2 S hS A hA hLie t₀ :=
    (PreparedPhysicalCoulombBranch.parameterSet_open G hr Q.connection.four ha Q.lie hs3 hs2 S hS A hA hLie t₀).mem_nhds
      (PreparedPhysicalCoulombBranch.base_parameterSet G hr Q.connection.four ha Q.lie hs3 hs2 S hS A hA hLie t₀)
  have hN := PreparedCoulombFluxMargin.eventually_norm_lt G hr Q.connection.four ha Q.lie hs3 hs2 S hS A hA hLie t₀ hstrict
  filter_upwards [hV,hN] with t ht hn
  have hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ (NonlinearCoulombWeakConstraint.gaugeFlux hr
        (Gauge.PreparedNodePerturbation.coefficient G hr A hA hLie t₀ Q hQ t) (u t).val.val)
        (SobolevTraceLinear.graphGradient w) = 0 := by
    intro w
    have hw := PreparedPhysicalCoulombBranch.solution_full_weak G hr Q.connection.four ha Q.lie hs3 hs2 S hS A hA hLie t₀ ht w
    rw [ParametricCoulombNeumann.gaugeFlux_eq] at hw
    exact hw
  have he : PreparedCoulombFluxMargin.flux G hr Q.connection.four ha Q.lie hs3 hs2 S hS A hA hLie t₀ t =
      CoulombFluxFour.gaugeFlux hr
        (Gauge.PreparedNodePerturbation.coefficient G hr A hA hLie t₀ Q hQ t) (u t).val.val :=
    PreparedCoulombFluxMargin.flux_eq G hr Q.connection.four ha Q.lie hs3 hs2 S hS A hA hLie t₀ t
  have hn' : ‖CoulombFluxFour.gaugeFlux hr
      (Gauge.PreparedNodePerturbation.coefficient G hr A hA hLie t₀ Q hQ t) (u t).val.val‖ ≤ ρ :=
    (congrArg norm he).symm.trans_le hn.le
  exact Gauge.PreparedNodePerturbation.admits G hr A hA hLie t₀ Q hQ t (u t) hz hn'

/-- Relative openness needs curvature bounds only on the given parameter
set, so no bound outside an interval is imposed in path applications. -/
theorem isOpen_admits_on (T : Set X)
    (hF : ∀ t ∈ T, ‖Gauge.PreparedNodePerturbation.curvature r A hA t‖ ≤
      CoulombRepresentativeStrictMargin.curvatureThreshold ρ) :
    IsOpen {t : T | SmallGaugeBranch.Admits G (0 : Domain) r ρ
      (Gauge.PreparedNodePerturbation.physical r A hA t.val)
      (Gauge.PreparedNodePerturbation.curvature r A hA t.val)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  exact (continuous_subtype_val.tendsto t).eventually
    (eventually_admits_at G hr ρ hρpos hρ A hA hLie t.val ht (hF t.val t.property))

theorem isOpen_admits
    (hF : ∀ t, ‖Gauge.PreparedNodePerturbation.curvature r A hA t‖ ≤
      CoulombRepresentativeStrictMargin.curvatureThreshold ρ) :
    IsOpen {t : X | SmallGaugeBranch.Admits G (0 : Domain) r ρ
      (Gauge.PreparedNodePerturbation.physical r A hA t)
      (Gauge.PreparedNodePerturbation.curvature r A hA t)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  exact eventually_admits_at G hr ρ hρpos hρ A hA hLie t ht (hF t)

end
end YangMillsUniqueness.Spatial.PreparedCoulombAdmitsOpen
