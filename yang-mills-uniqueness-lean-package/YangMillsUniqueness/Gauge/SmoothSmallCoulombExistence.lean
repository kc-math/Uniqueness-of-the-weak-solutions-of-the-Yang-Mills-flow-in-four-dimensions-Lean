import YangMillsUniqueness.Spatial.PreparedCoulombAdmitsOpen
import YangMillsUniqueness.Spatial.PreparedDilationData
import YangMillsUniqueness.Gauge.SmallGaugeContinuityPath
import YangMillsUniqueness.Gauge.SmoothGaugeAdmitsTransfer
import YangMillsUniqueness.Spatial.SmallGaugeDensity

/-!
# Actual small-curvature Coulomb gauge existence for smooth physical data

The explicitly prepared dilation path has constructed physical values,
curvature and local Coulomb nodes. Actual compactness gives closedness;
the proved local chart and strict margin give openness. Connectedness
and the actual endpoint gauge transfer complete existence. Thresholds
are explicit positive constants for the chosen radius and matrix rank.
Radius-uniform rescaling and curved/bundle transfer are separate tasks.
-/

namespace YangMillsUniqueness.Gauge.SmoothSmallCoulombExistence
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment CoulombBallSobolev
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (G : ClosedMatrixGroup rank) (hr : 0 < r)

theorem admits (ρ : ℝ) (hρpos : 0 < ρ) (hρ : ρ≤CoulombChartSmallness.threshold rank hr)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (hLie : ∀ x i, A x i ∈ G.lie)
    (hF : ‖SmoothConnectionGauge.curvatureLp 0 r A hA‖≤CoulombRepresentativeStrictMargin.curvatureThreshold ρ) :
    SmallGaugeBranch.Admits G (0 : Domain) r ρ (SmoothConnectionGauge.valueLp 0 r A hA)
      (SmoothConnectionGauge.curvatureLp 0 r A hA) := by
  have habsorb : 8*criticalConstant*ρ≤1 :=
    (CoulombChartSmallness.bounds_of_norm_le rank hr hρ 0 (by simpa only [norm_zero] using hρpos.le)).2.2
  have hzero : SmallGaugeBranch.Admits G (0 : Domain) r ρ
      (PreparedDilationData.value A hA r 0) (PreparedDilationData.curvature A hA r 0) := by
    rw [PreparedDilationData.value_zero,PreparedDilationData.curvature_zero]
    exact SmallGaugeZero.admits_zero G hρpos.le
  have hlocal : ∀ t ∈ Icc (0 : ℝ) 1,
      SmallGaugeBranch.Admits G (0 : Domain) r ρ (PreparedDilationData.value A hA r t)
        (PreparedDilationData.curvature A hA r t) →
      ∀ᶠ s in 𝓝 t, SmallGaugeBranch.Admits G (0 : Domain) r ρ (PreparedDilationData.value A hA r s)
        (PreparedDilationData.curvature A hA r s) := by
    intro t ht hb
    have hbound : ‖PreparedDilationData.curvature A hA r t‖≤CoulombRepresentativeStrictMargin.curvatureThreshold ρ :=
      (PreparedDilationData.norm_curvature_le G hr.le A hA hLie ht).trans hF
    exact PreparedCoulombAdmitsOpen.eventually_admits_at G hr ρ hρpos hρ
      (PreparedDilationData.dilation A) (PreparedDilationData.dilation_joint_contDiff A hA)
      (PreparedDilationData.dilation_mem_lie G A hLie) t hb hbound
  have hall := SmallGaugeContinuityPath.all_parameters_of_eventual hr habsorb
    (PreparedDilationData.value A hA r) (PreparedDilationData.curvature A hA r)
    (PreparedDilationData.continuous_value A hA r) (PreparedDilationData.continuous_curvature A hA r) hzero hlocal
  have h1 := hall 1 ⟨zero_le_one,le_rfl⟩
  have hvalue : PreparedDilationData.value A hA r 1=
      SmoothConnectionGauge.valueLp 0 r (BoundaryGaugePreparation.prepared r A)
        (BoundaryGaugePreparation.prepared_contDiff A hA) := by
    apply Lp.ext
    filter_upwards [PreparedDilationData.value_ae A hA r 1,
      SmoothConnectionGauge.valueLp_ae 0 r (BoundaryGaugePreparation.prepared r A)
        (BoundaryGaugePreparation.prepared_contDiff A hA)] with x hd hs
    exact hd.trans (by rw [PreparedDilationData.family_one]; exact hs.symm)
  rw [hvalue] at h1
  exact SmoothGaugeAdmitsTransfer.prepared_transfer G hr A hA hLie _ h1

def rho : ℝ := CoulombChartSmallness.threshold rank hr
def epsilon : ℝ := CoulombRepresentativeStrictMargin.curvatureThreshold (rho (rank := rank) hr)

theorem rho_pos : 0<rho (rank := rank) hr := CoulombChartSmallness.threshold_pos rank hr
theorem epsilon_pos : 0<epsilon (rank := rank) hr :=
  CoulombRepresentativeStrictMargin.curvatureThreshold_pos (rho_pos hr)

theorem smoothExistence : SmallGaugeDensity.SmoothExistence G (0 : Domain) r
    (rho (rank := rank) hr) (epsilon (rank := rank) hr) := by
  intro A hA hLie hF
  exact admits G hr _ (rho_pos hr) le_rfl A hA hLie hF.le

end
end YangMillsUniqueness.Gauge.SmoothSmallCoulombExistence
