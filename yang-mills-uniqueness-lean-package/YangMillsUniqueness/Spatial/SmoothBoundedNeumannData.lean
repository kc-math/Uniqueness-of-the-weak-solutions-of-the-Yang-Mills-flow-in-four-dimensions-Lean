import YangMillsUniqueness.Spatial.BoundedNeumannPerturbationGraph
import YangMillsUniqueness.Geometry.WeakNormalBallGreen
import YangMillsUniqueness.Analysis.ContinuousBallLp

/-!
# Actual smooth physical data enter the bounded Neumann graph continuously

The genuine coefficient and its classical divergence construct Linfinity
and L3 classes on the ball. The proved full weak Green formula gives the
graph identity, including boundary tests. Joint C1 data give continuity
in the actual graph norm. The zero radial normal condition is explicit;
no preparation of a general physical connection is assumed or asserted.
-/

namespace YangMillsUniqueness.Spatial.SmoothBoundedNeumannData
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment CoordinateCurvature
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

theorem continuous_coefficient (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) :
    Continuous (WeakNormalBallGreen.coefficientField A) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 4 => MatrixFiber rank)).comp
    (continuous_pi fun i => (hA i).continuous)

theorem continuous_divergence (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) :
    Continuous (CompactSupportHodge.divergence A) :=
  continuous_finsetSum _ fun i _ => ((hA i).continuous_fderiv (by simp)).clm_apply continuous_const

theorem continuous_memLp (p : ℝ≥0∞) {V : Type*} [NormedAddCommGroup V]
    {f : Domain → V} (hf : Continuous f) : MemLp f p (domainMeasure (ball (0 : Domain) r)) :=
  (CoordinateCurvature.memLp_restrict_compact f hf (closedBall 0 r) (isCompact_closedBall 0 r) p).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

def coefficient (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) :
    BoundedNeumannPerturbationGraph.Coefficient rank r :=
  (continuous_memLp ∞ (continuous_coefficient A hA)).toLp (WeakNormalBallGreen.coefficientField A)
def source (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) :
    NeumannPerturbationGraph.Source rank r :=
  (continuous_memLp 3 (continuous_divergence A hA)).toLp (CompactSupportHodge.divergence A)

theorem coefficient_ae (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) :
    coefficient (r := r) A hA =ᵐ[domainMeasure (ball (0 : Domain) r)] WeakNormalBallGreen.coefficientField A :=
  MemLp.coeFn_toLp _
theorem source_ae (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) :
    source (r := r) A hA =ᵐ[domainMeasure (ball (0 : Domain) r)] CompactSupportHodge.divergence A :=
  MemLp.coeFn_toLp _

theorem variational (hr : 0 < r) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (hν : ∀ x ∈ sphere (0 : Domain) r, NormalBallCurrent.normalContraction 0 A x=0)
    (w : SobolevTraceLinear.Space rank (0 : Domain) r) :
    inner ℝ (FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r))
        (FiniteMeasureTop.lower (domainMeasure (ball (0 : Domain) r)) 4 (coefficient A hA)))
      (SobolevTraceLinear.graphGradient w) =
    -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (source A hA))
      (SobolevTraceLinear.graphValue w) := by
  have hg := WeakNormalBallGreen.integral_inner_divergence 0 hr A hA hν
    (SobolevTraceLinear.graphValue w) (SobolevTraceLinear.graphGradient w) (SobolevTraceLinear.weak_gradient w)
  have hleft : inner ℝ (FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r))
        (FiniteMeasureTop.lower (domainMeasure (ball (0 : Domain) r)) 4 (coefficient A hA)))
      (SobolevTraceLinear.graphGradient w) =
      ∫ x in ball (0 : Domain) r, inner ℝ (WeakNormalBallGreen.coefficientField A x) (SobolevTraceLinear.graphGradient w x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [FiniteMeasureLp.fourToTwo_ae (domainMeasure (ball (0 : Domain) r))
        (FiniteMeasureTop.lower (domainMeasure (ball (0 : Domain) r)) 4 (coefficient A hA)),
      FiniteMeasureTop.lower_ae (domainMeasure (ball (0 : Domain) r)) 4 (coefficient A hA),coefficient_ae A hA]
      with x hl ht ha
    rw [hl,ht,ha]
  have hright : inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (source A hA))
      (SobolevTraceLinear.graphValue w) =
      ∫ x in ball (0 : Domain) r, inner ℝ (SobolevTraceLinear.graphValue w x) (CompactSupportHodge.divergence A x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r)) (source A hA),source_ae A hA]
      with x hl ha
    rw [hl,ha,real_inner_comm]
  rw [hleft,hright]
  linarith

def ofSmooth (hr : 0 < r) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (hν : ∀ x ∈ sphere (0 : Domain) r, NormalBallCurrent.normalContraction 0 A x=0) :
    BoundedNeumannPerturbationGraph.Space rank hr :=
  BoundedNeumannPerturbationGraph.ofPair hr (coefficient A hA) (source A hA) (variational hr A hA hν)

theorem continuous_ofSmooth {X : Type*} [TopologicalSpace X] (hr : 0 < r)
    (A : X → MatrixConnection rank) (hA : ∀ t i, ContDiff ℝ 1 (fun x => A t x i))
    (hν : ∀ t x, x ∈ sphere (0 : Domain) r → NormalBallCurrent.normalContraction 0 (A t) x=0)
    (hc : Continuous (fun z : X × closedBall (0 : Domain) r => WeakNormalBallGreen.coefficientField (A z.1) z.2.val))
    (hd : Continuous (fun z : X × closedBall (0 : Domain) r => CompactSupportHodge.divergence (A z.1) z.2.val)) :
    Continuous (fun t => ofSmooth hr (A t) (hA t) (hν t)) := by
  apply Continuous.subtype_mk
  exact (ContinuousBallLp.continuous_of_ae_eq 0 r _ hc (fun t => coefficient (A t) (hA t))
    (fun t => coefficient_ae (A t) (hA t))).prodMk
      (ContinuousBallLp.continuous_of_ae_eq 0 r _ hd (fun t => source (A t) (hA t))
        (fun t => source_ae (A t) (hA t)))

end
end YangMillsUniqueness.Spatial.SmoothBoundedNeumannData
