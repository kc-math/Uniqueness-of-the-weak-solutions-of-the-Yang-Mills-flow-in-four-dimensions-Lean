import YangMillsUniqueness.Spatial.BoundaryGaugePreparation
import YangMillsUniqueness.Spatial.SmoothLieNeumannData
import YangMillsUniqueness.Geometry.JointSmoothGaugeTransform
import YangMillsUniqueness.Geometry.SmoothGroupGaugeLie

/-!
# Actual prepared smooth physical families in the complete Neumann graph

Every jointly smooth proper-Lie-valued physical family is explicitly
prepared by the proved exponential gauge. The prepared coefficients are
jointly smooth, remain Lie valued, have zero normal component and retain
curvature energy. Their actual bounded coefficient/L3 divergence graph
data, and differences from any base parameter, vary continuously.
-/

namespace YangMillsUniqueness.Spatial.PreparedNeumannPath
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
variable {rank : ℕ} {r : ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem smooth_at_parameter (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => A z.1 z.2 i))
    (t : P) (i : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x => A t x i) :=
  (hA i).comp (contDiff_const.prodMk contDiff_id)

theorem prepared_joint_contDiff (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => A z.1 z.2 i)) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => BoundaryGaugePreparation.prepared r (A z.1) z.2 i) :=
  JointSmoothGaugeTransform.contDiff_coefficients A (fun t => BoundaryGaugePreparation.gauge r (A t))
    hA (BoundaryGaugePreparation.gauge_joint_contDiff A hA) i

theorem prepared_mem_lie (G : ClosedMatrixGroup rank) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (hLie : ∀ x i, A x i ∈ G.lie) (x : EuclideanFour) (i : Fin 4) :
    BoundaryGaugePreparation.prepared r A x i ∈ G.lie :=
  SmoothGroupGaugeLie.transformed_mem G A (BoundaryGaugePreparation.gauge r A) hLie
    ((BoundaryGaugePreparation.gauge_contDiff A hA).differentiable (by simp))
    (BoundaryGaugePreparation.gauge_mem G A hLie) x i

def data (G : ClosedMatrixGroup rank) (hr : 0 < r) (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => A z.1 z.2 i))
    (hLie : ∀ t x i, A t x i ∈ G.lie) (t : P) : BoundedNeumannPerturbationGraph.LieSpace G hr :=
  SmoothLieNeumannData.ofSmooth G hr (BoundaryGaugePreparation.prepared r (A t))
    (fun i => (BoundaryGaugePreparation.prepared_contDiff (A t) (smooth_at_parameter A hA t) i).of_le (by simp))
    (fun _ hx => BoundaryGaugePreparation.prepared_normal_zero hr (A t) (smooth_at_parameter A hA t) hx)
    (fun x _ i => prepared_mem_lie G (A t) (smooth_at_parameter A hA t) (hLie t) x i)

theorem continuous_data (G : ClosedMatrixGroup rank) (hr : 0 < r) (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => A z.1 z.2 i))
    (hLie : ∀ t x i, A t x i ∈ G.lie) : Continuous (data G hr A hA hLie) := by
  have hc : Continuous (fun z : P × EuclideanFour =>
      WeakNormalBallGreen.coefficientField (BoundaryGaugePreparation.prepared r (A z.1)) z.2) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 => MatrixFiber rank)).comp
      (continuous_pi fun i => (prepared_joint_contDiff A hA i).continuous)
  have hd : Continuous (fun z : P × EuclideanFour =>
      CompactSupportHodge.divergence (BoundaryGaugePreparation.prepared r (A z.1)) z.2) :=
    (JointSmoothGaugeTransform.contDiff_divergence (fun t => BoundaryGaugePreparation.prepared r (A t))
      (prepared_joint_contDiff A hA)).continuous
  have hI : Continuous (fun z : P × closedBall (0 : EuclideanFour) r => (z.1,z.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hc' : Continuous (fun z : P × closedBall (0 : EuclideanFour) r =>
      WeakNormalBallGreen.coefficientField (BoundaryGaugePreparation.prepared r (A z.1)) z.2.val) := by
    change Continuous ((fun z : P × EuclideanFour =>
      WeakNormalBallGreen.coefficientField (BoundaryGaugePreparation.prepared r (A z.1)) z.2) ∘
      (fun z : P × closedBall (0 : EuclideanFour) r => (z.1,z.2.val)))
    exact hc.comp hI
  have hd' : Continuous (fun z : P × closedBall (0 : EuclideanFour) r =>
      CompactSupportHodge.divergence (BoundaryGaugePreparation.prepared r (A z.1)) z.2.val) := by
    change Continuous ((fun z : P × EuclideanFour =>
      CompactSupportHodge.divergence (BoundaryGaugePreparation.prepared r (A z.1)) z.2) ∘
      (fun z : P × closedBall (0 : EuclideanFour) r => (z.1,z.2.val)))
    exact hd.comp hI
  exact SmoothLieNeumannData.continuous_ofSmooth G hr
    (fun t => BoundaryGaugePreparation.prepared r (A t))
    (fun t i => (BoundaryGaugePreparation.prepared_contDiff (A t) (smooth_at_parameter A hA t) i).of_le (by simp))
    (fun t _ hx => BoundaryGaugePreparation.prepared_normal_zero hr (A t) (smooth_at_parameter A hA t) hx)
    (fun t x _ i => prepared_mem_lie G (A t) (smooth_at_parameter A hA t) (hLie t) x i)
    hc' hd'

def variation (G : ClosedMatrixGroup rank) (hr : 0 < r) (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => A z.1 z.2 i))
    (hLie : ∀ t x i, A t x i ∈ G.lie) (t₀ t : P) : BoundedNeumannPerturbationGraph.LieSpace G hr :=
  data G hr A hA hLie t-data G hr A hA hLie t₀

theorem continuous_variation (G : ClosedMatrixGroup rank) (hr : 0 < r) (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => A z.1 z.2 i))
    (hLie : ∀ t x i, A t x i ∈ G.lie) (t₀ : P) : Continuous (variation G hr A hA hLie t₀) :=
  (continuous_data G hr A hA hLie).sub continuous_const

@[simp] theorem variation_self (G : ClosedMatrixGroup rank) (hr : 0 < r) (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => A z.1 z.2 i))
    (hLie : ∀ t x i, A t x i ∈ G.lie) (t₀ : P) : variation G hr A hA hLie t₀ t₀=0 := sub_self _

end
end YangMillsUniqueness.Spatial.PreparedNeumannPath
