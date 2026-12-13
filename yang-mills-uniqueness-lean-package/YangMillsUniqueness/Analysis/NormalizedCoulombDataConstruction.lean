import YangMillsUniqueness.Analysis.NormalizedCoulombConstruction
import YangMillsUniqueness.Analysis.UniformCoulombTimeGrid
import YangMillsUniqueness.Gauge.NormalizedNodeSequence
import YangMillsUniqueness.Spatial.SmallGaugeBranch

/-!
# Constructed normalized Coulomb time data from actual static nodes

Explicit uniform partitions, actual static admissible witnesses and the
proved recursive minimizing rotations construct every field of Data.
The prescribed initial node is retained exactly. Endpoint clamping makes
all natural samples legitimate while the required finite grids have
their exact terminal time and vanishing mesh. No minimizing constants,
increment stability or limiting gauge path are supplied as assumptions.
-/

namespace YangMillsUniqueness.NormalizedCoulombConstruction
noncomputable section
open MeasureTheory Geometry Spatial Filter Set Metric
open WeakCoulombAlignment DiscreteRelativeGenerator SmallCoulombClosure HilbertCurvature
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank}
local notation "μₓ" => domainMeasure (ball c r)

/-- All normalized discrete construction data are constructed from
actual static admissibility and the prescribed admissible initial node. -/
def Data.ofAdmits (hr : 0 < r) (hT : 0 < T)
    (A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 μₓ))
    (F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 μₓ))
    (hadmits : ∀ t, SmallGaugeBranch.Admits G c r ρ (A t) (F t))
    (P₀ : Node G c r)
    (hphysical : P₀.physical = A ⟨0,le_rfl,hT.le⟩)
    (hcurvature : P₀.connection.curvature = Gauge.TensorCurvatureTransfer.conjugate P₀.gauge.val
      (F ⟨0,le_rfl,hT.le⟩) P₀.orthogonal.property)
    (hsmall : ‖P₀.connection.four‖ ≤ ρ) : Data G c r T ρ hT A F P₀.gauge.val := by
  classical
  let pick : Icc (0 : ℝ) T → Node G c r := fun t => Classical.choose (hadmits t)
  have hpick_physical (t : Icc (0 : ℝ) T) : (pick t).physical = A t :=
    (Classical.choose_spec (hadmits t)).1
  have hpick_small (t : Icc (0 : ℝ) T) : ‖(pick t).connection.four‖ ≤ ρ :=
    (Classical.choose_spec (hadmits t)).2.1
  have hpick_curvature (t : Icc (0 : ℝ) T) :
      (pick t).connection.curvature = Gauge.TensorCurvatureTransfer.conjugate (pick t).gauge.val
        (F t) (pick t).orthogonal.property :=
    (Classical.choose_spec (hadmits t)).2.2
  let raw : ℕ → ℕ → Node G c r := fun m j =>
    if j=0 then P₀ else pick (projIcc 0 T hT.le (UniformCoulombTimeGrid.time T m j))
  have hraw_zero (m : ℕ) : raw m 0=P₀ := by simp only [raw,ite_eq_left rfl]
  have hA_zero (m : ℕ) :
      ContinuousTimeLpTest.clamped hT.le A (UniformCoulombTimeGrid.time T m 0) = A ⟨0,le_rfl,hT.le⟩ := by
    rw [UniformCoulombTimeGrid.start,ContinuousTimeLpTest.clamped,projIcc_of_mem hT.le ⟨le_rfl,hT.le⟩]
  have hF_zero (m : ℕ) :
      ContinuousTimeLpTest.clamped hT.le F (UniformCoulombTimeGrid.time T m 0) = F ⟨0,le_rfl,hT.le⟩ := by
    rw [UniformCoulombTimeGrid.start,ContinuousTimeLpTest.clamped,projIcc_of_mem hT.le ⟨le_rfl,hT.le⟩]
  have hraw_physical (m j : ℕ) : (raw m j).physical =
      ContinuousTimeLpTest.clamped hT.le A (UniformCoulombTimeGrid.time T m j) := by
    by_cases hj : j=0
    · subst j
      rw [hraw_zero,hA_zero]
      exact hphysical
    · simpa only [raw,ite_eq_right hj,ContinuousTimeLpTest.clamped] using
        hpick_physical (projIcc 0 T hT.le (UniformCoulombTimeGrid.time T m j))
  have hraw_small (m j : ℕ) : ‖(raw m j).connection.four‖ ≤ ρ := by
    by_cases hj : j=0
    · subst j
      rw [hraw_zero]
      exact hsmall
    · simpa only [raw,ite_eq_right hj] using
        hpick_small (projIcc 0 T hT.le (UniformCoulombTimeGrid.time T m j))
  have hraw_curvature (m j : ℕ) : (raw m j).connection.curvature =
      Gauge.TensorCurvatureTransfer.conjugate (raw m j).gauge.val
        (ContinuousTimeLpTest.clamped hT.le F (UniformCoulombTimeGrid.time T m j))
        (raw m j).orthogonal.property := by
    by_cases hj : j=0
    · subst j
      rw [hraw_zero,hF_zero]
      exact hcurvature
    · simpa only [raw,ite_eq_right hj,ContinuousTimeLpTest.clamped] using
        hpick_curvature (projIcc 0 T hT.le (UniformCoulombTimeGrid.time T m j))
  refine {
    time := UniformCoulombTimeGrid.time T
    node := fun m => Gauge.NormalizedNodeSequence.seq hr (raw m)
    count := UniformCoulombTimeGrid.count
    strict := UniformCoulombTimeGrid.strict hT
    start := UniformCoulombTimeGrid.start T
    finish := UniformCoulombTimeGrid.finish T
    mesh := UniformCoulombTimeGrid.mesh T
    mesh_bound := UniformCoulombTimeGrid.mesh_bound T
    mesh_zero := UniformCoulombTimeGrid.mesh_zero T
    physical := ?_
    curvature := ?_
    small := ?_
    minimizing := ?_
    initial := ?_ }
  · intro m j _hj
    exact (Gauge.NormalizedNodeSequence.seq_physical hr (raw m) j).trans (hraw_physical m j)
  · intro m j _hj
    exact Gauge.NormalizedNodeSequence.seq_covariance hr (raw m)
      (fun j => ContinuousTimeLpTest.clamped hT.le F (UniformCoulombTimeGrid.time T m j))
      (hraw_curvature m) j
  · intro m j _hj
    exact (Gauge.NormalizedNodeSequence.seq_four_norm hr (raw m) j).trans_le (hraw_small m j)
  · intro m j _hj
    exact Gauge.NormalizedNodeSequence.seq_minimizing hr (raw m) j
  · intro m
    exact congrArg (fun P : Node G c r => P.gauge.val)
      ((Gauge.NormalizedNodeSequence.seq_zero hr (raw m)).trans (hraw_zero m))

end
end YangMillsUniqueness.NormalizedCoulombConstruction
