import YangMillsUniqueness.Geometry.CompactReferenceWeakH1
import YangMillsUniqueness.Geometry.BundleAtlasH1Space
import Mathlib.Data.Finset.Max

/-!
# Complete finite-atlas energy for the actual constructed reference

Every local target term is the actual compact partition connection.
The finite family of its L2 weak derivatives is a bounded map on the
complete compatible atlas. Genuine compact metric-volume bounds give
positive uniform energy constants and Cauchy completeness.

This finite-atlas energy is not yet identified with a single global
intrinsic integral; that requires spatial derivative tensor covariance.
-/

namespace YangMillsUniqueness.Geometry.ReferenceAtlasEnergy
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch BundleAtlasH1Space
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  {ι : Type*} [Fintype ι] [Nonempty ι] (centers : ι → M) (patches : ∀ i, Patch (centers i))
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [∀ i, MemTrivializationAtlas (frames i)]
  (hK : ∀ i, MapsTo (chartAt Domain (centers i)).symm (patches i).K (frames i).baseSet)

def localTarget (i : ι) := CompactReferenceWeakH1.targetL (frames i) (centers i) (patches i) (hK i)
def localDerivative (i : ι) : Space centers patches frames →L[ℝ]
    Lp (TensorFiber rank) 2 (domainMeasure (patches i).U) :=
  (CompactReferenceWeakH1.covariant (frames i) (centers i) (patches i) (hK i)).comp
    (localValue centers patches frames i)

private def derivativeLinear : Space centers patches frames →ₗ[ℝ]
    PiLp 2 (fun i : ι => Lp (TensorFiber rank) 2 (domainMeasure (patches i).U)) where
  toFun z := WithLp.toLp 2 (fun i => localDerivative centers patches frames hK i z)
  map_add' z w := by
    apply PiLp.ext
    intro i
    exact map_add (localDerivative centers patches frames hK i) z w
  map_smul' c z := by
    apply PiLp.ext
    intro i
    exact map_smul (localDerivative centers patches frames hK i) c z

def derivative : Space centers patches frames →L[ℝ]
    PiLp 2 (fun i : ι => Lp (TensorFiber rank) 2 (domainMeasure (patches i).U)) :=
  { derivativeLinear centers patches frames hK with
    cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (localDerivative centers patches frames hK i).continuous) }

def energy (z : Space centers patches frames) : ℝ :=
  ∑ i : ι, ReferenceCovariantH1.energy (patches i) (localTarget centers patches frames hK i)
    (localValue centers patches frames i z)

theorem exists_uniform_bounds : ∃ l U : ℝ, 0 < l ∧ 0 < U ∧ ∀ z : Space centers patches frames,
    l * ‖z‖ ^ 2 ≤ energy centers patches frames hK z ∧ energy centers patches frames hK z ≤ U * ‖z‖ ^ 2 := by
  classical
  let lo := fun i => ReferenceCovariantH1.lower (patches i) (localTarget centers patches frames hK i)
  let up := fun i => ReferenceCovariantH1.upper (patches i) (localTarget centers patches frames hK i)
  obtain ⟨imin, _, hmin⟩ := Finset.univ.exists_min_image lo Finset.univ_nonempty
  obtain ⟨imax, _, hmax⟩ := Finset.univ.exists_max_image up Finset.univ_nonempty
  have hu : 0 < up imax := by
    apply mul_pos
    · exact (mul_pos (patches imax).densityUpper_pos (patches imax).inverseTraceBound_pos).trans_le (le_max_left _ _)
    · exact SobolevGraphEnergy.graphFactor_pos _
  refine ⟨lo imin, up imax, ReferenceCovariantH1.lower_pos _ _, hu, fun z => ?_⟩
  rw [BundleAtlasH1Space.norm_sq centers patches frames z]
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_right (hmin i (Finset.mem_univ i)) (sq_nonneg _)).trans
        (ReferenceCovariantH1.energy_bounds (patches i) (localTarget centers patches frames hK i)
          (localValue centers patches frames i z)).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (ReferenceCovariantH1.energy_bounds (patches i) (localTarget centers patches frames hK i)
        (localValue centers patches frames i z)).2.trans
          (mul_le_mul_of_nonneg_right (hmax i (Finset.mem_univ i)) (sq_nonneg _))

theorem complete (z : ℕ → Space centers patches frames)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, energy centers patches frames hK (z m - z n) < ε) :
    ∃ w : Space centers patches frames, Tendsto (fun n => energy centers patches frames hK (z n - w)) atTop (𝓝 0) := by
  obtain ⟨l, U, hl, _hU, hb⟩ := exists_uniform_bounds centers patches frames hK
  exact CompleteEnergySpace.complete (energy centers patches frames hK) hl hb z hc

end
end YangMillsUniqueness.Geometry.ReferenceAtlasEnergy
