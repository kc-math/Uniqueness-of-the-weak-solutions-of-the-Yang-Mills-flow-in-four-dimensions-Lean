import YangMillsUniqueness.Geometry.ManifoldIntrinsicEnergy
import YangMillsUniqueness.Geometry.FrameTraceComparison
import YangMillsUniqueness.Spatial.NonlinearChartMeasure

/-!
# Uniform intrinsic fiber norm comparisons on actual compact chart regions

The bounds are constructed compact suprema of the actual metric and
inverse-metric traces. They apply to every coefficient Hilbert space.
The patch has its genuine coordinate measure and identity chart window,
so later operator and weak-gradient constructions use the same domain.
-/

namespace YangMillsUniqueness.Geometry.IntrinsicMetricPatch
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial.WeakCoulombAlignment
open ManifoldTangentMetric ManifoldIntrinsicEnergy
open scoped Bundle ContDiff Topology BigOperators ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]

structure Patch (p : M) where
  K : Set Domain
  compact : IsCompact K
  nonempty : K.Nonempty
  compact_target : K ⊆ (chartAt Domain p).target
  U : Set Domain
  open_patch : IsOpen U
  patch_compact : U ⊆ K

namespace Patch
variable {p : M} (s : Patch p)

def window : Spatial.NonlinearChartMeasure.Window where
  chart := OpenPartialHomeomorph.ofSet (chartAt Domain p).target (chartAt Domain p).open_target
  smooth := contDiffOn_id
  inverse_smooth := contDiffOn_id
  K := s.K
  compact := s.compact
  nonempty := s.nonempty
  compact_source := s.compact_target
  U := s.U
  open_patch := s.open_patch
  patch_compact := s.patch_compact

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem patch_target : s.U ⊆ (chartAt Domain p).target := s.patch_compact.trans s.compact_target
instance finite_measure : IsFiniteMeasure (domainMeasure s.U) := s.window.source_finite

def trace (_s : Patch p) (y : Domain) : ℝ := ∑ i : Fin 4, metric p y i i
def inverseTrace (_s : Patch p) (y : Domain) : ℝ := ∑ i : Fin 4, (metric p y)⁻¹ i i
def traceBound : ℝ := max 1 (sSup (s.trace '' s.K))
def inverseTraceBound : ℝ := max 1 (sSup (s.inverseTrace '' s.K))

theorem traceBound_pos : 0 < s.traceBound := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
theorem inverseTraceBound_pos : 0 < s.inverseTraceBound := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

theorem inverse_continuousOn : ContinuousOn (fun y => (metric p y)⁻¹) (chartAt Domain p).target := by
  intro y hy
  have hi : ContinuousAt (Inv.inv : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ) (metric p y) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (metric_posDef p hy).det_pos.ne'
  exact hi.comp_continuousWithinAt (metric_continuousOn p y hy)

theorem trace_continuousOn : ContinuousOn s.trace (chartAt Domain p).target :=
  continuousOn_finsetSum Finset.univ (fun i _ =>
    continuousOn_pi.mp (continuousOn_pi.mp (metric_continuousOn p) i) i)

theorem inverseTrace_continuousOn : ContinuousOn s.inverseTrace (chartAt Domain p).target :=
  continuousOn_finsetSum Finset.univ (fun i _ =>
    continuousOn_pi.mp (continuousOn_pi.mp (inverse_continuousOn (p := p)) i) i)

theorem trace_le_bound {y : Domain} (hy : y ∈ s.K) : s.trace y ≤ s.traceBound :=
  (le_csSup (s.compact.image_of_continuousOn (s.trace_continuousOn.mono s.compact_target)).bddAbove
    (mem_image_of_mem _ hy)).trans (le_max_right _ _)

theorem inverseTrace_le_bound {y : Domain} (hy : y ∈ s.K) : s.inverseTrace y ≤ s.inverseTraceBound :=
  (le_csSup (s.compact.image_of_continuousOn (s.inverseTrace_continuousOn.mono s.compact_target)).bddAbove
    (mem_image_of_mem _ hy)).trans (le_max_right _ _)

local instance (x : M) : CompleteSpace (TangentSpace I x) := tangent_completeSpace x
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem one_lower {y : Domain} (hy : y ∈ s.K) (A : Fin 4 → V) :
    (∑ i : Fin 4, ‖A i‖ ^ 2) ≤ s.traceBound * oneNormSq p y A := by
  have h := FrameTraceComparison.one_lower (trivializationAt Domain (TangentSpace I) p)
    ((chartAt Domain p).map_target (s.compact_target hy)) (orthonormalFrame _) A
  rw [← one_intrinsic p (s.compact_target hy)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (s.trace_le_bound hy) (one_nonneg p (s.compact_target hy) A))

theorem one_upper {y : Domain} (hy : y ∈ s.K) (A : Fin 4 → V) :
    oneNormSq p y A ≤ s.inverseTraceBound * (∑ i : Fin 4, ‖A i‖ ^ 2) := by
  have h := FrameTraceComparison.one_upper (trivializationAt Domain (TangentSpace I) p)
    ((chartAt Domain p).map_target (s.compact_target hy)) (orthonormalFrame _) A
  rw [← one_intrinsic p (s.compact_target hy)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (s.inverseTrace_le_bound hy) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

theorem tensor_lower {y : Domain} (hy : y ∈ s.K) (F : Fin 4 → Fin 4 → V) :
    (∑ i : Fin 4, ∑ j : Fin 4, ‖F i j‖ ^ 2) ≤ s.traceBound ^ 2 * tensorNormSq p y F := by
  have h := FrameTraceComparison.tensor_lower (trivializationAt Domain (TangentSpace I) p)
    ((chartAt Domain p).map_target (s.compact_target hy)) (orthonormalFrame _) F
  rw [← tensor_intrinsic p (s.compact_target hy)] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (FrameTraceComparison.trace_nonneg _ _) (s.trace_le_bound hy) 2)
      (tensor_nonneg p (s.compact_target hy) F))

theorem tensor_upper {y : Domain} (hy : y ∈ s.K) (F : Fin 4 → Fin 4 → V) :
    tensorNormSq p y F ≤ s.inverseTraceBound ^ 2 * (∑ i : Fin 4, ∑ j : Fin 4, ‖F i j‖ ^ 2) := by
  have h := FrameTraceComparison.tensor_upper (trivializationAt Domain (TangentSpace I) p)
    ((chartAt Domain p).map_target (s.compact_target hy)) (orthonormalFrame _) F
  rw [← tensor_intrinsic p (s.compact_target hy)] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (FrameTraceComparison.inverseTrace_nonneg _ ((chartAt Domain p).map_target (s.compact_target hy)))
      (s.inverseTrace_le_bound hy) 2)
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))))

end Patch
end
end YangMillsUniqueness.Geometry.IntrinsicMetricPatch
