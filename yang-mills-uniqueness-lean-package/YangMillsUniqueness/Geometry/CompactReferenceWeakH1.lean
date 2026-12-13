import YangMillsUniqueness.Geometry.PartitionReferenceCoefficients
import YangMillsUniqueness.Geometry.CompactReferenceDerivative

/-!
# The constructed compact-bundle reference on completed local weak spaces

The coefficient is obtained from the very same finite cover, partition,
and flat derivatives as CompactReferenceDerivative. Its bounded L2 action
defines a continuous operator on the complete weak one-form graph.
It agrees with that global smooth reference when applied to the actual
component sections. The metric-volume covariant graph energy is complete.

Global gluing of these derivative tensors and intrinsic target metric
compatibility remain separate geometric identifications.
-/

namespace YangMillsUniqueness.Geometry.CompactReferenceWeakH1
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas f] (p : M)

def coefficients (y : Domain) (i : Fin 4) : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  PartitionReferenceCoefficients.coefficients (CompactBundleCover.frames (rank := rank) (E := E))
    (CompactReferenceDerivative.partition (rank := rank) (E := E)) f p y i

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem coefficients_continuousOn : ContinuousOn (coefficients f p) (SmoothBundleFrame.source f f p) :=
  PartitionReferenceCoefficients.coefficients_continuousOn _ _
    (CompactReferenceDerivative.partition_frames (rank := rank) (E := E)) f p

theorem reference_coordinates {t : ∀ x, E x} (ht : BundleFlatDerivative.Smooth (rank := rank) t)
    {y : Domain} (hy : y ∈ SmoothBundleFrame.source f f p) (i : Fin 4) :
    f.continuousLinearMapAt ℝ ((chartAt Domain p).symm y)
      (CompactReferenceDerivative.derivative (rank := rank) t ((chartAt Domain p).symm y)
        (frame p ((chartAt Domain p).symm y) i)) =
      fderiv ℝ (fun z => BundleFlatDerivative.coordinates f t ((chartAt Domain p).symm z)) y
        (EuclideanSpace.single i 1) +
      coefficients f p y i (BundleFlatDerivative.coordinates f t ((chartAt Domain p).symm y)) :=
  PartitionReferenceCoefficients.derivative_coordinates _ _
    (CompactReferenceDerivative.partition_frames (rank := rank) (E := E)) f p ht hy i

variable (s : Patch p) (hK : MapsTo (chartAt Domain p).symm s.K f.baseSet)

def window : NonlinearChartMeasure.Window :=
  SmoothBundleFrame.window f f p s (fun _ hy => ⟨hK hy, hK hy⟩)

def targetL : Lp (CoefficientFiber rank) 2 (domainMeasure s.U) →L[ℝ] Lp (TensorFiber rank) 2 (domainMeasure s.U) :=
  CompactChartOperator.multiplyL (window f p s hK)
    (fun y => OneFormOperatorActions.lowerL (coefficients f p y))
    (OneFormOperatorActions.continuous_lowerL.comp_continuousOn (coefficients_continuousOn f p)) 2

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem targetL_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) :
    ∀ᵐ y ∂domainMeasure s.U, ∀ a i : Fin 4, targetL f p s hK A y a i = coefficients f p y i (A y a) := by
  filter_upwards [CompactChartOperator.multiply_ae (window f p s hK) _
    (OneFormOperatorActions.continuous_lowerL.comp_continuousOn (coefficients_continuousOn f p)) 2 A] with y hy
  intro a i
  exact congrArg (fun D : TensorFiber rank => D a i) hy

def targetDerivative : OneFormH1Space.Space (rank := rank) s.U →L[ℝ] Lp (TensorFiber rank) 2 (domainMeasure s.U) :=
  OneFormH1Space.derivative s.U + (targetL f p s hK).comp (OneFormH1Space.value s.U)

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem targetDerivative_ae (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ y ∂domainMeasure s.U, ∀ a i : Fin 4, targetDerivative f p s hK z y a i =
      OneFormH1Space.derivative s.U z y a i + coefficients f p y i (OneFormH1Space.value s.U z y a) := by
  filter_upwards [Lp.coeFn_add (OneFormH1Space.derivative s.U z) (targetL f p s hK (OneFormH1Space.value s.U z)),
    targetL_ae f p s hK (OneFormH1Space.value s.U z)] with y hs hB
  intro a i
  change (OneFormH1Space.derivative s.U z + targetL f p s hK (OneFormH1Space.value s.U z)) y a i = _
  rw [hs]
  change OneFormH1Space.derivative s.U z y a i + targetL f p s hK (OneFormH1Space.value s.U z) y a i = _
  rw [hB a i]

theorem smooth_identification (z : OneFormH1Space.Space (rank := rank) s.U)
    (t : Fin 4 → ∀ x, E x) (ht : ∀ a, BundleFlatDerivative.Smooth (rank := rank) (t a))
    (hA : ∀ᵐ y ∂domainMeasure s.U, ∀ a, OneFormH1Space.value s.U z y a =
      BundleFlatDerivative.coordinates f (t a) ((chartAt Domain p).symm y))
    (hD : ∀ᵐ y ∂domainMeasure s.U, ∀ a i, OneFormH1Space.derivative s.U z y a i =
      fderiv ℝ (fun v => BundleFlatDerivative.coordinates f (t a) ((chartAt Domain p).symm v)) y
        (EuclideanSpace.single i 1)) :
    ∀ᵐ y ∂domainMeasure s.U, ∀ a i, targetDerivative f p s hK z y a i =
      f.continuousLinearMapAt ℝ ((chartAt Domain p).symm y)
        (CompactReferenceDerivative.derivative (rank := rank) (t a) ((chartAt Domain p).symm y)
          (frame p ((chartAt Domain p).symm y) i)) := by
  filter_upwards [targetDerivative_ae f p s hK z, hA, hD, ae_restrict_mem s.open_patch.measurableSet]
    with y hB ha hd hy
  intro a i
  rw [hB a i, ha a, hd a i]
  exact (reference_coordinates f p (ht a) ((window f p s hK).patch_source hy) i).symm

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem targetDerivative_tendsto {κ : Type*} {l : Filter κ}
    {z : κ → OneFormH1Space.Space (rank := rank) s.U} {z₀ : OneFormH1Space.Space (rank := rank) s.U}
    (hz : Tendsto z l (𝓝 z₀)) : Tendsto (fun n => targetDerivative f p s hK (z n)) l
      (𝓝 (targetDerivative f p s hK z₀)) :=
  ((targetDerivative f p s hK).continuous.tendsto z₀).comp hz

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

def covariant : OneFormH1Space.Space (rank := rank) s.U →L[ℝ] Lp (TensorFiber rank) 2 (domainMeasure s.U) :=
  ReferenceCovariantH1.covariant s (targetL f p s hK)

theorem energy_complete (z : ℕ → OneFormH1Space.Space (rank := rank) s.U)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ReferenceCovariantH1.energy s (targetL f p s hK) (z m - z n) < ε) :
    ∃ w : OneFormH1Space.Space (rank := rank) s.U,
      Tendsto (fun n => ReferenceCovariantH1.energy s (targetL f p s hK) (z n - w)) atTop (𝓝 0) :=
  ReferenceCovariantH1.complete s (targetL f p s hK) z hc

end
end YangMillsUniqueness.Geometry.CompactReferenceWeakH1
