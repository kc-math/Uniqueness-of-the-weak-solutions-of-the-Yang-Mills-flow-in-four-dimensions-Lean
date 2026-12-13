import YangMillsUniqueness.Geometry.CompactReferenceWeakH1

/-! Literal components of the completed weak covariant derivative,
retaining both the actual spatial Christoffel and target reference terms. -/

namespace YangMillsUniqueness.Geometry.WeakReferenceCovariantComponents
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : Patch p)

omit [T2Space M] [CompactSpace M] in
theorem christoffel_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) :
    ∀ᵐ y ∂domainMeasure s.U, ∀ a i : Fin 4,
      IntrinsicH1Space.christoffel s A y a i =
        ∑ k : Fin 4, MetricChristoffelCurvature.christoffel (metric p) y k i a • A y k := by
  filter_upwards [ChartCovariantL2.christoffelL_ae s.window (metric p) (ManifoldMetricCovariant.metric_c1 p)
    (fun _ hy => metric_posDef p hy) A] with y hy
  intro a i
  exact congrArg (fun D : TensorFiber rank => D a i) hy

variable {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas f]
  (hK : MapsTo (chartAt Domain p).symm s.K f.baseSet)

theorem covariant_eq_target_sub_christoffel (z : OneFormH1Space.Space (rank := rank) s.U) :
    CompactReferenceWeakH1.covariant f p s hK z =
      CompactReferenceWeakH1.targetDerivative f p s hK z -
        IntrinsicH1Space.christoffel s (OneFormH1Space.value s.U z) := by
  change (OneFormH1Space.derivative s.U z - IntrinsicH1Space.christoffel s (OneFormH1Space.value s.U z)) +
      CompactReferenceWeakH1.targetL f p s hK (OneFormH1Space.value s.U z) =
    (OneFormH1Space.derivative s.U z + CompactReferenceWeakH1.targetL f p s hK (OneFormH1Space.value s.U z)) -
      IntrinsicH1Space.christoffel s (OneFormH1Space.value s.U z)
  abel

theorem covariant_ae (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ y ∂domainMeasure s.U, ∀ a i : Fin 4,
      CompactReferenceWeakH1.covariant f p s hK z y a i =
        OneFormH1Space.derivative s.U z y a i -
          (∑ k : Fin 4, MetricChristoffelCurvature.christoffel (metric p) y k i a • OneFormH1Space.value s.U z y k) +
          CompactReferenceWeakH1.coefficients f p y i (OneFormH1Space.value s.U z y a) := by
  rw [covariant_eq_target_sub_christoffel]
  filter_upwards [Lp.coeFn_sub (CompactReferenceWeakH1.targetDerivative f p s hK z)
    (IntrinsicH1Space.christoffel s (OneFormH1Space.value s.U z)),
    CompactReferenceWeakH1.targetDerivative_ae f p s hK z, christoffel_ae s (OneFormH1Space.value s.U z)] with y hs hd hc
  intro a i
  rw [hs]
  change CompactReferenceWeakH1.targetDerivative f p s hK z y a i -
    IntrinsicH1Space.christoffel s (OneFormH1Space.value s.U z) y a i = _
  rw [hd a i, hc a i]
  abel

end
end YangMillsUniqueness.Geometry.WeakReferenceCovariantComponents
