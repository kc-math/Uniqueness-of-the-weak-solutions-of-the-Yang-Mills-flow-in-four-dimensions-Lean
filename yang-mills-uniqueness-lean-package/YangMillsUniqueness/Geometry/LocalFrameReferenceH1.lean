import YangMillsUniqueness.Geometry.SmoothBundleFrame
import YangMillsUniqueness.Geometry.ReferenceCovariantH1

/-!
# Actual flat-reference connection in a changed smooth bundle frame

The coefficient is -dT*T inverse, constructed from the genuine bundle
transition. The full weak product rule proves that the target-covariant
derivative is T times the old derivative. Compact coefficient bounds
construct its L2 action. Adding the spatial Christoffel correction gives
a complete local metric-volume H1 energy by the earlier graph bounds.

This local flat reference is not silently identified with the separately
constructed partition reference on the entire bundle.
-/

namespace YangMillsUniqueness.Geometry.LocalFrameReferenceH1
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [MemTrivializationAtlas e] [MemTrivializationAtlas f] (p : M)
  (s : Patch p) (hK : MapsTo (chartAt Domain p).symm s.K (e.baseSet ∩ f.baseSet))

def coefficients (y : Domain) (i : Fin 4) : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  -(SmoothOperatorWeakProduct.derivative (SmoothBundleFrame.field e f p) y i).comp
    (SmoothBundleFrame.inverseField e f p y)

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem coefficients_continuousOn : ContinuousOn (coefficients e f p) (SmoothBundleFrame.source e f p) :=
  continuousOn_pi.mpr fun i =>
    (((SmoothBundleFrame.field_smooth e f p).continuousOn_fderiv_of_isOpen
      (SmoothBundleFrame.source_open e f p) (by simp)).clm_apply continuousOn_const).neg.clm_comp
        (SmoothBundleFrame.inverseField_smooth e f p).continuousOn

def targetL : Lp (CoefficientFiber rank) 2 (domainMeasure s.U) →L[ℝ] Lp (TensorFiber rank) 2 (domainMeasure s.U) :=
  CompactChartOperator.multiplyL (SmoothBundleFrame.window e f p s hK)
    (fun y => OneFormOperatorActions.lowerL (coefficients e f p y))
    (OneFormOperatorActions.continuous_lowerL.comp_continuousOn (coefficients_continuousOn e f p)) 2

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem targetL_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) :
    ∀ᵐ y ∂domainMeasure s.U, ∀ a i : Fin 4, targetL e f p s hK A y a i = coefficients e f p y i (A y a) := by
  filter_upwards [CompactChartOperator.multiply_ae (SmoothBundleFrame.window e f p s hK) _
    (OneFormOperatorActions.continuous_lowerL.comp_continuousOn (coefficients_continuousOn e f p)) 2 A] with y hy
  intro a i
  exact congrArg (fun D : TensorFiber rank => D a i) hy

def targetDerivative : OneFormH1Space.Space (rank := rank) s.U →L[ℝ] Lp (TensorFiber rank) 2 (domainMeasure s.U) :=
  OneFormH1Space.derivative s.U + (targetL e f p s hK).comp (OneFormH1Space.value s.U)

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem targetDerivative_covariance (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ y ∂domainMeasure s.U, ∀ a i : Fin 4,
      targetDerivative e f p s hK (SmoothBundleFrame.equivalence e f p s hK z) y a i =
        SmoothBundleFrame.field e f p y (OneFormH1Space.derivative s.U z y a i) := by
  let w := SmoothBundleFrame.equivalence e f p s hK z
  filter_upwards [Lp.coeFn_add (OneFormH1Space.derivative s.U w)
      (targetL e f p s hK (OneFormH1Space.value s.U w)),
    targetL_ae e f p s hK (OneFormH1Space.value s.U w),
    SmoothBundleFrame.derivative_ae e f p s hK z, SmoothBundleFrame.value_ae e f p s hK z]
    with y hs hB hD hA
  intro a i
  change (OneFormH1Space.derivative s.U w + targetL e f p s hK (OneFormH1Space.value s.U w)) y a i = _
  rw [hs]
  change OneFormH1Space.derivative s.U w y a i + targetL e f p s hK (OneFormH1Space.value s.U w) y a i = _
  rw [hB a i, show OneFormH1Space.derivative s.U w y a i = _ from hD a i,
    show OneFormH1Space.value s.U w y a = _ from hA a]
  simp only [coefficients, neg_apply, ContinuousLinearMap.comp_apply,
    SmoothBundleFrame.field, SmoothBundleFrame.inverseField, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  abel

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

theorem energy_complete (z : ℕ → OneFormH1Space.Space (rank := rank) s.U)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ReferenceCovariantH1.energy s (targetL e f p s hK) (z m - z n) < ε) :
    ∃ w : OneFormH1Space.Space (rank := rank) s.U,
      Tendsto (fun n => ReferenceCovariantH1.energy s (targetL e f p s hK) (z n - w)) atTop (𝓝 0) :=
  ReferenceCovariantH1.complete s (targetL e f p s hK) z hc

end
end YangMillsUniqueness.Geometry.LocalFrameReferenceH1
