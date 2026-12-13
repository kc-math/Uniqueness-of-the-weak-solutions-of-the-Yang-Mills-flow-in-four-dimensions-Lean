import YangMillsUniqueness.Geometry.MetricCurvatureSecondTrace

/-! Exact curl and divergence data for the actual first curvature
derivative, viewed componentwise as a matrix-valued one-form. Every
curvature-slot Christoffel term is retained; no norm/PDE law is assumed. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureDerivativeHodgeData
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric CoordinateCovariant
open MetricCurvatureNoether MetricOneFormWeitzenbock MetricCurvatureSecondTrace
open MetricChristoffelCurvature MetricTensorCovariantCommutation
open scoped Bundle Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace EuclideanFour M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)]
  (p : M) (A : MatrixConnection rank)

def field (i j : Fin 4) : MatrixConnection rank := fun x n => derivativeCurvature (metric p) A x n i j

def curvatureSlotCorrection (i j : Fin 4) (x : EuclideanFour) (m n : Fin 4) : MatrixFiber rank :=
  (∑ l : Fin 4, christoffel (metric p) x l m i • field p A l j x n) +
    ∑ l : Fin 4, christoffel (metric p) x l m j • field p A i l x n

def traceCorrection (i j : Fin 4) (x : EuclideanFour) : MatrixFiber rank :=
  ∑ m : Fin 4, ∑ n : Fin 4, (metric p x)⁻¹ m n • curvatureSlotCorrection p A i j x m n

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem oneDerivative_eq_second_add (i j : Fin 4) (x : EuclideanFour) (m n : Fin 4) :
    oneDerivative (metric p) A (field p A i j) x m n =
      NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m + curvatureSlotCorrection p A i j x m n := by
  simp only [oneDerivative, field, NodeIntrinsicCurvatureDerivative.secondSource, curvatureSlotCorrection]
  abel

theorem source_commutation_at {x : EuclideanFour} (hx : x ∈ (chartAt EuclideanFour p).target)
    (hA : ∀ a, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y a) x) (m n i j : Fin 4) :
    NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m -
      NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j m n =
      ⁅CoordinateCurvature.curvature A x m n, CoordinateCurvature.curvature A x i j⁆ -
        ∑ a : Pair, backgroundCurvature (MetricTensorCovariantCommutation.background p) x m n (i,j) a •
          CoordinateCurvature.curvature A x a.1 a.2 := by
  have hs : (∑ l : Fin 4, christoffel (metric p) x l m n • derivativeCurvature (metric p) A x l i j) =
      ∑ l : Fin 4, christoffel (metric p) x l n m • derivativeCurvature (metric p) A x l i j :=
    Finset.sum_congr rfl (fun l _ => congrArg (fun c : ℝ => c • derivativeCurvature (metric p) A x l i j)
      (MetricTensorCovariantCommutation.christoffel_symmetric p x l m n))
  rw [← second_source_eq p A x m n i j, ← second_source_eq p A x n m i j, hs, sub_sub_sub_cancel_right]
  exact background_commutation_at A hA (MetricTensorCovariantCommutation.background p) (curvatureFields A)
    (fun a => curvature_smoothAt A hA a.1 a.2) (background_differentiable p hx) m n (i,j)

theorem exterior_eq_curvature {x : EuclideanFour} (hx : x ∈ (chartAt EuclideanFour p).target)
    (hA : ∀ a, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y a) x) (i j m n : Fin 4) :
    MetricOneFormWeitzenbock.exterior A (field p A i j) x m n =
      ⁅CoordinateCurvature.curvature A x m n, CoordinateCurvature.curvature A x i j⁆ -
        (∑ a : Pair, backgroundCurvature (MetricTensorCovariantCommutation.background p) x m n (i,j) a •
          CoordinateCurvature.curvature A x a.1 a.2) + curvatureSlotCorrection p A i j x m n -
            curvatureSlotCorrection p A i j x n m := by
  calc
    _ = (NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m -
        NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j m n) +
        curvatureSlotCorrection p A i j x m n - curvatureSlotCorrection p A i j x n m := by
      rw [exterior_eq_alternating p A (field p A i j) x m n,
        oneDerivative_eq_second_add, oneDerivative_eq_second_add]
      abel
    _ = _ := by rw [source_commutation_at p A hx hA]

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem oneCodifferential_eq_trace (i j : Fin 4) (x : EuclideanFour) :
    oneCodifferential (metric p) A (field p A i j) x =
      -roughCurvatureTrace p A x i j - traceCorrection p A i j x := by
  simp only [oneCodifferential, oneDerivative_eq_second_add, smul_add, Finset.sum_add_distrib,
    neg_add_rev, roughCurvatureTrace, traceCorrection]
  abel

theorem field_smoothAt {x : EuclideanFour} (hx : x ∈ (chartAt EuclideanFour p).target)
    (hA : ∀ a, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y a) x) (i j n : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => field p A i j y n) x := by
  have hΓ (a b c : Fin 4) := (NodeIntrinsicCurvatureDerivative.gamma_smooth (p := p) a b c).contDiffAt
    ((chartAt EuclideanFour p).open_target.mem_nhds hx)
  exact ((covariant_smoothAt A hA (fun y => CoordinateCurvature.curvature A y i j)
    (curvature_smoothAt A hA i j) n).sub (ContDiffAt.sum (fun l _ =>
      (hΓ l n i).smul (curvature_smoothAt A hA l j)))).sub (ContDiffAt.sum (fun l _ =>
        (hΓ l n j).smul (curvature_smoothAt A hA i l)))

end
end YangMillsUniqueness.Geometry.MetricCurvatureDerivativeHodgeData


namespace YangMillsUniqueness.Geometry.FixedRoughSmoothCurvatureDerivativeHodgeData
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open MetricCurvatureNoether MetricOneFormWeitzenbock MetricCurvatureSecondTrace
open MetricChristoffelCurvature MetricTensorCovariantCommutation MetricCurvatureDerivativeHodgeData
open JointSmoothCurvatureTimeVariation
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x ∈ G.carrier)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K ⊆ V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × Domain => B z.1 z.2 j) (Ioo 0 T ×ˢ V))
local notation "s" => CompactBundleCover.patches i
local notation "center" => CompactBundleCover.centers i

include hV hKV hB in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem source_exterior {t : ℝ} (ht : t ∈ Ioo 0 T) {x : Domain} (hx : x ∈ (s).U) (a b m n : Fin 4) :
    MetricOneFormWeitzenbock.exterior (B t) (field center (B t) a b) x m n =
      ⁅CoordinateCurvature.curvature (B t) x m n, CoordinateCurvature.curvature (B t) x a b⁆ -
        (∑ z : Pair, backgroundCurvature (MetricTensorCovariantCommutation.background center) x m n (a,b) z •
          CoordinateCurvature.curvature (B t) x z.1 z.2) + curvatureSlotCorrection center (B t) a b x m n -
            curvatureSlotCorrection center (B t) a b x n m :=
  exterior_eq_curvature center (B t) ((s).patch_target hx)
    (fun j => (JointSmoothSourceVelocity.spatial_smooth B hB ht j).contDiffAt
      (hV.mem_nhds (hKV ((s).patch_compact hx)))) a b m n

include hV hKV hB in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem source_field_smooth {t : ℝ} (ht : t ∈ Ioo 0 T) (a b n : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => field center (B t) a b x n) (s).U := by
  intro x hx
  exact (field_smoothAt center (B t) ((s).patch_target hx)
    (fun j => (JointSmoothSourceVelocity.spatial_smooth B hB ht j).contDiffAt
      (hV.mem_nhds (hKV ((s).patch_compact hx)))) a b n).contDiffWithinAt

variable (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hLie : ∀ t ∈ Ioo 0 T, ∀ x ∈ V, ∀ j, B t x j ∈ G.lie)
  (hImage : ∀ t ∈ Ioo 0 T, MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.valueField (B t))

include hV hKV hB hw hLie hImage in
theorem source_codifferential (hT : 0 < T) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {x : Domain} (hx : x ∈ (s).U) (a b : Fin 4) :
    oneCodifferential (metric center) (B t) (field center (B t) a b) x =
      -MetricOneFormWeitzenbock.exterior (B t) (fun y j => velocity B t y j) x a b -
        gaugeCurvatureAction center (B t) x a b - backgroundCurvatureAction center (B t) x a b -
          traceCorrection center (B t) a b x := by
  rw [oneCodifferential_eq_trace, FixedRoughSmoothSourceCurvatureTrace.source_rough_trace
    G c i S D hG u hV hKV B hB hw hLie hImage hT ht hx]
  abel

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothCurvatureDerivativeHodgeData
