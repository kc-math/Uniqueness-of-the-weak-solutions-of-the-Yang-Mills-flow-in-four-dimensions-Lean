import YangMillsUniqueness.Geometry.MetricPatchSymmetricForm
import YangMillsUniqueness.Geometry.MetricPatchSubdomain
import YangMillsUniqueness.Spatial.SmoothBallMultiplier

/-! Actual scalar cutoff multiplication commutes with the metric one-form
operator. Its weighted divergence pairing is the genuine positive metric
forcing energy minus the explicit L2 connection-error pairing. -/
namespace YangMillsUniqueness.Geometry.MetricCutoffForcingPair
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open MetricPatchWeakPairing
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (parent : IntrinsicMetricPatch.Patch p) {b : Domain} {r : ℝ}
  (hBU : ball b r⊆parent.U) (χ : Domain → ℝ) (hχ : Continuous χ)
local notation "s" => MetricPatchSubdomain.patch parent isOpen_ball hBU
local notation "μ" => domainMeasure (ball b r)

def localize (X : OneSpace (V := MatrixFiber rank) s) : OneSpace (V := MatrixFiber rank) s :=
  SmoothBallMultiplier.multiply b r χ hχ X

theorem operator_localize (X : OneSpace (V := MatrixFiber rank) s) :
    oneOperator (V := MatrixFiber rank) s (localize parent hBU χ hχ X)=localize parent hBU χ hχ (oneOperator (V := MatrixFiber rank) s X) := by
  apply Lp.ext
  filter_upwards [oneOperator_ae s (localize parent hBU χ hχ X),
    SmoothBallMultiplier.multiply_ae b r χ hχ X,
    SmoothBallMultiplier.multiply_ae b r χ hχ (oneOperator (V := MatrixFiber rank) s X),oneOperator_ae s X] with x ho hX hV hO
  change localize parent hBU χ hχ X x=_ at hX
  change localize parent hBU χ hχ (oneOperator (V := MatrixFiber rank) s X) x=_ at hV
  rw [ho,hX,map_smul,hV,hO]

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
include hχ in
theorem weighted_inner_integrable (X Y : OneSpace (V := MatrixFiber rank) s) :
    Integrable (fun x => χ x^2*inner ℝ (X x) (Y x)) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) X (SmoothBallMultiplier.multiply b r (fun x => χ x^2) (hχ.pow 2) Y)).congr
  filter_upwards [SmoothBallMultiplier.multiply_ae b r (fun x => χ x^2) (hχ.pow 2) Y] with x hm
  rw [hm,real_inner_smul_right]

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem weighted_inner_eq (X Y : OneSpace (V := MatrixFiber rank) s) :
    (∫ x,χ x^2*inner ℝ (X x) (Y x) ∂μ)=
      inner ℝ (localize parent hBU χ hχ X) (localize parent hBU χ hχ Y) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [SmoothBallMultiplier.multiply_ae b r χ hχ X,
    SmoothBallMultiplier.multiply_ae b r χ hχ Y] with x hX hY
  change _=inner ℝ (localize parent hBU χ hχ X x) (localize parent hBU χ hχ Y x)
  change localize parent hBU χ hχ X x=_ at hX
  change localize parent hBU χ hχ Y x=_ at hY
  rw [hX,hY,real_inner_smul_left,real_inner_smul_right]
  ring

theorem weighted_divergence_eq (X Y E : OneSpace (V := MatrixFiber rank) s)
    (hY : Y=oneOperator (V := MatrixFiber rank) s X-E) :
    (∫ x,χ x^2*inner ℝ (X x) (Y x) ∂μ)=
      onePair s (localize parent hBU χ hχ X) (localize parent hBU χ hχ X)-
        ∫ x,χ x^2*inner ℝ (X x) (E x) ∂μ := by
  rw [weighted_inner_eq parent hBU χ hχ X Y,weighted_inner_eq parent hBU χ hχ X E,hY]
  change inner ℝ _ ((SmoothBallMultiplier.multiply b r χ hχ) (_-_))=_
  rw [map_sub,inner_sub_right]
  change inner ℝ _ (localize parent hBU χ hχ (oneOperator (V := MatrixFiber rank) s X))-
    inner ℝ _ (localize parent hBU χ hχ E)=_
  rw [←operator_localize parent hBU χ hχ X]
  rfl

theorem energy_bounds (X : OneSpace (V := MatrixFiber rank) s) :
    ((s).densityLower/(s).traceBound)*‖localize parent hBU χ hχ X‖^2≤
        onePair s (localize parent hBU χ hχ X) (localize parent hBU χ hχ X) ∧
      onePair s (localize parent hBU χ hχ X) (localize parent hBU χ hχ X)≤
        ((s).densityUpper*(s).inverseTraceBound)*‖localize parent hBU χ hχ X‖^2 :=
  MetricPatchSymmetricForm.diagonal_bounds s _

theorem energy_nonneg (X : OneSpace (V := MatrixFiber rank) s) :
    0≤onePair s (localize parent hBU χ hχ X) (localize parent hBU χ hχ X) :=
  MetricPatchSymmetricForm.diagonal_nonneg s _

end
end YangMillsUniqueness.Geometry.MetricCutoffForcingPair
