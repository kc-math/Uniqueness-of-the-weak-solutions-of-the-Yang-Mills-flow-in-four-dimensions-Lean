import YangMillsUniqueness.Geometry.MetricPatchWeakPairing
import YangMillsUniqueness.Geometry.IntrinsicPatchEnergy

/-! The actual metric-volume one-form pairing is a bounded symmetric
bilinear form. Its diagonal equals the already constructed intrinsic
energy and has the actual compact-patch positive norm bounds. -/

namespace YangMillsUniqueness.Geometry.MetricPatchSymmetricForm
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric MetricPatchWeakPairing
open scoped Bundle ContDiff Topology BigOperators ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

def form : OneSpace (V := W) s →L[ℝ] OneSpace (V := W) s →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ _) (oneOperator (V := W) s)

theorem form_apply (A B : OneSpace (V := W) s) : form (W := W) s A B=onePair s A B := rfl

theorem onePair_symm (A B : OneSpace (V := W) s) : onePair s A B=onePair s B A := by
  rw [one_eq_integral,one_eq_integral]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
  dsimp only [oneIntegrand]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hg := ((metric_posDef p (s.patch_target hy)).isHermitian.inv).apply i j
  simp only [star_trivial] at hg
  rw [hg,real_inner_comm (A y j) (B y i)]

theorem diagonal_eq_energy (A : OneSpace (V := W) s) : onePair s A A=s.oneEnergy A := by
  rw [one_eq_integral]
  rfl

theorem diagonal_bounds (A : OneSpace (V := W) s) :
    (s.densityLower/s.traceBound)*‖A‖^2≤onePair s A A ∧
      onePair s A A≤(s.densityUpper*s.inverseTraceBound)*‖A‖^2 := by
  rw [diagonal_eq_energy]
  exact (s.one_integrable_and_bounds A).2

theorem diagonal_nonneg (A : OneSpace (V := W) s) : 0≤onePair s A A :=
  (mul_nonneg (div_nonneg s.densityLower_pos.le s.traceBound_pos.le) (sq_nonneg _)).trans (diagonal_bounds s A).1

end
end YangMillsUniqueness.Geometry.MetricPatchSymmetricForm
