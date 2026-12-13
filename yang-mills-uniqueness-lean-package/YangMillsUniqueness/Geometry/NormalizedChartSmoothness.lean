import YangMillsUniqueness.Geometry.NormalizedChartMetric
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! The constructed normalized chart and its inverse are smooth actual
manifold maps. Its inverse differential is the actual tangent frame used
in the normalized Riemannian metric. No radial normal property is asserted. -/

namespace YangMillsUniqueness.Geometry.NormalizedChartSmoothness
noncomputable section
open Bundle Manifold Set Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open OrthonormalChartCoordinates
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] (p : M)

theorem chart_smooth : ContMDiffOn I I (⊤ : ℕ∞) (chart p) (chart p).source := by
  have hb : ContMDiffOn I I (⊤ : ℕ∞) (backward p) univ :=
    (backward_smooth p).contMDiff.contMDiffOn
  exact hb.comp contMDiffOn_chart (fun _x _hx => mem_univ _)

theorem inverse_smooth : ContMDiffOn I I (⊤ : ℕ∞) (chart p).symm (chart p).target :=
  contMDiffOn_chart_symm.comp (forward_smooth p).contMDiff.contMDiffOn (fun _y hy => hy)

theorem chart_smooth_at {x : M} (hx : x ∈ (chart p).source) :
    ContMDiffAt I I (⊤ : ℕ∞) (chart p) x :=
  (chart_smooth p).contMDiffAt ((chart p).open_source.mem_nhds hx)

theorem inverse_smooth_at {y : Domain} (hy : y ∈ (chart p).target) :
    ContMDiffAt I I (⊤ : ℕ∞) (chart p).symm y :=
  (inverse_smooth p).contMDiffAt ((chart p).open_target.mem_nhds hy)

theorem symmL_eq_old_inverse {y : Domain} (hy : y ∈ (chart p).target) :
    (trivializationAt Domain (TangentSpace I) p).symmL ℝ ((chart p).symm y) =
      mfderiv I I (chartAt Domain p).symm (forward p y) := by
  have hx := (chartAt Domain p).map_target (forward_target p hy)
  have ht := TangentBundle.symmL_trivializationAt (I := I) hx
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_def, id_eq, range_id, mfderivWithin_univ] at ht
  change (trivializationAt Domain (TangentSpace I) p).symmL ℝ ((chartAt Domain p).symm (forward p y)) =
    mfderiv I I (chartAt Domain p).symm ((chartAt Domain p) ((chartAt Domain p).symm (forward p y))) at ht
  rw [(chartAt Domain p).right_inv (forward_target p hy)] at ht
  exact ht

theorem inverse_derivative {y : Domain} (hy : y ∈ (chart p).target) :
    mfderiv I I (chart p).symm y =
      ((trivializationAt Domain (TangentSpace I) p).symmL ℝ ((chart p).symm y)).comp
        (linear p).toContinuousLinearMap := by
  have hs : ContMDiffOn I I (⊤ : ℕ∞) (chartAt Domain p).symm (chartAt Domain p).target :=
    contMDiffOn_chart_symm
  have ho : MDifferentiableAt I I (chartAt Domain p).symm (forward p y) :=
    (hs.contMDiffAt
      ((chartAt Domain p).open_target.mem_nhds (forward_target p hy))).mdifferentiableAt
      (by norm_num)
  have hf : MDifferentiableAt I I (forward p) y :=
    (forward_smooth p).contMDiff.contMDiffAt.mdifferentiableAt (by norm_num)
  change mfderiv I I ((chartAt Domain p).symm ∘ forward p) y = _
  rw [mfderiv_comp y ho hf, mfderiv_eq_fderiv, fderiv_forward,
    symmL_eq_old_inverse p hy]
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem inverse_derivative_basis {y : Domain} (hy : y ∈ (chart p).target) (i : Fin 4) :
    mfderiv I I (chart p).symm y (EuclideanSpace.single i 1) =
      NormalizedChartMetric.frame p ((chart p).symm y) i := by
  rw [inverse_derivative p hy]
  rfl

theorem metric_is_inverse_pullback {y : Domain} (hy : y ∈ (chart p).target) (i j : Fin 4) :
    NormalizedChartMetric.metric p y i j =
      inner ℝ (mfderiv I I (chart p).symm y (EuclideanSpace.single i 1))
        (mfderiv I I (chart p).symm y (EuclideanSpace.single j 1)) := by
  rw [inverse_derivative_basis p hy, inverse_derivative_basis p hy]
  rfl

end
end YangMillsUniqueness.Geometry.NormalizedChartSmoothness
