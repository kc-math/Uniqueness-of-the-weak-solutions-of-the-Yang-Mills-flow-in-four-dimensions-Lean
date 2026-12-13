import YangMillsUniqueness.Geometry.ManifoldTangentMetric
import YangMillsUniqueness.Geometry.BundleCotangentMetric

/-! An actual affine normalization of a manifold chart by the actual
Riemannian orthonormal frame at its center. This fixes the metric at the
center; it does not assert the radial conormal property of a normal chart. -/

namespace YangMillsUniqueness.Geometry.OrthonormalChartCoordinates
noncomputable section
open Bundle Manifold Set Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] (p : M)

def linear : Domain ≃L[ℝ] Domain :=
  (orthonormalFrame p).repr.symm.toContinuousLinearEquiv.trans
    ((trivializationAt Domain (TangentSpace I) p).continuousLinearEquivAt ℝ p (mem_chart_source Domain p))

theorem symmL_linear (v : Domain) :
    (trivializationAt Domain (TangentSpace I) p).symmL ℝ p (linear p v) =
      (orthonormalFrame p).repr.symm v := by
  change (trivializationAt Domain (TangentSpace I) p).symmL ℝ p
    ((trivializationAt Domain (TangentSpace I) p).continuousLinearEquivAt ℝ p (mem_chart_source Domain p)
      ((orthonormalFrame p).repr.symm v)) = _
  rw [(trivializationAt Domain (TangentSpace I) p).coe_continuousLinearEquivAt_eq (mem_chart_source Domain p),
    (trivializationAt Domain (TangentSpace I) p).symmL_continuousLinearMapAt (mem_chart_source Domain p)]

theorem symmL_linear_basis (i : Fin 4) :
    (trivializationAt Domain (TangentSpace I) p).symmL ℝ p (linear p (EuclideanSpace.single i 1)) = orthonormalFrame p i := by
  rw [symmL_linear,OrthonormalBasis.repr_symm_single]

def forward (y : Domain) : Domain := chartAt Domain p p+linear p y
def backward (x : Domain) : Domain := (linear p).symm (x-chartAt Domain p p)

theorem backward_forward (y : Domain) : backward p (forward p y) = y := by
  simp only [backward,forward,add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply]

theorem forward_backward (x : Domain) : forward p (backward p x) = x := by
  simp only [forward,backward,ContinuousLinearEquiv.apply_symm_apply,add_sub_cancel]

theorem forward_smooth : ContDiff ℝ (⊤ : ℕ∞) (forward p) := contDiff_const.add (linear p).contDiff
theorem backward_smooth : ContDiff ℝ (⊤ : ℕ∞) (backward p) := (linear p).symm.contDiff.comp (contDiff_id.sub contDiff_const)

theorem fderiv_forward (y : Domain) : fderiv ℝ (forward p) y = (linear p).toContinuousLinearMap :=
  (((linear p).hasFDerivAt (x := y)).const_add (chartAt Domain p p)).fderiv

def affine : Domain ≃ₜ Domain where
  toFun := forward p
  invFun := backward p
  left_inv := backward_forward p
  right_inv := forward_backward p
  continuous_toFun := (forward_smooth p).continuous
  continuous_invFun := (backward_smooth p).continuous

def chart : OpenPartialHomeomorph M Domain where
  toFun x := backward p (chartAt Domain p x)
  invFun y := (chartAt Domain p).symm (forward p y)
  source := (chartAt Domain p).source
  target := {y | forward p y ∈ (chartAt Domain p).target}
  map_source' x hx := by
    change forward p (backward p (chartAt Domain p x)) ∈ (chartAt Domain p).target
    rw [forward_backward]
    exact (chartAt Domain p).map_source hx
  map_target' _y hy := (chartAt Domain p).map_target hy
  left_inv' x hx := by
    rw [forward_backward]
    exact (chartAt Domain p).left_inv hx
  right_inv' y hy := by
    rw [(chartAt Domain p).right_inv hy,backward_forward]
  open_source := (chartAt Domain p).open_source
  open_target := (chartAt Domain p).open_target.preimage (forward_smooth p).continuous
  continuousOn_toFun := (backward_smooth p).continuous.comp_continuousOn (chartAt Domain p).continuousOn
  continuousOn_invFun := (chartAt Domain p).continuousOn_symm.comp (forward_smooth p).continuous.continuousOn
    (fun _y hy => hy)

theorem chart_apply (x : M) : chart p x = (linear p).symm (chartAt Domain p x-chartAt Domain p p) := rfl
theorem inverse_apply (y : Domain) : (chart p).symm y = (chartAt Domain p).symm (forward p y) := rfl
theorem chart_center : chart p p = 0 := by simp only [chart_apply,sub_self,map_zero]
theorem source_center : p ∈ (chart p).source := mem_chart_source Domain p
theorem target_zero : (0 : Domain) ∈ (chart p).target := by
  simpa only [chart_center] using (chart p).map_source (source_center p)
theorem inverse_zero : (chart p).symm 0 = p := by rw [← chart_center p]; exact (chart p).left_inv (source_center p)

theorem forward_target {y : Domain} (hy : y ∈ (chart p).target) : forward p y ∈ (chartAt Domain p).target := hy

end
end YangMillsUniqueness.Geometry.OrthonormalChartCoordinates
