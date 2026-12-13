import YangMillsUniqueness.Geometry.OrthonormalChartCoordinates
import YangMillsUniqueness.Geometry.SmoothMetricFluxCoefficients

/-! The actual Riemannian metric in the constructed orthonormal chart.
Its coordinate frame is an actual tangent frame. The center metric and
determinant-density inverse-metric flux are identity, as derived theorems. -/

namespace YangMillsUniqueness.Geometry.NormalizedChartMetric
noncomputable section
open Bundle Manifold Set Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] (p : M)

def frame (x : M) (i : Fin 4) : TangentSpace I x :=
  (trivializationAt Domain (TangentSpace I) p).symmL ℝ x
    (OrthonormalChartCoordinates.linear p (EuclideanSpace.single i 1))

def gram (x : M) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.gram ℝ (frame p x)
def metric (y : Domain) : Matrix (Fin 4) (Fin 4) ℝ := gram p ((OrthonormalChartCoordinates.chart p).symm y)

theorem metric_entry (y : Domain) (i j : Fin 4) :
    metric p y i j = ∑ a : Fin 4, ∑ b : Fin 4,
      ((OrthonormalChartCoordinates.linear p (EuclideanSpace.single i 1)) a *
        (OrthonormalChartCoordinates.linear p (EuclideanSpace.single j 1)) b) *
          ManifoldTangentMetric.metric p (OrthonormalChartCoordinates.forward p y) a b :=
  BundleCoordinateGram.inner_coordinates (trivializationAt Domain (TangentSpace I) p)
    ((OrthonormalChartCoordinates.chart p).symm y) _ _

theorem frame_center (i : Fin 4) : frame p p i = orthonormalFrame p i :=
  OrthonormalChartCoordinates.symmL_linear_basis p i

theorem metric_zero : metric p 0 = 1 := by
  rw [metric,OrthonormalChartCoordinates.inverse_zero p]
  ext i j
  simp only [gram,Matrix.gram_apply,frame_center,Matrix.one_apply]
  exact (orthonormalFrame p).inner_eq_ite i j

theorem metric_pullback (y : Domain) (i j : Fin 4) :
    metric p y i j = ∑ a : Fin 4, ∑ b : Fin 4,
      ((fderiv ℝ (OrthonormalChartCoordinates.forward p) y (EuclideanSpace.single i 1)) a *
        (fderiv ℝ (OrthonormalChartCoordinates.forward p) y (EuclideanSpace.single j 1)) b) *
          ManifoldTangentMetric.metric p (OrthonormalChartCoordinates.forward p y) a b := by
  rw [OrthonormalChartCoordinates.fderiv_forward]
  exact metric_entry p y i j

theorem metric_posDef {y : Domain} (hy : y ∈ (OrthonormalChartCoordinates.chart p).target) :
    (metric p y).PosDef := by
  let x := (OrthonormalChartCoordinates.chart p).symm y
  have hx : x ∈ (chartAt Domain p).source :=
    (chartAt Domain p).map_target (OrthonormalChartCoordinates.forward_target p hy)
  let t := (OrthonormalChartCoordinates.linear p).trans
    ((trivializationAt Domain (TangentSpace I) p).continuousLinearEquivAt ℝ x hx).symm
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.linearIndependent.map'
    t.toLinearMap (LinearMap.ker_eq_bot.mpr t.injective)
  apply Matrix.posDef_gram_of_linearIndependent
  change LinearIndependent ℝ (fun i => t ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i)) at h
  change LinearIndependent ℝ (fun i =>
    (trivializationAt Domain (TangentSpace I) p).symmL ℝ x
      (OrthonormalChartCoordinates.linear p (EuclideanSpace.single i 1)))
  simp only [(trivializationAt Domain (TangentSpace I) p).symmL_apply hx]
  simpa only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,t,ContinuousLinearEquiv.trans_apply,
    Trivialization.continuousLinearEquivAt_symm_apply] using h

def coefficient (i j : Fin 4) (y : Domain) : ℝ := ChartMetricGram.density (metric p) y * (metric p y)⁻¹ j i

theorem coefficient_zero (i j : Fin 4) : coefficient p i j 0 = if i=j then 1 else 0 := by
  simp only [coefficient,ChartMetricGram.density,metric_zero,Matrix.det_one,Real.sqrt_one,inv_one,one_mul,
    Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

theorem metric_smooth_entry (i j : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => metric p y i j)
    (OrthonormalChartCoordinates.chart p).target := by
  have he := funext fun y => metric_entry p y i j
  rw [he]
  apply ContDiffOn.sum
  intro a _
  apply ContDiffOn.sum
  intro b _
  exact contDiffOn_const.mul ((ManifoldTangentMetric.metric_smooth_entry p a b).comp
    (OrthonormalChartCoordinates.forward_smooth p).contDiffOn
    (fun _y hy => OrthonormalChartCoordinates.forward_target p hy))

theorem density_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (ChartMetricGram.density (metric p))
    (OrthonormalChartCoordinates.chart p).target :=
  (SmoothMetricFluxCoefficients.determinant_smooth (metric p) (metric_smooth_entry p)).sqrt
    (fun _y hy => (metric_posDef p hy).det_pos.ne')

theorem coefficient_smooth (i j : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (coefficient p i j)
    (OrthonormalChartCoordinates.chart p).target :=
  (density_smooth p).mul (SmoothMetricFluxCoefficients.inverse_smooth (metric p) (metric_smooth_entry p)
    (fun _y hy => (metric_posDef p hy).det_pos.ne') j i)

end
end YangMillsUniqueness.Geometry.NormalizedChartMetric
