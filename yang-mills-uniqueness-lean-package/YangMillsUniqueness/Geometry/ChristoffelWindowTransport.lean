import YangMillsUniqueness.Geometry.MetricPullbackDerivative

/-! The Christoffel law for actual metric fields on a C2 coordinate window.
The only metric comparison premise is the zeroth order pullback identity;
its derivative and the inhomogeneous Hessian term are proved here. -/

namespace YangMillsUniqueness.Geometry.ChristoffelWindowTransport
noncomputable section
open Set Filter Spatial Spatial.WeakCoulombAlignment Spatial.C2ChartCoefficients
open MetricChristoffelCurvature
open scoped BigOperators Topology
set_option maxHeartbeats 2500000

def matrix (w : Window2) (x : Domain) : Matrix (Fin 4) (Fin 4) ℝ := jacobian w x

theorem jacobian_matrix (w : Window2) (x : Domain) :
    (matrix w x).transpose =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (fderiv ℝ w.chart x).toLinearMap := by
  ext a i
  simp only [Matrix.transpose_apply, matrix, jacobian, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]

theorem jacobian_isUnit (w : Window2) {x : Domain} (hx : x ∈ w.chart.source) :
    IsUnit (matrix w x) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  have hd : (matrix w x).det = (fderiv ℝ w.chart x).det := by
    rw [← Matrix.det_transpose, jacobian_matrix]
    exact LinearMap.det_toMatrix _ _
  rw [hd]
  exact abs_pos.mp (w.jacobian_pos hx)

theorem pullback_matrix (w : Window2) (g : MetricField) (x : Domain) :
    MetricPullbackDerivative.pullback w g x =
      matrix w x * g (w.chart x) * (matrix w x).transpose := by
  ext i j
  simp only [MetricPullbackDerivative.pullback, Matrix.mul_apply, Matrix.transpose_apply, matrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem derivative_eq (w : Window2) (g h : MetricField)
    (he : EqOn g (MetricPullbackDerivative.pullback w h) w.chart.source)
    {x : Domain} (hx : x ∈ w.chart.source) :
    metricDerivative g x = metricDerivative (MetricPullbackDerivative.pullback w h) x := by
  funext k i j
  have hh : (fun y => g y i j) =ᶠ[𝓝 x] (fun y => MetricPullbackDerivative.pullback w h y i j) :=
    Filter.Eventually.mono (w.chart.open_source.mem_nhds hx) fun y hy => congrFun (congrFun (he hy) i) j
  exact congrArg (fun L : Domain →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 4) ℝ k)) hh.fderiv_eq

theorem christoffel_law (w : Window2) (g h : MetricField)
    (he : EqOn g (MetricPullbackDerivative.pullback w h) w.chart.source)
    {x : Domain} (hx : x ∈ w.chart.source) (hg : (g x).PosDef) (hh : (h (w.chart x)).PosDef)
    (hd : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) (w.chart x)) (i j a : Fin 4) :
    (∑ k : Fin 4, jacobian w x k a * christoffel g x k i j) =
      hessian w x i j a + ∑ b : Fin 4, ∑ c : Fin 4,
        jacobian w x i b * jacobian w x j c * christoffel h (w.chart x) a b c := by
  have hs : ∀ a b, h (w.chart x) a b = h (w.chart x) b a := by
    intro a b
    simpa only [star_trivial] using hh.isHermitian.apply b a
  have hE := (derivative_eq w g h he hx).trans (MetricPullbackDerivative.derivative w h hx hd hs)
  have hP := (he hx).trans (pullback_matrix w h x)
  have hc := ChristoffelPullbackAlgebra.coordinate_law
    (h (w.chart x)) (g x) (matrix w x) hs
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hh.det_pos.ne'))
    (jacobian_isUnit w hx) hP (hessian w x) (metricDerivative h (w.chart x))
    (metricDerivative g x) (christoffel h (w.chart x)) (christoffel g x)
    (Spatial.C2ChartCalculus.hessian_symm w hx) hE
    (ChristoffelLowering.lower_of_posDef h (w.chart x) hh)
    (ChristoffelLowering.lower_of_posDef g x hg) i j
  have ha := congrFun hc a
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, matrix,
    ChristoffelPullbackAlgebra.correction_apply] using ha

end
end YangMillsUniqueness.Geometry.ChristoffelWindowTransport
