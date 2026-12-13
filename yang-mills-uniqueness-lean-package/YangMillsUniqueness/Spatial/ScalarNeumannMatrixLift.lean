import YangMillsUniqueness.Spatial.ScalarNeumannGluing
import YangMillsUniqueness.Spatial.NeumannValueTwelve
import YangMillsUniqueness.Spatial.NewtonRegularizedL2Scalar

/-!
# Faithful scalar specialization of the actual matrix Neumann calculus

The scalar field is embedded into the actual rank-one matrix fibre with
norm one. Its ordinary derivatives, Euclidean gradient, Laplacian and
zero radial normal derivative are identified exactly. Scalar Green
integration proves the compatibility of its actual Neumann forcing.
-/

namespace YangMillsUniqueness.Spatial.ScalarNeumannMatrixLift
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare CompactSupportHodge CoordinateCurvature
open NewtonFundamentalSolutionDistribution ScalarNeumannGluing
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000

def matrix (u : Domain → ℝ) (x : Domain) : MatrixFiber 1 := u x • (1 : MatrixFiber 1)
def gradient (u : Domain → ℝ) (x : Domain) : Domain := WithLp.toLp 2 (fun i : Fin 4 => derivative u i x)

theorem smooth_matrix {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (matrix u) := hu.smul contDiff_const

theorem coordDeriv_matrix {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : Domain) (i : Fin 4) :
    coordDeriv (matrix u) i x = derivative u i x • (1 : MatrixFiber 1) := by
  have hd := (hu.differentiable (by simp) x).hasFDerivAt.smul_const (1 : MatrixFiber 1)
  change fderiv ℝ (matrix u) x (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
  rw [EuclideanSpace.basisFun_apply]
  change fderiv ℝ (fun y => u y • (1 : MatrixFiber 1)) x _ = _
  rw [hd.fderiv]
  rfl

theorem coordinateGradient_matrix {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : Domain) (i : Fin 4) :
    coordinateGradient (matrix u) x i = derivative u i x • (1 : MatrixFiber 1) := coordDeriv_matrix hu x i

theorem laplacian_matrix {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : Domain) :
    SmoothNeumannHessianEstimate.laplacian (matrix u) x = laplacian u x • (1 : MatrixFiber 1) := by
  have he (i : Fin 4) : coordDeriv (matrix u) i = matrix (derivative u i) :=
    funext fun y => coordDeriv_matrix hu y i
  change (∑ i : Fin 4, coordDeriv (coordDeriv (matrix u) i) i x) = _
  simp_rw [he]
  simp_rw [coordDeriv_matrix (smooth_derivative hu _) x _]
  rw [← Finset.sum_smul]
  rfl

theorem normal_matrix {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hν : NormalZero 1 u) :
    ∀ x ∈ sphere (0 : Domain) 1, (∑ i : Fin 4, (x-0) i • coordDeriv (matrix u) i x) = 0 := by
  intro x hx
  simp_rw [sub_zero,coordDeriv_matrix hu x,smul_smul]
  rw [← Finset.sum_smul,hν x hx,zero_smul]

theorem norm_matrix (u : Domain → ℝ) (x : Domain) : ‖matrix u x‖ = ‖u x‖ := by
  simp only [matrix,norm_smul,NewtonRegularizedL2Scalar.norm_unit,mul_one]

theorem norm_coordinateGradient_matrix {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : Domain) :
    ‖coordinateGradient (matrix u) x‖ = ‖gradient u x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => MatrixFiber 1),PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [coordinateGradient_matrix hu x i,norm_smul,NewtonRegularizedL2Scalar.norm_unit,mul_one]
  rfl

theorem laplacian_mean_zero {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hν : NormalZero 1 u) :
    (∫ x in ball (0 : Domain) 1, laplacian u x) = 0 := by
  have h := integral_pairing_ball (by norm_num : (0 : ℝ) < 1) hu (contDiff_const (c := (1 : ℝ))) hν
  have hz : pairing u (fun _ => (1 : ℝ)) = 0 := by
    funext x
    simp [pairing,derivative,testDerivative]
  rw [hz] at h
  simp only [Pi.zero_apply,integral_zero,one_mul] at h
  exact neg_eq_zero.mp h.symm

end
end YangMillsUniqueness.Spatial.ScalarNeumannMatrixLift
