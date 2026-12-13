import YangMillsUniqueness.Geometry.CoordinateCurvature
import YangMillsUniqueness.Geometry.ClosedMatrixLie

/-!
# Actual affine pullback of matrix connections in four dimensions

The connection carries its one-form scaling factor. Its actual Frechet
derivative and coordinate curvature carry the square factor. No weak
derivative, measure transport or gauge covariance is assumed here.
-/

namespace YangMillsUniqueness.Geometry.AffineConnection
noncomputable section
open CoordinateCurvature
open scoped ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ}

def point (c : EuclideanFour) (r : ℝ) (y : EuclideanFour) : EuclideanFour := c+r • y

def connection (c : EuclideanFour) (r : ℝ) (A : MatrixConnection rank) : MatrixConnection rank :=
  fun y i => r • A (point c r y) i

theorem contDiff_point (c : EuclideanFour) (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (point c r) :=
  contDiff_const.add (contDiff_id.const_smul r)

theorem hasFDerivAt_point (c : EuclideanFour) (r : ℝ) (y : EuclideanFour) :
    HasFDerivAt (point c r) (r • ContinuousLinearMap.id ℝ EuclideanFour) y :=
  ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r).const_add c

theorem contDiff_connection (c : EuclideanFour) (r : ℝ) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => connection c r A y i) :=
  ((hA i).comp (contDiff_point c r)).const_smul r

theorem derivativeArray_connection (c : EuclideanFour) (r : ℝ) (A : MatrixConnection rank)
    (hA : ∀ i, Differentiable ℝ (fun x => A x i)) (y : EuclideanFour) (i j : Fin 4) :
    derivativeArray (connection c r A) y i j=r^2 • derivativeArray A (point c r y) i j := by
  have hf := (((hA j (point c r y)).hasFDerivAt).comp y (hasFDerivAt_point c r y)).const_smul r
  change HasFDerivAt (fun y => r • A (point c r y) j) _ y at hf
  change fderiv ℝ (fun y => r • A (point c r y) j) y (EuclideanSpace.basisFun (Fin 4) ℝ i)=_
  rw [hf.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_smul,pow_two,derivativeArray]

theorem curvature_connection (c : EuclideanFour) (r : ℝ) (A : MatrixConnection rank)
    (hA : ∀ i, Differentiable ℝ (fun x => A x i)) (y : EuclideanFour) (i j : Fin 4) :
    curvature (connection c r A) y i j=r^2 • curvature A (point c r y) i j := by
  rw [curvature,derivativeArray_connection c r A hA,derivativeArray_connection c r A hA]
  have hb (u v : MatrixFiber rank) : ⁅r • u,r • v⁆=r^2 • ⁅u,v⁆ := by
    change (Reuse.realCommutator (V := MatrixFiber rank)) (r • u) (r • v)=
      r^2 • (Reuse.realCommutator (V := MatrixFiber rank)) u v
    simp only [map_smul,smul_apply,smul_smul,pow_two]
  simp only [connection,hb,curvature,smul_add,smul_sub]

theorem connection_mem_lie (G : ClosedMatrixGroup rank) (c : EuclideanFour) (r : ℝ)
    (A : MatrixConnection rank) (hLie : ∀ x i, A x i ∈ G.lie) (y : EuclideanFour) (i : Fin 4) :
    connection c r A y i ∈ G.lie := G.lie.smul_mem r (hLie _ i)

theorem point_inverse (c x : EuclideanFour) {r : ℝ} (hr : 0<r) :
    point c r (r⁻¹ • (x-c))=x := by simp [point,smul_smul,hr.ne']

theorem connection_inverse (c x : EuclideanFour) {r : ℝ} (hr : 0<r)
    (A : MatrixConnection rank) (i : Fin 4) : connection c r A (r⁻¹ • (x-c)) i=r • A x i := by
  rw [connection,point_inverse c x hr]

end
end YangMillsUniqueness.Geometry.AffineConnection
