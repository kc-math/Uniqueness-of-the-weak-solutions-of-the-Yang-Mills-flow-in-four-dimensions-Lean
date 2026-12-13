import YangMillsUniqueness.Geometry.MetricDensityPullback
import YangMillsUniqueness.Geometry.MetricFluxAlgebra

/-! The two-form Piola law from genuine finite matrix algebra. The
metric flux raises both covariant indices and includes exactly one
determinant density. No metric symmetry is needed for this identity. -/

namespace YangMillsUniqueness.Geometry.TwoFormPiolaAlgebra
noncomputable section
open MetricDensityPullback
open scoped Matrix BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
abbrev Form (V : Type*) := Fin 4 → Fin 4 → V

def left (C : Mat) (F : Form V) (i k : Fin 4) : V := ∑ a : Fin 4,C i a • F a k
def right (C : Mat) (F : Form V) (i k : Fin 4) : V := ∑ a : Fin 4,C k a • F i a
def action (C : Mat) (F : Form V) : Form V := left C (right C F)

theorem left_mul (C D : Mat) (F : Form V) : left (C*D) F=left C (left D F) := by
  funext i k
  simp only [left,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

theorem right_mul (C D : Mat) (F : Form V) : right (C*D) F=right C (right D F) := by
  funext i k
  simp only [right,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

theorem right_left (C D : Mat) (F : Form V) : right C (left D F)=left D (right C F) := by
  funext i k
  simp only [left,right,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm]

theorem action_mul (C D : Mat) (F : Form V) : action (C*D) F=action C (action D F) := by
  simp only [action,left_mul,right_mul,right_left]

theorem action_one (F : Form V) : action 1 F=F := by
  funext i k
  simp [action,left,right,Matrix.one_apply]

theorem action_apply (C : Mat) (F : Form V) (i k : Fin 4) :
    action C F i k=∑ a : Fin 4,∑ b : Fin 4,(C i a*C k b) • F a b := by
  simp only [action,left,right,Finset.smul_sum,smul_smul]

theorem action_smul (C : Mat) (t : ℝ) (F : Form V) :
    action C (fun i k => t • F i k)=fun i k => t • action C F i k := by
  funext i k
  simp only [action_apply,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm]

theorem action_pair (C : Mat) (F : Form V) (i k : Fin 4) :
    action C F i k=∑ z : Fin 4×Fin 4,(C i z.1*C k z.2) • F z.1 z.2 := by
  simp only [action_apply,Fintype.sum_prod_type]

def pairing (F P : Form V) : ℝ := ∑ z : Fin 4×Fin 4,inner ℝ (F z.1 z.2) (P z.1 z.2)

theorem pairing_adjoint (C : Mat) (F P : Form V) :
    pairing (action C F) P=pairing F (action Cᵀ P) := by
  simp only [pairing,action_pair,sum_inner,real_inner_smul_left,inner_sum,
    real_inner_smul_right,Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem pairing_smul_left (t : ℝ) (F P : Form V) :
    pairing (fun i k => t • F i k) P=t*pairing F P := by
  simp only [pairing,real_inner_smul_left,Finset.mul_sum]

def flux (G : Mat) (F : Form V) (j l : Fin 4) : V :=
  density G • action G⁻¹ᵀ F j l

theorem flux_apply (G : Mat) (F : Form V) (j l : Fin 4) :
    flux G F j l = MetricFluxAlgebra.flux
      (fun i k j l => density G*(G⁻¹ i j*G⁻¹ k l)) F j l := by
  simp only [flux,action_apply,MetricFluxAlgebra.flux,Fintype.sum_prod_type,
    Matrix.transpose_apply,Finset.smul_sum,smul_smul]

theorem flux_pullback (C G : Mat) (hC : IsUnit C.det) (F : Form V) :
    flux (pullback C G) (action Cᵀ F) =
      fun j l => |C.det| • action C⁻¹ (flux G F) j l := by
  have hcancel : C⁻¹ᵀ*Cᵀ=1 := by
    rw [←Matrix.transpose_mul,Matrix.mul_nonsing_inv C hC,Matrix.transpose_one]
  have hmatrix : (pullback C G)⁻¹ᵀ*Cᵀ=C⁻¹*G⁻¹ᵀ := by
    rw [inverse_pullback,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc,hcancel,Matrix.mul_one]
  funext j l
  change density (pullback C G) • action (pullback C G)⁻¹ᵀ (action Cᵀ F) j l=_
  rw [←action_mul,hmatrix,density_pullback,action_mul]
  change (|C.det| * density G) • action C⁻¹ (action G⁻¹ᵀ F) j l=
    |C.det| • action C⁻¹ (fun a b => density G • action G⁻¹ᵀ F a b) j l
  rw [action_smul,smul_smul]

theorem pairing_flux_pullback (C G : Mat) (hC : IsUnit C.det) (F P : Form V) :
    pairing (flux (pullback C G) (action Cᵀ F)) (action Cᵀ P)=
      |C.det| * pairing (flux G F) P := by
  have hcancel : C⁻¹ᵀ*Cᵀ=1 := by
    rw [←Matrix.transpose_mul,Matrix.mul_nonsing_inv C hC,Matrix.transpose_one]
  rw [flux_pullback C G hC F,pairing_smul_left,pairing_adjoint,←action_mul,hcancel,action_one]

end
end YangMillsUniqueness.Geometry.TwoFormPiolaAlgebra
