import YangMillsUniqueness.Geometry.ClosedGroupChart
import YangMillsUniqueness.Geometry.CoordinateGauge
import YangMillsUniqueness.Geometry.NormalBallCurrent
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Explicit smooth preparation of zero normal boundary connection data

The potential ((r² - ||x||²)/(2r²)) times the radial connection
contraction vanishes on the sphere and has the exact negative radial
connection derivative there. Its actual matrix exponential is therefore
the identity on the sphere with the prescribed normal derivative. The
literal smooth gauge transform consequently has zero normal contraction.
The formula is global and has no singularity at the origin. No ODE,
boundary lifting operator or assumed preparation map is used.
-/

namespace YangMillsUniqueness.Spatial.BoundaryGaugePreparation
noncomputable section
open MeasureTheory Geometry Set Metric Filter NormedSpace
open CoordinateCurvature NormalBallCurrent
open scoped Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ} {r : ℝ}

def weight (r : ℝ) (x : EuclideanFour) : ℝ := (r^2-‖x‖^2)/(2*r^2)

def potential (r : ℝ) (A : MatrixConnection rank) (x : EuclideanFour) : MatrixFiber rank :=
  weight r x • normalContraction 0 A x

def gauge (r : ℝ) (A : MatrixConnection rank) (x : EuclideanFour) : MatrixFiber rank :=
  exp (potential r A x)

def prepared (r : ℝ) (A : MatrixConnection rank) : MatrixConnection rank :=
  CoordinateGauge.orthogonalGaugeTransform A (gauge r A)

@[simp] theorem potential_zero (r : ℝ) : potential r (0 : MatrixConnection rank)=0 := by
  funext x
  simp only [potential,normalContraction,Pi.zero_apply,smul_zero,Finset.sum_const_zero]

@[simp] theorem gauge_zero (r : ℝ) : gauge r (0 : MatrixConnection rank)=fun _ => 1 := by
  funext x
  simp only [gauge,potential_zero,Pi.zero_apply,exp_zero]

@[simp] theorem prepared_zero (r : ℝ) : prepared r (0 : MatrixConnection rank)=0 := by
  funext x i
  simp only [prepared,CoordinateGauge.orthogonalGaugeTransform,CoordinateGauge.gaugeTransform,
    gauge_zero,MatrixFiber.transpose_one,Pi.zero_apply,mul_zero,zero_mul,one_mul,
    zero_add]
  rw [(hasFDerivAt_const (𝕜 := ℝ) (1 : MatrixFiber rank) x).fderiv]
  rfl

theorem weight_contDiff (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (weight r) :=
  (contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const _

theorem radial_contDiff (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) :
    ContDiff ℝ (⊤ : ℕ∞) (normalContraction 0 A) := by
  apply ContDiff.sum
  intro i _
  exact (((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).contDiff.comp
    (contDiff_id.sub contDiff_const)).smul (hA i))

theorem potential_contDiff (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) :
    ContDiff ℝ (⊤ : ℕ∞) (potential r A) :=
  (weight_contDiff r).smul (radial_contDiff A hA)

theorem gauge_contDiff (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) :
    ContDiff ℝ (⊤ : ℕ∞) (gauge r A) :=
  (ClosedMatrixGroup.contDiff_matrixExp.of_le (by simp)).comp (potential_contDiff A hA)

theorem prepared_contDiff (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => prepared r A x i) :=
  CoordinateGauge.contDiff_orthogonalGaugeTransform A (gauge r A) hA (gauge_contDiff A hA) i

theorem potential_joint_contDiff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => A z.1 z.2 i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => potential r (A z.1) z.2) := by
  apply ((weight_contDiff r).comp contDiff_snd).smul
  change ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => ∑ i : Fin 4, (z.2-0) i • A z.1 z.2 i)
  apply ContDiff.sum
  intro i _
  exact (((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).contDiff.comp
    (contDiff_snd.sub contDiff_const)).smul (hA i))

theorem gauge_joint_contDiff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => A z.1 z.2 i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => gauge r (A z.1) z.2) :=
  (ClosedMatrixGroup.contDiff_matrixExp.of_le (by simp)).comp (potential_joint_contDiff A hA)

theorem potential_mem_lie (G : ClosedMatrixGroup rank) (A : MatrixConnection rank)
    (hA : ∀ x i, A x i ∈ G.lie) (x : EuclideanFour) : potential r A x ∈ G.lie := by
  apply G.lie.smul_mem
  exact G.lie.sum_mem fun i _ => G.lie.smul_mem _ (hA x i)

theorem gauge_mem (G : ClosedMatrixGroup rank) (A : MatrixConnection rank)
    (hA : ∀ x i, A x i ∈ G.lie) (x : EuclideanFour) : gauge r A x ∈ G.carrier := by
  simpa only [gauge,one_smul] using (potential_mem_lie (r := r) G A hA x) (1 : ℝ)

theorem gauge_orthogonal (G : ClosedMatrixGroup rank) (A : MatrixConnection rank)
    (hA : ∀ x i, A x i ∈ G.lie) (x : EuclideanFour) :
    gauge r A x*MatrixFiber.transpose (gauge r A x)=1 :=
  G.orthogonal _ (gauge_mem G A hA x)

theorem weight_zero_on_sphere {x : EuclideanFour} (hx : x ∈ sphere 0 r) : weight r x=0 := by
  have hn : ‖x‖=r := by simpa only [mem_sphere,dist_zero_right] using hx
  simp only [weight,hn,sub_self,zero_div]

theorem potential_zero_on_sphere (A : MatrixConnection rank) {x : EuclideanFour}
    (hx : x ∈ sphere 0 r) : potential r A x=0 := by
  rw [potential,weight_zero_on_sphere hx,zero_smul]

theorem weight_radial_derivative (hr : 0 < r) {x : EuclideanFour} (hx : x ∈ sphere 0 r) :
    fderiv ℝ (weight r) x x = -1 := by
  have hn : ‖x‖=r := by simpa only [mem_sphere,dist_zero_right] using hx
  have h := ((hasFDerivAt_const (𝕜 := ℝ) (r^2) x).sub
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt).mul_const (2*r^2)⁻¹
  rw [show fderiv ℝ (weight r) x = _ from h.fderiv]
  simp only [smul_apply,sub_apply,zero_apply,
    two_smul,add_apply,smul_eq_mul]
  change (2*r^2)⁻¹ * (0-(inner ℝ x x+inner ℝ x x)) = -1
  rw [real_inner_self_eq_norm_sq,hn]
  field_simp [hr.ne']
  ring

theorem potential_radial_derivative (hr : 0 < r) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    {x : EuclideanFour} (hx : x ∈ sphere 0 r) :
    fderiv ℝ (potential r A) x x = -normalContraction 0 A x := by
  have h := ((weight_contDiff r).differentiable (by simp) x).hasFDerivAt.smul
    ((radial_contDiff A hA).differentiable (by simp) x).hasFDerivAt
  rw [show fderiv ℝ (potential r A) x = _ from h.fderiv]
  change weight r x • fderiv ℝ (normalContraction 0 A) x x +
    fderiv ℝ (weight r) x x • normalContraction 0 A x = _
  rw [weight_zero_on_sphere hx,weight_radial_derivative hr hx,zero_smul,zero_add,neg_one_smul]

theorem gauge_zero_on_sphere (A : MatrixConnection rank) {x : EuclideanFour}
    (hx : x ∈ sphere 0 r) : gauge r A x=1 := by
  rw [gauge,potential_zero_on_sphere A hx,exp_zero]

theorem gauge_radial_derivative (hr : 0 < r) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    {x : EuclideanFour} (hx : x ∈ sphere 0 r) :
    fderiv ℝ (gauge r A) x x = -normalContraction 0 A x := by
  have he : HasFDerivAt (exp) (1 : MatrixFiber rank →L[ℝ] MatrixFiber rank) (potential r A x) := by
    rw [potential_zero_on_sphere A hx]
    exact hasFDerivAt_exp_zero
  have h := he.comp x ((potential_contDiff A hA).differentiable (by simp) x).hasFDerivAt
  rw [show fderiv ℝ (gauge r A) x = _ from h.fderiv]
  change fderiv ℝ (potential r A) x x = _
  exact potential_radial_derivative hr A hA hx

theorem radial_derivative_sum (Q : EuclideanFour → MatrixFiber rank) (x : EuclideanFour) :
    (∑ i : Fin 4, x i • fderiv ℝ Q x (EuclideanSpace.basisFun (Fin 4) ℝ i)) = fderiv ℝ Q x x := by
  have hs : (∑ i : Fin 4, x i • EuclideanSpace.basisFun (Fin 4) ℝ i)=x :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x
  calc
    _ = fderiv ℝ Q x (∑ i : Fin 4, x i • EuclideanSpace.basisFun (Fin 4) ℝ i) := by
      rw [map_sum]
      simp only [map_smul]
    _ = _ := congrArg (fderiv ℝ Q x) hs

theorem prepared_normal_zero (hr : 0 < r) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    {x : EuclideanFour} (hx : x ∈ sphere 0 r) :
    normalContraction 0 (prepared r A) x=0 := by
  simp only [normalContraction,sub_zero,prepared,CoordinateGauge.orthogonalGaugeTransform,
    CoordinateGauge.gaugeTransform,gauge_zero_on_sphere A hx,MatrixFiber.transpose_one,
    one_mul,mul_one,smul_add,Finset.sum_add_distrib]
  rw [radial_derivative_sum,gauge_radial_derivative hr A hA hx]
  simpa only [normalContraction,sub_zero] using add_neg_cancel (normalContraction 0 A x)

theorem prepared_energyDensity (G : ClosedMatrixGroup rank) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (hLie : ∀ x i, A x i ∈ G.lie) (x : EuclideanFour) :
    twoFormNormSq (curvature (prepared r A) x) = twoFormNormSq (curvature A x) :=
  CoordinateGauge.curvature_energy_orthogonalGaugeTransform A (gauge r A) hA
    (gauge_contDiff A hA) (gauge_orthogonal G A hLie) x

end
end YangMillsUniqueness.Spatial.BoundaryGaugePreparation
