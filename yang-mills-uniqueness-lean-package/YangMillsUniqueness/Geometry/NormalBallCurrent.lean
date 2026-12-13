import YangMillsUniqueness.Geometry.CoordinateCurvature
import YangMillsUniqueness.Spatial.RadialCollarMaps

/-!
# Boundary algebra for the normal Hodge current

The normal boundary condition is imposed on the genuine coefficient
field on a sphere. Radial projection differentiates that condition in
all tangential directions. The resulting boundary current identity is
proved using actual Frechet derivatives and finite Hilbert inner products.
No boundary flux or integration-by-parts identity is assumed here.
-/

namespace YangMillsUniqueness.Geometry.NormalBallCurrent

noncomputable section
open Set Metric Filter
open CoordinateCurvature Spatial.RadialCollarMaps
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

variable {rank : ℕ}

/-- The current whose divergence gives the flat Hodge energy difference. -/
def current (A : MatrixConnection rank) (x : EuclideanFour) (i : Fin 4) : ℝ :=
  ∑ j, (inner ℝ (A x i) (derivativeArray A x j j) -
    inner ℝ (A x j) (derivativeArray A x j i))

/-- Contraction with the unnormalised outward radius vector. -/
def normalContraction (x₀ : EuclideanFour) (A : MatrixConnection rank)
    (x : EuclideanFour) : MatrixFiber rank :=
  ∑ i, (x - x₀) i • A x i

/-- A function vanishing on the sphere has derivative depending only
on the radial component. This is derived by differentiating its composition
with the actual radial projection onto that sphere. -/
theorem derivative_radial_of_zero_on_sphere {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x₀ : EuclideanFour) {r : ℝ} (hr : 0 < r) {f : EuclideanFour → V}
    (hzero : ∀ y ∈ sphere x₀ r, f y = 0) {x : EuclideanFour}
    (hx : x ∈ sphere x₀ r) (hf : DifferentiableAt ℝ f x) (v : EuclideanFour) :
    fderiv ℝ f x v = fderiv ℝ f x (radialProjection x₀ x v) := by
  have hnorm : ‖x - x₀‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hx
  have hne : x ≠ x₀ := by
    intro he
    simp only [he, sub_self, norm_zero] at hnorm
    linarith
  have hmaps (y : EuclideanFour) (hy : y ≠ x₀) : radialMap x₀ r 0 y ∈ sphere x₀ r := by
    rw [mem_sphere, dist_eq_norm, norm_radialMap_sub x₀ hy (by simpa using hr.le)]
    simp
  have hev : (fun y => f (radialMap x₀ r 0 y)) =ᶠ[𝓝 x] fun _ => (0 : V) := by
    filter_upwards [isOpen_ne.mem_nhds hne] with y hy
    exact hzero _ (hmaps y hy)
  have hc : HasFDerivAt (fun y => f (radialMap x₀ r 0 y)) 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : V) x).congr_of_eventuallyEq hev
  have hf' : HasFDerivAt f (fderiv ℝ f x) (radialMap x₀ r 0 x) := by
    rw [radialMap_eq_self_of_norm_eq x₀ hr hnorm]
    exact hf.hasFDerivAt
  have hd := hf'.comp x (hasFDerivAt_radialMap_sphere x₀ hr hnorm (k := 0))
  have he := congrArg (fun L : EuclideanFour →L[ℝ] V => L v) (hd.unique hc)
  simp only [zero_add, one_smul, ContinuousLinearMap.comp_apply,
    sub_apply, ContinuousLinearMap.id_apply,
    zero_apply, map_sub, sub_eq_zero] at he
  exact he

theorem contDiff_normalContraction (x₀ : EuclideanFour) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) :
    ContDiff ℝ 1 (normalContraction x₀ A) := by
  apply ContDiff.sum
  intro i _
  exact (((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).contDiff.comp
    (contDiff_id.sub contDiff_const)).smul (hA i))

/-- The product rule for the actual differentiated normal contraction. -/
theorem derivative_normalContraction (x₀ : EuclideanFour) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (x v : EuclideanFour) :
    fderiv ℝ (normalContraction x₀ A) x v =
      ∑ i, ((x - x₀) i • fderiv ℝ (fun y => A y i) x v + v i • A x i) := by
  have hi (i : Fin 4) : HasFDerivAt (fun y => (y - x₀) i • A y i)
      ((x - x₀) i • fderiv ℝ (fun y => A y i) x +
        (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).smulRight (A x i)) x := by
    simpa only [Pi.smul_def', PiLp.sub_apply, PiLp.proj_apply] using
      (((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).hasFDerivAt.sub_const (x₀ i)).smul
        ((hA i).differentiable (by simp) x).hasFDerivAt)
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)
  have he := congrArg (fun L : EuclideanFour →L[ℝ] MatrixFiber rank => L v) hs.fderiv
  change (fderiv ℝ (fun y => ∑ i, (y - x₀) i • A y i) x) v = _
  simpa only [normalContraction, sum_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply] using he

theorem derivative_normalContraction_basis (x₀ : EuclideanFour) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (x : EuclideanFour) (j : Fin 4) :
    fderiv ℝ (normalContraction x₀ A) x (EuclideanSpace.basisFun (Fin 4) ℝ j) =
      A x j + ∑ i, (x - x₀) i • derivativeArray A x j i := by
  rw [derivative_normalContraction x₀ A hA]
  simp only [derivativeArray, Finset.sum_add_distrib, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, ite_smul, one_smul, zero_smul]
  simp [add_comm]

/-- The sum of pairings with differentiated normal contraction vanishes
on the sphere. Tangential differentiation is derived from the sphere
condition itself, not added as a separate boundary hypothesis. -/
theorem normal_derivative_pairing_zero (x₀ : EuclideanFour) {r : ℝ} (hr : 0 < r)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (hnormal : ∀ y ∈ sphere x₀ r, normalContraction x₀ A y = 0)
    {x : EuclideanFour} (hx : x ∈ sphere x₀ r) :
    (∑ j, inner ℝ (A x j)
      (fderiv ℝ (normalContraction x₀ A) x (EuclideanSpace.basisFun (Fin 4) ℝ j))) = 0 := by
  let dN := fderiv ℝ (normalContraction x₀ A) x
  have hproj (j : Fin 4) : dN (EuclideanSpace.basisFun (Fin 4) ℝ j) =
      dN (radialProjection x₀ x (EuclideanSpace.basisFun (Fin 4) ℝ j)) :=
    derivative_radial_of_zero_on_sphere x₀ hr hnormal hx
      ((contDiff_normalContraction x₀ A hA).differentiable (by simp) x) _
  change (∑ j, inner ℝ (A x j) (dN (EuclideanSpace.basisFun (Fin 4) ℝ j))) = 0
  calc
    _ = (‖x - x₀‖ ^ 2)⁻¹ * inner ℝ (normalContraction x₀ A x) (dN (x - x₀)) := by
      change _ = (‖x - x₀‖ ^ 2)⁻¹ * inner ℝ (∑ i, (x - x₀) i • A x i) (dN (x - x₀))
      rw [sum_inner, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hproj j, radialProjection_apply, EuclideanSpace.inner_basisFun_real, map_smul,
        real_inner_smul_right, real_inner_smul_left]
      ring
    _ = 0 := by rw [hnormal x hx, inner_zero_left, mul_zero]

/-- Exact outward boundary current identity for a C1 connection with
vanishing normal component. The radius vector is not normalised, so the
right-hand side is exactly the sum of coefficient norm squares. -/
theorem normal_current_eq (x₀ : EuclideanFour) {r : ℝ} (hr : 0 < r)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (hnormal : ∀ y ∈ sphere x₀ r, normalContraction x₀ A y = 0)
    {x : EuclideanFour} (hx : x ∈ sphere x₀ r) :
    (∑ i, (x - x₀) i * current A x i) = ∑ i, ‖A x i‖ ^ 2 := by
  have hfirst (j : Fin 4) :
      (∑ i, (x - x₀) i * inner ℝ (A x i) (derivativeArray A x j j)) = 0 := by
    have h := congrArg (fun v => inner ℝ v (derivativeArray A x j j)) (hnormal x hx)
    simpa only [normalContraction, sum_inner, real_inner_smul_left, inner_zero_left] using h
  have hsecond (j : Fin 4) :
      (∑ i, (x - x₀) i * inner ℝ (A x j) (derivativeArray A x j i)) =
        inner ℝ (A x j)
          (fderiv ℝ (normalContraction x₀ A) x (EuclideanSpace.basisFun (Fin 4) ℝ j)) -
          ‖A x j‖ ^ 2 := by
    rw [derivative_normalContraction_basis x₀ A hA, inner_add_right,
      inner_sum, real_inner_self_eq_norm_sq]
    simp only [real_inner_smul_right]
    ring
  calc
    _ = ∑ j, ((∑ i, (x - x₀) i * inner ℝ (A x i) (derivativeArray A x j j)) -
        ∑ i, (x - x₀) i * inner ℝ (A x j) (derivativeArray A x j i)) := by
      simp only [current, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      congr 1 <;> exact Finset.sum_comm
    _ = ∑ j, (‖A x j‖ ^ 2 - inner ℝ (A x j)
        (fderiv ℝ (normalContraction x₀ A) x (EuclideanSpace.basisFun (Fin 4) ℝ j))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hfirst j, hsecond j]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, normal_derivative_pairing_zero x₀ hr A hA hnormal hx, sub_zero]

theorem normal_current_nonneg (x₀ : EuclideanFour) {r : ℝ} (hr : 0 < r)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (hnormal : ∀ y ∈ sphere x₀ r, normalContraction x₀ A y = 0)
    {x : EuclideanFour} (hx : x ∈ sphere x₀ r) :
    0 ≤ ∑ i, (x - x₀) i * current A x i := by
  rw [normal_current_eq x₀ hr A hA hnormal hx]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end
end YangMillsUniqueness.Geometry.NormalBallCurrent
