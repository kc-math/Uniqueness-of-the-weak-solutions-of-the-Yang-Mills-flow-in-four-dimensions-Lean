import YangMillsUniqueness.Geometry.CoordinateGauge

/-! Actual curvature gauge covariance for smooth germs on an open
coordinate domain. Only the local inverse identity is used; no globally
smooth extension of a transition gauge is assumed. -/

namespace YangMillsUniqueness.Geometry.LocalCoordinateGauge
noncomputable section
open Filter CoordinateGauge
open scoped ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000

section Calculus
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing V] [InnerProductSpace ℝ V]

theorem contDiffAt_mul {f g : X → V} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => f y*g y) x := by
  simpa only [Function.comp_def, Reuse.realMultiplication_apply] using
    (((Reuse.realMultiplication (V := V)).contDiff.contDiffAt).comp x hf).clm_apply hg

theorem directional_inverse_at {u v : X → V} {x : X}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (huv : u x*v x=1) (hvu : (fun y => v y*u y) =ᶠ[𝓝 x] fun _ => 1) (w : X) :
    fderiv ℝ v x w= -(v x*fderiv ℝ u x w*v x) := by
  have hzero : fderiv ℝ (fun y => v y*u y) x w=0 := by
    rw [hvu.fderiv_eq (𝕜 := ℝ)]
    simp
  rw [Calculus.directional_mul (hv.differentiableAt (by simp))
    (hu.differentiableAt (by simp)) w] at hzero
  have h := congrArg (fun z : V => z*v x) hzero
  simp only [add_mul,mul_assoc,huv,mul_one,zero_mul] at h
  simpa only [mul_assoc] using eq_neg_of_add_eq_zero_left h

theorem directional_commute_at {f : X → V} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (w z : X) :
    fderiv ℝ (fun y => fderiv ℝ f y z) x w=
      fderiv ℝ (fun y => fderiv ℝ f y w) x z := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply hdf (differentiableAt_const z),
    fderiv_clm_apply hdf (differentiableAt_const w)]
  have hsmooth : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  simpa using hf.isSymmSndFDerivAt hsmooth w z
end Calculus

variable {rank : ℕ}
theorem curvature_gaugeTransform_at
    (A : MatrixConnection rank) (u v : EuclideanFour → MatrixFiber rank)
    (x : EuclideanFour)
    (hA : ∀ i, ContDiffAt ℝ ∞ (fun y => A y i) x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (huv : u x * v x = 1) (hvu : (fun y => v y*u y) =ᶠ[𝓝 x] fun _ => 1) (i j : Fin 4) :
    CoordinateCurvature.curvature (gaugeTransform A u v) x i j =
      v x * CoordinateCurvature.curvature A x i j * u x := by
  have hdu (l : Fin 4) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 4) ℝ l)) x :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hdi (l m : Fin 4) :
      fderiv ℝ (fun y => gaugeTransform A u v y m) x (EuclideanSpace.basisFun (Fin 4) ℝ l) =
        ((-(v x * fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ l) * v x) * A x m +
          v x * fderiv ℝ (fun y => A y m) x (EuclideanSpace.basisFun (Fin 4) ℝ l)) * u x +
            v x * A x m * fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ l)) +
          (-(v x * fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ l) * v x) * fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ m) +
            v x * fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 4) ℝ m)) x (EuclideanSpace.basisFun (Fin 4) ℝ l)) := by
    unfold gaugeTransform
    rw [fderiv_fun_add
      ((contDiffAt_mul
        (contDiffAt_mul hv (hA m)) hu).differentiableAt (by simp))
      ((contDiffAt_mul hv (hdu m)).differentiableAt (by simp))]
    simp only [add_apply]
    rw [Calculus.directional_mul
      ((contDiffAt_mul hv (hA m)).differentiableAt (by simp))
      (hu.differentiableAt (by simp)),
      Calculus.directional_mul (hv.differentiableAt (by simp))
        ((hA m).differentiableAt (by simp)),
      Calculus.directional_mul (hv.differentiableAt (by simp))
        ((hdu m).differentiableAt (by simp)),
      directional_inverse_at hu hv huv hvu]
  simp only [CoordinateCurvature.curvature, CoordinateCurvature.derivativeArray, hdi]
  rw [directional_commute_at hu (EuclideanSpace.basisFun (Fin 4) ℝ j) (EuclideanSpace.basisFun (Fin 4) ℝ i)]
  exact Algebra.curvature (u x) (v x) (A x i) (A x j)
    (fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) (fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ j))
    (fderiv ℝ (fun y => A y j) x (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (fderiv ℝ (fun y => A y i) x (EuclideanSpace.basisFun (Fin 4) ℝ j))
    (fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 4) ℝ j)) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) huv


theorem curvature_congr_germ {A B : MatrixConnection rank} {x : EuclideanFour}
    (h : ∀ a : Fin 4, (fun y => A y a) =ᶠ[𝓝 x] fun y => B y a) (i j : Fin 4) :
    CoordinateCurvature.curvature A x i j=CoordinateCurvature.curvature B x i j := by
  simp only [CoordinateCurvature.curvature,CoordinateCurvature.derivativeArray,
    (h i).fderiv_eq (𝕜 := ℝ),(h j).fderiv_eq (𝕜 := ℝ),(h i).eq_of_nhds,(h j).eq_of_nhds]

theorem curvature_affine_orthogonal_on (A B : MatrixConnection rank)
    (Q : EuclideanFour → MatrixFiber rank) {V : Set EuclideanFour} (hV : IsOpen V)
    (hA : ∀ a : Fin 4, ContDiffOn ℝ ∞ (fun y => A y a) V)
    (hQ : ContDiffOn ℝ ∞ Q V)
    (horth : ∀ y∈V, Q y*MatrixFiber.transpose (Q y)=1)
    (hB : ∀ y∈V, ∀ a : Fin 4, B y a=
      -(fderiv ℝ Q y (EuclideanSpace.single a 1)*MatrixFiber.transpose (Q y))+
        Q y*A y a*MatrixFiber.transpose (Q y))
    {x : EuclideanFour} (hx : x∈V) (i j : Fin 4) :
    CoordinateCurvature.curvature B x i j=
      Q x*CoordinateCurvature.curvature A x i j*MatrixFiber.transpose (Q x) := by
  let u := fun y => MatrixFiber.transpose (Q y)
  have hu : ContDiffOn ℝ ∞ u V := MatrixFiber.transposeL.contDiff.comp_contDiffOn hQ
  have hg (a : Fin 4) : (fun y => B y a) =ᶠ[𝓝 x] fun y => gaugeTransform A u Q y a := by
    filter_upwards [hV.mem_nhds hx] with y hy
    have hQa := hQ.contDiffAt (hV.mem_nhds hy)
    have hua := hu.contDiffAt (hV.mem_nhds hy)
    have hprod : (fun z => u z*Q z) =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [hV.mem_nhds hy] with z hz
      exact orthogonal_inverse (Q z) (horth z hz)
    have hd := directional_inverse_at hQa hua (horth y hy) hprod (EuclideanSpace.basisFun (Fin 4) ℝ a)
    have he : Q y*fderiv ℝ u y (EuclideanSpace.basisFun (Fin 4) ℝ a)=
        -(fderiv ℝ Q y (EuclideanSpace.basisFun (Fin 4) ℝ a)*u y) := by
      have hc := congrArg (fun D : MatrixFiber rank => Q y*D) hd
      simpa only [mul_neg,← mul_assoc,show Q y*u y=1 from horth y hy,one_mul] using hc
    rw [hB y hy a]
    simp only [gaugeTransform,EuclideanSpace.basisFun_apply] at he ⊢
    change _=Q y*A y a*u y+Q y*fderiv ℝ u y (EuclideanSpace.single a 1)
    rw [he]
    exact add_comm _ _
  rw [curvature_congr_germ hg i j]
  exact curvature_gaugeTransform_at A u Q x
    (fun a => (hA a).contDiffAt (hV.mem_nhds hx))
    (hu.contDiffAt (hV.mem_nhds hx)) (hQ.contDiffAt (hV.mem_nhds hx))
    (orthogonal_inverse (Q x) (horth x hx))
    (Filter.Eventually.mono (hV.mem_nhds hx) fun y hy => horth y hy) i j

end
end YangMillsUniqueness.Geometry.LocalCoordinateGauge
