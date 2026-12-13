import YangMillsUniqueness.Geometry.MetricChristoffelCurvature
import YangMillsUniqueness.Gauge.SmoothFamilyLpCurvature
import YangMillsUniqueness.Geometry.NodeIntrinsicCurvatureDerivative

/-! Literal time variation of jointly smooth source curvature and its
first intrinsic derivative. No evolution equation is assumed. -/
namespace YangMillsUniqueness.Geometry.JointSmoothCurvatureTimeVariation
noncomputable section
open CoordinateCurvature CoordinateCovariant CoordinateGauge Set Filter
open scoped ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ}
abbrev SpaceTime := ℝ×EuclideanFour

def timeDerivative (φ : SpaceTime → MatrixFiber rank) (z : SpaceTime) : MatrixFiber rank :=
  fderiv ℝ φ z (1,0)

theorem time_smooth (φ : SpaceTime → MatrixFiber rank) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (timeDerivative φ) :=
  (hφ.fderiv_right (by simp)).clm_apply contDiff_const

theorem hasDerivAt_time (φ : SpaceTime → MatrixFiber rank) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (t : ℝ) (x : EuclideanFour) : HasDerivAt (fun τ => φ (τ,x)) (timeDerivative φ (t,x)) t := by
  exact (hφ.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

theorem time_add (φ ψ : SpaceTime → MatrixFiber rank)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (z : SpaceTime) :
    timeDerivative (fun y => φ y+ψ y) z=timeDerivative φ z+timeDerivative ψ z := by
  unfold timeDerivative
  rw [fderiv_fun_add (hφ.differentiable (by simp) z) (hψ.differentiable (by simp) z)]
  rfl

theorem time_sub (φ ψ : SpaceTime → MatrixFiber rank)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (z : SpaceTime) :
    timeDerivative (fun y => φ y-ψ y) z=timeDerivative φ z-timeDerivative ψ z := by
  unfold timeDerivative
  rw [fderiv_fun_sub (hφ.differentiable (by simp) z) (hψ.differentiable (by simp) z)]
  rfl

theorem time_commutator (φ ψ : SpaceTime → MatrixFiber rank)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (z : SpaceTime) :
    timeDerivative (fun y => ⁅φ y,ψ y⁆) z=⁅timeDerivative φ z,ψ z⁆+⁅φ z,timeDerivative ψ z⁆ := by
  unfold timeDerivative
  simp only [Ring.lie_def]
  have h1 := Calculus.contDiff_mul hφ hψ
  have h2 := Calculus.contDiff_mul hψ hφ
  rw [fderiv_fun_sub (h1.differentiable (by simp) z) (h2.differentiable (by simp) z),
    sub_apply,Calculus.directional_mul (hφ.differentiable (by simp) z)
      (hψ.differentiable (by simp) z),Calculus.directional_mul (hψ.differentiable (by simp) z)
      (hφ.differentiable (by simp) z)]
  abel

theorem time_spatial (φ : SpaceTime → MatrixFiber rank) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (z : SpaceTime) (v : EuclideanFour) :
    timeDerivative (fun y => fderiv ℝ (fun x => φ (y.1,x)) y.2 v) z=
      fderiv ℝ (fun x => timeDerivative φ (z.1,x)) z.2 v := by
  have he : (fun y : SpaceTime => fderiv ℝ (fun x => φ (y.1,x)) y.2 v)=
      fun y => fderiv ℝ φ y (0,v) := funext (fun y =>
    JointSmoothGaugeTransform.spatial_fderiv φ (hφ.differentiable (by simp)) y v)
  rw [he]
  unfold timeDerivative
  rw [Calculus.directional_commute hφ z (1,0) (0,v)]
  exact (JointSmoothGaugeTransform.spatial_fderiv (timeDerivative φ)
    ((time_smooth φ hφ).differentiable (by simp)) z v).symm

section Global
variable (A : ℝ → MatrixConnection rank)
  (hA : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun z : SpaceTime => A z.1 z.2 i))

def velocity (t : ℝ) (x : EuclideanFour) (i : Fin 4) : MatrixFiber rank :=
  timeDerivative (fun z : SpaceTime => A z.1 z.2 i) (t,x)

include hA in
theorem velocity_eq_deriv (t : ℝ) (x : EuclideanFour) (i : Fin 4) :
    velocity A t x i=deriv (fun τ => A τ x i) t :=
  (hasDerivAt_time _ (hA i) t x).deriv.symm

include hA in
theorem joint_velocity (i : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun z : SpaceTime => velocity A z.1 z.2 i) :=
  time_smooth _ (hA i)

def curvatureVelocity (t : ℝ) (x : EuclideanFour) (i j : Fin 4) : MatrixFiber rank :=
  derivative (A t) (fun y => velocity A t y j) x i-derivative (A t) (fun y => velocity A t y i) x j

include hA in
theorem curvature_time (z : SpaceTime) (i j : Fin 4) :
    timeDerivative (fun y : SpaceTime => curvature (A y.1) y.2 i j) z=curvatureVelocity A z.1 z.2 i j := by
  have hd (k l : Fin 4) := JointSmoothGaugeTransform.contDiff_spatial_fderiv
    (fun y : SpaceTime => A y.1 y.2 l) (hA l) (EuclideanSpace.basisFun (Fin 4) ℝ k)
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun y : SpaceTime => ⁅A y.1 y.2 i,A y.1 y.2 j⁆) := by
    simpa only [Ring.lie_def] using (Calculus.contDiff_mul (hA i) (hA j)).sub (Calculus.contDiff_mul (hA j) (hA i))
  change timeDerivative (fun y : SpaceTime => (derivativeArray (A y.1) y.2 i j-
    derivativeArray (A y.1) y.2 j i)+⁅A y.1 y.2 i,A y.1 y.2 j⁆) z=_
  dsimp only [derivativeArray]
  rw [time_add _ _ ((hd i j).sub (hd j i)) hc,time_sub _ _ (hd i j) (hd j i)]
  rw [time_commutator _ _ (hA i) (hA j)]
  dsimp only [derivativeArray]
  rw [time_spatial _ (hA j),time_spatial _ (hA i)]
  simp only [curvatureVelocity,derivative,velocity,Ring.lie_def]
  noncomm_ring

include hA in
theorem curvature_hasDerivAt (t : ℝ) (x : EuclideanFour) (i j : Fin 4) :
    HasDerivAt (fun τ => curvature (A τ) x i j) (curvatureVelocity A t x i j) t := by
  have h := hasDerivAt_time _ (Gauge.SmoothFamilyLpCurvature.joint_curvature A hA i j) t x
  rw [curvature_time A hA] at h
  exact h

variable (φ : SpaceTime → MatrixFiber rank) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)

include hA hφ in
theorem joint_covariant (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : SpaceTime => derivative (A z.1) (fun y => φ (z.1,y)) z.2 i) :=
  (JointSmoothGaugeTransform.contDiff_spatial_fderiv φ hφ (EuclideanSpace.basisFun (Fin 4) ℝ i)).add
    ((Calculus.contDiff_mul (hA i) hφ).sub (Calculus.contDiff_mul hφ (hA i)))

include hA hφ in
theorem covariant_time (z : SpaceTime) (i : Fin 4) :
    timeDerivative (fun y : SpaceTime => derivative (A y.1) (fun x => φ (y.1,x)) y.2 i) z=
      derivative (A z.1) (fun x => timeDerivative φ (z.1,x)) z.2 i+⁅velocity A z.1 z.2 i,φ z⁆ := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun y : SpaceTime => ⁅A y.1 y.2 i,φ y⁆) := by
    simpa only [Ring.lie_def] using (Calculus.contDiff_mul (hA i) hφ).sub (Calculus.contDiff_mul hφ (hA i))
  change timeDerivative (fun y : SpaceTime => fderiv ℝ (fun x => φ (y.1,x)) y.2
    (EuclideanSpace.basisFun (Fin 4) ℝ i)+⁅A y.1 y.2 i,φ y⁆) z=_
  rw [time_add _ _ (JointSmoothGaugeTransform.contDiff_spatial_fderiv φ hφ _) hc,
    time_spatial φ hφ,time_commutator _ _ (hA i) hφ]
  simp only [derivative,velocity]
  abel

include hA hφ in
theorem covariant_hasDerivAt (t : ℝ) (x : EuclideanFour) (i : Fin 4) :
    HasDerivAt (fun τ => derivative (A τ) (fun y => φ (τ,y)) x i)
      (derivative (A t) (fun y => timeDerivative φ (t,y)) x i+⁅velocity A t x i,φ (t,x)⁆) t := by
  have h := hasDerivAt_time _ (joint_covariant A hA φ hφ i) t x
  rw [covariant_time A hA φ hφ] at h
  exact h

/-- Both curvature covector slots are corrected; the derivative slot is
that of this first derivative, not an extra curvature slot. -/
def tensorDerivative (g : MetricChristoffelCurvature.MetricField) (a : MatrixConnection rank)
    (F : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank) (x : EuclideanFour) (k i j : Fin 4) : MatrixFiber rank :=
  derivative a (fun y => F y i j) x k-
    (∑ l : Fin 4,MetricChristoffelCurvature.christoffel g x l k i • F x l j)-
    ∑ l : Fin 4,MetricChristoffelCurvature.christoffel g x l k j • F x i l

variable (g : MetricChristoffelCurvature.MetricField)

include hA in
theorem intrinsic_hasDerivAt (t : ℝ) (x : EuclideanFour) (k i j : Fin 4) :
    HasDerivAt (fun τ => MetricChristoffelCurvature.derivativeCurvature g (A τ) x k i j)
      (tensorDerivative g (A t) (fun y a b => curvatureVelocity A t y a b) x k i j+
        ⁅velocity A t x k,curvature (A t) x i j⁆) t := by
  have hc := covariant_hasDerivAt A hA (fun z : SpaceTime => curvature (A z.1) z.2 i j)
    (Gauge.SmoothFamilyLpCurvature.joint_curvature A hA i j) t x k
  have ht : (fun y => timeDerivative (fun z : SpaceTime => curvature (A z.1) z.2 i j) (t,y))=
      fun y => curvatureVelocity A t y i j := funext (fun y => curvature_time A hA (t,y) i j)
  rw [ht] at hc
  have h1 : HasDerivAt (fun τ => ∑ l : Fin 4,MetricChristoffelCurvature.christoffel g x l k i • curvature (A τ) x l j)
      (∑ l : Fin 4,MetricChristoffelCurvature.christoffel g x l k i • curvatureVelocity A t x l j) t :=
    HasDerivAt.fun_sum (fun l _ => HasDerivAt.fun_const_smul _ (curvature_hasDerivAt A hA t x l j))
  have h2 : HasDerivAt (fun τ => ∑ l : Fin 4,MetricChristoffelCurvature.christoffel g x l k j • curvature (A τ) x i l)
      (∑ l : Fin 4,MetricChristoffelCurvature.christoffel g x l k j • curvatureVelocity A t x i l) t :=
    HasDerivAt.fun_sum (fun l _ => HasDerivAt.fun_const_smul _ (curvature_hasDerivAt A hA t x i l))
  convert (hc.sub h1).sub h2 using 1
  · funext τ
    simp only [MetricChristoffelCurvature.derivativeCurvature,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
  · dsimp only [tensorDerivative]
    abel

end Global

section Germ
variable {A B : ℝ → MatrixConnection rank} {z : SpaceTime}

theorem time_germ {φ ψ : SpaceTime → MatrixFiber rank} (h : φ =ᶠ[𝓝 z] ψ) :
    timeDerivative φ =ᶠ[𝓝 z] timeDerivative ψ :=
  (h.fderiv (𝕜 := ℝ)).mono (fun _ he => congrArg (fun L : SpaceTime →L[ℝ] MatrixFiber rank => L (1,0)) he)

theorem spatial_germ {φ ψ : SpaceTime → MatrixFiber rank} (h : φ =ᶠ[𝓝 z] ψ) (v : EuclideanFour) :
    (fun w : SpaceTime => fderiv ℝ (fun y => φ (w.1,y)) w.2 v) =ᶠ[𝓝 z]
      fun w : SpaceTime => fderiv ℝ (fun y => ψ (w.1,y)) w.2 v := by
  filter_upwards [h.eventuallyEq_nhds] with w hw
  have he := hw.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto w.2)
  exact congrArg (fun L : EuclideanFour →L[ℝ] MatrixFiber rank => L v) (he.fderiv_eq (𝕜 := ℝ))

theorem curvature_germ (h : ∀ i,(fun w : SpaceTime => A w.1 w.2 i) =ᶠ[𝓝 z] fun w => B w.1 w.2 i)
    (i j : Fin 4) : (fun w : SpaceTime => curvature (A w.1) w.2 i j) =ᶠ[𝓝 z]
      fun w => curvature (B w.1) w.2 i j := by
  filter_upwards [h i,h j,spatial_germ (h j) (EuclideanSpace.basisFun (Fin 4) ℝ i),
    spatial_germ (h i) (EuclideanSpace.basisFun (Fin 4) ℝ j)] with w hi hj h1 h2
  dsimp only [curvature,derivativeArray]
  rw [h1,h2,hi,hj]

theorem velocity_germ (h : ∀ i,(fun w : SpaceTime => A w.1 w.2 i) =ᶠ[𝓝 z] fun w => B w.1 w.2 i)
    (i : Fin 4) : (fun w : SpaceTime => velocity A w.1 w.2 i) =ᶠ[𝓝 z] fun w => velocity B w.1 w.2 i :=
  time_germ (h i)

theorem covariant_germ {φ ψ : SpaceTime → MatrixFiber rank}
    (hA : ∀ i,(fun w : SpaceTime => A w.1 w.2 i) =ᶠ[𝓝 z] fun w => B w.1 w.2 i)
    (hφ : φ =ᶠ[𝓝 z] ψ) (k : Fin 4) :
    (fun w : SpaceTime => derivative (A w.1) (fun y => φ (w.1,y)) w.2 k) =ᶠ[𝓝 z]
      fun w => derivative (B w.1) (fun y => ψ (w.1,y)) w.2 k := by
  filter_upwards [hA k,hφ,spatial_germ hφ (EuclideanSpace.basisFun (Fin 4) ℝ k)] with w ha hf hd
  dsimp only [derivative]
  rw [hd,ha,hf]

theorem curvatureVelocity_germ (h : ∀ i,(fun w : SpaceTime => A w.1 w.2 i) =ᶠ[𝓝 z] fun w => B w.1 w.2 i)
    (i j : Fin 4) : (fun w : SpaceTime => curvatureVelocity A w.1 w.2 i j) =ᶠ[𝓝 z]
      fun w => curvatureVelocity B w.1 w.2 i j :=
  (covariant_germ h (velocity_germ h j) i).sub (covariant_germ h (velocity_germ h i) j)

theorem tensorDerivative_germ {F H : SpaceTime → Fin 4 → Fin 4 → MatrixFiber rank}
    (hA : ∀ i,(fun w : SpaceTime => A w.1 w.2 i) =ᶠ[𝓝 z] fun w => B w.1 w.2 i)
    (hF : ∀ i j,(fun w : SpaceTime => F w i j) =ᶠ[𝓝 z] fun w => H w i j)
    (g : MetricChristoffelCurvature.MetricField) (k i j : Fin 4) :
    (fun w : SpaceTime => tensorDerivative g (A w.1) (fun y a b => F (w.1,y) a b) w.2 k i j) =ᶠ[𝓝 z]
      fun w => tensorDerivative g (B w.1) (fun y a b => H (w.1,y) a b) w.2 k i j := by
  filter_upwards [covariant_germ hA (hF i j) k,
    Filter.eventually_all.mpr (fun a : Fin 4 => Filter.eventually_all.mpr (fun b : Fin 4 => hF a b))] with w hd hf
  dsimp only [tensorDerivative]
  rw [hd]
  simp_rw [hf]

theorem intrinsic_germ (h : ∀ i,(fun w : SpaceTime => A w.1 w.2 i) =ᶠ[𝓝 z] fun w => B w.1 w.2 i)
    (g : MetricChristoffelCurvature.MetricField) (k i j : Fin 4) :
    (fun w : SpaceTime => MetricChristoffelCurvature.derivativeCurvature g (A w.1) w.2 k i j) =ᶠ[𝓝 z]
      fun w => MetricChristoffelCurvature.derivativeCurvature g (B w.1) w.2 k i j :=
  tensorDerivative_germ h (curvature_germ h) g k i j

theorem intrinsicVariation_germ (h : ∀ i,(fun w : SpaceTime => A w.1 w.2 i) =ᶠ[𝓝 z] fun w => B w.1 w.2 i)
    (g : MetricChristoffelCurvature.MetricField) (k i j : Fin 4) :
    (fun w : SpaceTime => tensorDerivative g (A w.1) (fun y a b => curvatureVelocity A w.1 y a b) w.2 k i j+
      ⁅velocity A w.1 w.2 k,curvature (A w.1) w.2 i j⁆) =ᶠ[𝓝 z]
    fun w => tensorDerivative g (B w.1) (fun y a b => curvatureVelocity B w.1 y a b) w.2 k i j+
      ⁅velocity B w.1 w.2 k,curvature (B w.1) w.2 i j⁆ := by
  filter_upwards [tensorDerivative_germ h (curvatureVelocity_germ h) g k i j,
    velocity_germ h k,curvature_germ h i j] with w hd hv hF
  rw [hd,hv,hF]
end Germ

section Local
open Manifold
variable (A : ℝ → MatrixConnection rank) {U : Set SpaceTime} (hU : IsOpen U)
  (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpaceTime => A z.1 z.2 i) U)

include hU hA in
theorem exists_smooth_germ {z : SpaceTime} (hz : z∈U) :
    ∃ B : ℝ → MatrixConnection rank,
      (∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun w : SpaceTime => B w.1 w.2 i)) ∧
      ∀ i,(fun w : SpaceTime => B w.1 w.2 i) =ᶠ[𝓝 z] fun w => A w.1 w.2 i := by
  obtain ⟨χ,h0,h1,_h01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓘(ℝ,SpaceTime))
    hU.isClosed_compl isClosed_singleton (show Disjoint Uᶜ {z} from
      disjoint_left.mpr (fun _ hx hy => hx (mem_singleton_iff.mp hy ▸ hz)))
  let B : ℝ → MatrixConnection rank := fun t x i => χ (t,x) • A t x i
  refine ⟨B,?_,?_⟩
  · intro i
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w∈U
    · exact χ.contMDiff.contDiff.contDiffAt.smul ((hA i).contDiffAt (hU.mem_nhds hw))
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet hw)] with y hy
      dsimp only [B]
      rw [hy,zero_smul]
  · intro i
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet (mem_singleton z))] with w hw
    dsimp only [B]
    rw [hw,one_smul]
include hU hA in
theorem velocity_eq_deriv_on {t : ℝ} {x : EuclideanFour} (hz : (t,x)∈U) (i : Fin 4) :
    velocity A t x i=deriv (fun τ => A τ x i) t := by
  have h := ((hA i).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  exact (h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv.symm

include hU hA in
theorem curvature_hasDerivAt_on {t : ℝ} {x : EuclideanFour} (hz : (t,x)∈U) (i j : Fin 4) :
    HasDerivAt (fun τ => curvature (A τ) x i j) (curvatureVelocity A t x i j) t := by
  obtain ⟨B,hB,he⟩ := exists_smooth_germ A hU hA hz
  have h := curvature_hasDerivAt B hB t x i j
  rw [(curvatureVelocity_germ he i j).eq_of_nhds] at h
  exact h.congr_of_eventuallyEq ((curvature_germ he i j).comp_tendsto
    ((continuous_id.prodMk continuous_const).tendsto t)).symm

include hU hA in
theorem intrinsic_hasDerivAt_on (g : MetricChristoffelCurvature.MetricField)
    {t : ℝ} {x : EuclideanFour} (hz : (t,x)∈U) (k i j : Fin 4) :
    HasDerivAt (fun τ => MetricChristoffelCurvature.derivativeCurvature g (A τ) x k i j)
      (tensorDerivative g (A t) (fun y a b => curvatureVelocity A t y a b) x k i j+
        ⁅velocity A t x k,curvature (A t) x i j⁆) t := by
  obtain ⟨B,hB,he⟩ := exists_smooth_germ A hU hA hz
  have h := intrinsic_hasDerivAt B hB g t x k i j
  rw [(intrinsicVariation_germ he g k i j).eq_of_nhds] at h
  exact h.congr_of_eventuallyEq ((intrinsic_germ he g k i j).comp_tendsto
    ((continuous_id.prodMk continuous_const).tendsto t)).symm

include hU hA in
theorem curvature_deriv_on {t : ℝ} {x : EuclideanFour} (hz : (t,x)∈U) (i j : Fin 4) :
    deriv (fun τ => curvature (A τ) x i j) t=curvatureVelocity A t x i j :=
  (curvature_hasDerivAt_on A hU hA hz i j).deriv

include hU hA in
theorem intrinsic_deriv_on (g : MetricChristoffelCurvature.MetricField)
    {t : ℝ} {x : EuclideanFour} (hz : (t,x)∈U) (k i j : Fin 4) :
    deriv (fun τ => MetricChristoffelCurvature.derivativeCurvature g (A τ) x k i j) t=
      tensorDerivative g (A t) (fun y a b => curvatureVelocity A t y a b) x k i j+
        ⁅velocity A t x k,curvature (A t) x i j⁆ :=
  (intrinsic_hasDerivAt_on A hU hA g hz k i j).deriv

include hU hA in
theorem joint_curvature_on (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpaceTime => curvature (A z.1) z.2 i j) U := by
  intro z hz
  obtain ⟨B,hB,he⟩ := exists_smooth_germ A hU hA hz
  exact ((Gauge.SmoothFamilyLpCurvature.joint_curvature B hB i j).contDiffAt.congr_of_eventuallyEq
    (curvature_germ he i j).symm).contDiffWithinAt

include hU hA in
theorem joint_covariant_curvature_on (k i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpaceTime => derivative (A z.1)
      (fun y => curvature (A z.1) y i j) z.2 k) U := by
  intro z hz
  obtain ⟨B,hB,he⟩ := exists_smooth_germ A hU hA hz
  exact ((joint_covariant B hB (fun z : SpaceTime => curvature (B z.1) z.2 i j)
    (Gauge.SmoothFamilyLpCurvature.joint_curvature B hB i j) k).contDiffAt.congr_of_eventuallyEq
      (covariant_germ he (curvature_germ he i j) k).symm).contDiffWithinAt

include hU hA in
theorem joint_intrinsic_on (g : MetricChristoffelCurvature.MetricField) {W : Set EuclideanFour}
    (hΓ : ∀ l a b,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => MetricChristoffelCurvature.christoffel g x l a b) W)
    (hUW : ∀ z∈U,z.2∈W) (k i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpaceTime => MetricChristoffelCurvature.derivativeCurvature g (A z.1) z.2 k i j) U := by
  have hg (l a b : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : SpaceTime => MetricChristoffelCurvature.christoffel g z.2 l a b) U :=
    (hΓ l a b).comp contDiff_snd.contDiffOn hUW
  exact ((joint_covariant_curvature_on A hU hA k i j).sub (ContDiffOn.sum (fun l _ =>
    (hg l k i).smul (joint_curvature_on A hU hA l j)))).sub (ContDiffOn.sum (fun l _ =>
      (hg l k j).smul (joint_curvature_on A hU hA i l)))

section Manifold
open Bundle Manifold ManifoldTangentMetric
open scoped Bundle
variable {M : Type*} [TopologicalSpace M] [ChartedSpace EuclideanFour M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] (p : M)

include hU hA in
theorem actual_joint_intrinsic_on (hUtarget : ∀ z∈U,z.2∈(chartAt EuclideanFour p).target) (k i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpaceTime => MetricChristoffelCurvature.derivativeCurvature
      (metric p) (A z.1) z.2 k i j) U :=
  joint_intrinsic_on A hU hA (metric p) (fun l a b => NodeIntrinsicCurvatureDerivative.gamma_smooth (p := p) l a b)
    hUtarget k i j
end Manifold

end Local

end
end YangMillsUniqueness.Geometry.JointSmoothCurvatureTimeVariation
