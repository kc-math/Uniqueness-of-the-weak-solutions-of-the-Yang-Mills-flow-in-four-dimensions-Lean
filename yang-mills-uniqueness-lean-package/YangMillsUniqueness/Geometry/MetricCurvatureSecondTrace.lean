import YangMillsUniqueness.Geometry.MetricOneFormWeitzenbock
import YangMillsUniqueness.Geometry.SmoothMetricSourceEquationRecovery

/-! Exact full-metric second-curvature trace identities. The literal
second source retains the derivative slot and both curvature-slot
Christoffel corrections; no elliptic estimate is assumed. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureSecondTrace
noncomputable section
open Bundle Manifold Set Filter Spatial WeakCoulombAlignment
open CoordinateCurvature CoordinateCovariant ManifoldTangentMetric
open MetricChristoffelCurvature MetricTensorCovariantCommutation
open MetricCurvatureNoether MetricOneFormWeitzenbock
open JointSmoothCurvatureTimeVariation JointSmoothMetricCodifferentialTime
open scoped Topology ContDiff Bundle BigOperators Matrix
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace EuclideanFour M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)]
  (p : M) (A : MatrixConnection rank)
local notation "F₁" => derivativeCurvature (metric p) A
local notation "F₂" => NodeIntrinsicCurvatureDerivative.secondSource (p := p) A
local notation "Γ" => christoffel (metric p)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem first_skew (x : EuclideanFour) (n i j : Fin 4) : F₁ x n j i= -F₁ x n i j := by
  have hf : (fun y => CoordinateCurvature.curvature A y j i)=
      (fun y => -CoordinateCurvature.curvature A y i j) :=
    funext (fun y => CoordinateCurvature.curvature_skew A y i j)
  have h1 : (∑ l : Fin 4,Γ x l n j • CoordinateCurvature.curvature A x l i)=
      -(∑ l : Fin 4,Γ x l n j • CoordinateCurvature.curvature A x i l) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun l _ => by
      rw [CoordinateCurvature.curvature_skew A x i l,smul_neg])
  have h2 : (∑ l : Fin 4,Γ x l n i • CoordinateCurvature.curvature A x j l)=
      -(∑ l : Fin 4,Γ x l n i • CoordinateCurvature.curvature A x l j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun l _ => by
      rw [CoordinateCurvature.curvature_skew A x l j,smul_neg])
  unfold derivativeCurvature
  rw [hf,covariant_neg,h1,h2]
  abel

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem second_skew (x : EuclideanFour) (n m i j : Fin 4) : F₂ x j i n m= -F₂ x i j n m := by
  have hf : (fun y => F₁ y n j i)=(fun y => -F₁ y n i j) := funext (fun y => first_skew p A y n i j)
  have h1 : (∑ l : Fin 4,Γ x l m n • F₁ x l j i)= -(∑ l : Fin 4,Γ x l m n • F₁ x l i j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun l _ => by rw [first_skew p A x l i j,smul_neg])
  have h2 : (∑ l : Fin 4,Γ x l m j • F₁ x n l i)= -(∑ l : Fin 4,Γ x l m j • F₁ x n i l) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun l _ => by rw [first_skew p A x n i l,smul_neg])
  have h3 : (∑ l : Fin 4,Γ x l m i • F₁ x n j l)= -(∑ l : Fin 4,Γ x l m i • F₁ x n l j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun l _ => by rw [first_skew p A x n l j,smul_neg])
  unfold NodeIntrinsicCurvatureDerivative.secondSource
  rw [hf,covariant_neg,h1,h2,h3]
  abel

theorem derivative_add (f g : EuclideanFour → MatrixFiber rank) (x : EuclideanFour)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (m : Fin 4) :
    derivative A (fun y => f y+g y) x m=derivative A f x m+derivative A g x m := by
  unfold derivative
  rw [fderiv_fun_add hf hg]
  simp only [add_apply,Ring.lie_def,mul_add,add_mul]
  abel

variable (hA : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (fun y => A y j))

include hA in
theorem first_differentiable {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target)
    (n i j : Fin 4) : DifferentiableAt ℝ (fun y => F₁ y n i j) x :=
  ((NodeIntrinsicCurvatureDerivative.sourceFirst_smooth (p := p) A hA i j n).contDiffAt
    ((chartAt EuclideanFour p).open_target.mem_nhds hx)).differentiableAt (by simp)

include hA in
theorem differentiated_bianchi {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target)
    (m n i j : Fin 4) : F₂ x i j n m+F₂ x j n i m+F₂ x n i j m=0 := by
  have hb (y : EuclideanFour) (a b c : Fin 4) : F₁ y a b c+F₁ y b c a+F₁ y c a b=0 :=
    MetricChristoffelCurvature.bianchi (metric p) (MetricTensorCovariantCommutation.metric_symmetric p) A hA y a b c
  have hd : derivative A (fun y => F₁ y n i j) x m+
      derivative A (fun y => F₁ y i j n) x m+derivative A (fun y => F₁ y j n i) x m=0 := by
    rw [← derivative_add A (fun y => F₁ y n i j) (fun y => F₁ y i j n) x
        (first_differentiable p A hA hx n i j) (first_differentiable p A hA hx i j n) m,
      ← derivative_add A (fun y => F₁ y n i j+F₁ y i j n) (fun y => F₁ y j n i) x
        ((first_differentiable p A hA hx n i j).add (first_differentiable p A hA hx i j n))
        (first_differentiable p A hA hx j n i) m]
    rw [show (fun y => F₁ y n i j+F₁ y i j n+F₁ y j n i)=(fun _ => 0) from funext (fun y => hb y n i j)]
    simp only [derivative,fderiv_const_apply,zero_apply,Ring.lie_def,mul_zero,zero_mul,sub_self,add_zero]
  have hsn : (∑ l : Fin 4,Γ x l m n • F₁ x l i j)+
      (∑ l : Fin 4,Γ x l m n • F₁ x i j l)+(∑ l : Fin 4,Γ x l m n • F₁ x j l i)=0 := by
    calc
      _ = ∑ l : Fin 4,Γ x l m n • (F₁ x l i j+F₁ x i j l+F₁ x j l i) := by
        simp only [smul_add,Finset.sum_add_distrib]
      _ = 0 := Finset.sum_eq_zero (fun l _ => by rw [hb x l i j,smul_zero])
  have hsi : (∑ l : Fin 4,Γ x l m i • F₁ x n l j)+
      (∑ l : Fin 4,Γ x l m i • F₁ x l j n)+(∑ l : Fin 4,Γ x l m i • F₁ x j n l)=0 := by
    calc
      _ = ∑ l : Fin 4,Γ x l m i • (F₁ x n l j+F₁ x l j n+F₁ x j n l) := by
        simp only [smul_add,Finset.sum_add_distrib]
      _ = 0 := Finset.sum_eq_zero (fun l _ => by rw [hb x n l j,smul_zero])
  have hsj : (∑ l : Fin 4,Γ x l m j • F₁ x n i l)+
      (∑ l : Fin 4,Γ x l m j • F₁ x i l n)+(∑ l : Fin 4,Γ x l m j • F₁ x l n i)=0 := by
    calc
      _ = ∑ l : Fin 4,Γ x l m j • (F₁ x n i l+F₁ x i l n+F₁ x l n i) := by
        simp only [smul_add,Finset.sum_add_distrib]
      _ = 0 := Finset.sum_eq_zero (fun l _ => by rw [hb x n i l,smul_zero])
  calc
    _ = (derivative A (fun y => F₁ y n i j) x m+
        derivative A (fun y => F₁ y i j n) x m+derivative A (fun y => F₁ y j n i) x m)-
      (((∑ l : Fin 4,Γ x l m n • F₁ x l i j)+(∑ l : Fin 4,Γ x l m n • F₁ x i j l)+
          (∑ l : Fin 4,Γ x l m n • F₁ x j l i))+
        ((∑ l : Fin 4,Γ x l m i • F₁ x n l j)+(∑ l : Fin 4,Γ x l m i • F₁ x l j n)+
          (∑ l : Fin 4,Γ x l m i • F₁ x j n l))+
        ((∑ l : Fin 4,Γ x l m j • F₁ x n i l)+(∑ l : Fin 4,Γ x l m j • F₁ x i l n)+
          (∑ l : Fin 4,Γ x l m j • F₁ x l n i))) := by
      simp only [NodeIntrinsicCurvatureDerivative.secondSource]
      abel
    _ = 0 := by rw [hd,hsn,hsi,hsj]; abel

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem trace_third_reindex (H : Matrix (Fin 4) (Fin 4) ℝ) (gamma : Fin 4 → ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → MatrixFiber rank) :
    (∑ l : Fin 4,gamma l • (∑ n : Fin 4,∑ m : Fin 4,H n m • T m n l))=
      ∑ n : Fin 4,∑ m : Fin 4,H n m • (∑ l : Fin 4,gamma l • T m n l) := by
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun l _ => by rw [mul_comm]))

include hA in
theorem derivative_codifferential_trace {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target) (i j : Fin 4) :
    oneDerivative (metric p) A (fun y k => curvatureCodifferential (metric p) A y k) x i j=
      -(∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m • F₂ x m j n i) := by
  change derivative A (fun y => -(∑ n : Fin 4,∑ m : Fin 4,(metric p y)⁻¹ n m • F₁ y n m j)) x i-
    (∑ l : Fin 4,Γ x l i j • (-(∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m • F₁ x n m l)))=_
  rw [covariant_neg,trace_covariant_derivative p A (fun y n m => F₁ y n m j) hx
    (fun n m => first_differentiable p A hA hx n m j) i]
  simp only [smul_neg,Finset.sum_neg_distrib,sub_neg_eq_add]
  rw [trace_third_reindex ((metric p x)⁻¹) (fun l => Γ x l i j) (fun m n l => F₁ x n m l)]
  simp only [tensorDerivative,NodeIntrinsicCurvatureDerivative.secondSource,smul_sub,Finset.sum_sub_distrib]
  abel

include hA in
theorem second_bianchi_eq {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target)
    (n m i j : Fin 4) : F₂ x i j m n=F₂ x m j i n-F₂ x m i j n := by
  have hb := differentiated_bianchi p A hA hx n m i j
  rw [second_skew p A x i n m j] at hb
  apply sub_eq_zero.mp
  calc
    _ = F₂ x i j m n+(-F₂ x m j i n)+F₂ x m i j n := by abel
    _ = 0 := hb

include hA in
theorem second_bianchi_commuted {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target)
    (n m i j : Fin 4) : F₂ x i j m n=
      F₂ x m j n i-F₂ x m i n j+
        (⁅CoordinateCurvature.curvature A x n i,CoordinateCurvature.curvature A x m j⁆-
          ⁅CoordinateCurvature.curvature A x n j,CoordinateCurvature.curvature A x m i⁆)-
        (∑ a : Pair,backgroundCurvature (background p) x n i (m,j) a •
          CoordinateCurvature.curvature A x a.1 a.2)+
        ∑ a : Pair,backgroundCurvature (background p) x n j (m,i) a •
          CoordinateCurvature.curvature A x a.1 a.2 := by
  calc
    _ = F₂ x m j i n-F₂ x m i j n := second_bianchi_eq p A hA hx n m i j
    _ = (F₂ x m j n i+(F₂ x m j i n-F₂ x m j n i))-
        (F₂ x m i n j+(F₂ x m i j n-F₂ x m i n j)) := by abel
    _ = _ := by
      rw [MetricTensorCovariantCommutation.source_commutation p A hA hx n i m j,
        MetricTensorCovariantCommutation.source_commutation p A hA hx n j m i]
      abel

def roughCurvatureTrace (x : EuclideanFour) (i j : Fin 4) : MatrixFiber rank :=
  ∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m • F₂ x i j m n

def gaugeCurvatureAction (x : EuclideanFour) (i j : Fin 4) : MatrixFiber rank :=
  ∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m •
    (⁅CoordinateCurvature.curvature A x n i,CoordinateCurvature.curvature A x m j⁆-
      ⁅CoordinateCurvature.curvature A x n j,CoordinateCurvature.curvature A x m i⁆)

/-- Literal finite two-covector background curvature; no Ricci shorthand. -/
def backgroundCurvatureAction (x : EuclideanFour) (i j : Fin 4) : MatrixFiber rank :=
  -(∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m •
    (∑ a : Pair,backgroundCurvature (background p) x n i (m,j) a •
      CoordinateCurvature.curvature A x a.1 a.2))+
    ∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m •
      (∑ a : Pair,backgroundCurvature (background p) x n j (m,i) a •
        CoordinateCurvature.curvature A x a.1 a.2)

include hA in
theorem rough_trace_eq {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target) (i j : Fin 4) :
    roughCurvatureTrace p A x i j=
      -exterior A (fun y k => curvatureCodifferential (metric p) A y k) x i j+
        gaugeCurvatureAction p A x i j+backgroundCurvatureAction p A x i j := by
  have ht : roughCurvatureTrace p A x i j=
      (∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m •
        (F₂ x m j n i-F₂ x m i n j))+gaugeCurvatureAction p A x i j+
          backgroundCurvatureAction p A x i j := by
    calc
      _ = ∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m •
          (F₂ x m j n i-F₂ x m i n j+
            (⁅CoordinateCurvature.curvature A x n i,CoordinateCurvature.curvature A x m j⁆-
              ⁅CoordinateCurvature.curvature A x n j,CoordinateCurvature.curvature A x m i⁆)-
            (∑ a : Pair,backgroundCurvature (background p) x n i (m,j) a •
              CoordinateCurvature.curvature A x a.1 a.2)+
            ∑ a : Pair,backgroundCurvature (background p) x n j (m,i) a •
              CoordinateCurvature.curvature A x a.1 a.2) :=
        Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ =>
          congrArg (fun v : MatrixFiber rank => (metric p x)⁻¹ n m • v)
            (second_bianchi_commuted p A hA hx n m i j)))
      _ = _ := by
        simp only [gaugeCurvatureAction,backgroundCurvatureAction,smul_add,smul_sub,
          Finset.sum_add_distrib,Finset.sum_sub_distrib]
        abel
  rw [ht,exterior_eq_alternating p A _ x i j,
    derivative_codifferential_trace p A hA hx i j,derivative_codifferential_trace p A hA hx j i]
  simp only [smul_sub,Finset.sum_sub_distrib]
  abel

theorem exterior_neg (P : EuclideanFour → Fin 4 → MatrixFiber rank) (x : EuclideanFour) (i j : Fin 4) :
    exterior A (fun y k => -P y k) x i j= -exterior A P x i j := by
  unfold MetricOneFormWeitzenbock.exterior
  rw [covariant_neg,covariant_neg]
  abel

theorem exterior_germ {P Q : EuclideanFour → Fin 4 → MatrixFiber rank} {x : EuclideanFour}
    (he : ∀ k,(fun y => P y k)=ᶠ[𝓝 x] fun y => Q y k) (i j : Fin 4) :
    exterior A P x i j=exterior A Q x i j := by
  unfold MetricOneFormWeitzenbock.exterior
  rw [covariant_germ A (he j) i,covariant_germ A (he i) j]

include hA in
theorem rough_trace_eq_source (P : EuclideanFour → Fin 4 → MatrixFiber rank)
    {U : Set EuclideanFour} (hU : IsOpen U)
    (hEquation : ∀ y∈U,∀ k,P y k= -curvatureCodifferential (metric p) A y k)
    {x : EuclideanFour} (hx : x∈U) (hTarget : x∈(chartAt EuclideanFour p).target) (i j : Fin 4) :
    roughCurvatureTrace p A x i j=exterior A P x i j+
      gaugeCurvatureAction p A x i j+backgroundCurvatureAction p A x i j := by
  have he (k : Fin 4) : (fun y => P y k)=ᶠ[𝓝 x]
      fun y => -curvatureCodifferential (metric p) A y k := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hEquation y hy k
  rw [exterior_germ A he,exterior_neg]
  exact rough_trace_eq p A hA hTarget i j

section Germ
variable (B : MatrixConnection rank) {x : EuclideanFour}
  (he : ∀ k,(fun y => A y k)=ᶠ[𝓝 x] fun y => B y k)

include he in
theorem derivative_eq_of_germs {f g : EuclideanFour → MatrixFiber rank}
    (hf : f=ᶠ[𝓝 x] g) (n : Fin 4) : derivative A f x n=derivative B g x n := by
  have hA : A x n=B x n := (he n).self_of_nhds
  unfold derivative
  rw [hf.fderiv_eq (𝕜 := ℝ),hA,hf.eq_of_nhds]

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
include he in
theorem first_eq_of_germs (n i j : Fin 4) : F₁ x n i j=derivativeCurvature (metric p) B x n i j := by
  have hF (a b : Fin 4) : CoordinateCurvature.curvature A x a b=CoordinateCurvature.curvature B x a b :=
    (MetricCodifferentialGerm.curvature_germ A B he a b).self_of_nhds
  have hD := derivative_eq_of_germs A B he (MetricCodifferentialGerm.curvature_germ A B he i j) n
  simp only [derivativeCurvature,hD,hF]

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
include he in
theorem first_germ (n i j : Fin 4) : (fun y => F₁ y n i j)=ᶠ[𝓝 x]
    fun y => derivativeCurvature (metric p) B y n i j := by
  filter_upwards [Filter.eventually_all.mpr (fun k : Fin 4 => (he k).eventuallyEq_nhds)] with y hy
  exact first_eq_of_germs p A B hy n i j

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
include he in
theorem second_eq_of_germs (i j n m : Fin 4) : F₂ x i j n m=
    NodeIntrinsicCurvatureDerivative.secondSource (p := p) B x i j n m := by
  have hF := first_eq_of_germs p A B he
  have hD := derivative_eq_of_germs A B he (first_germ p A B he n i j) m
  simp only [NodeIntrinsicCurvatureDerivative.secondSource,hD,hF]

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
include he in
theorem rough_trace_germ (i j : Fin 4) : roughCurvatureTrace p A x i j=roughCurvatureTrace p B x i j :=
  Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ =>
    congrArg (fun v : MatrixFiber rank => (metric p x)⁻¹ n m • v) (second_eq_of_germs p A B he i j m n)))

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
include he in
theorem gauge_action_germ (i j : Fin 4) : gaugeCurvatureAction p A x i j=gaugeCurvatureAction p B x i j := by
  have hF (a b : Fin 4) : CoordinateCurvature.curvature A x a b=CoordinateCurvature.curvature B x a b :=
    (MetricCodifferentialGerm.curvature_germ A B he a b).self_of_nhds
  simp only [gaugeCurvatureAction,hF]

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
include he in
theorem background_action_germ (i j : Fin 4) : backgroundCurvatureAction p A x i j=backgroundCurvatureAction p B x i j := by
  have hF (a b : Fin 4) : CoordinateCurvature.curvature A x a b=CoordinateCurvature.curvature B x a b :=
    (MetricCodifferentialGerm.curvature_germ A B he a b).self_of_nhds
  simp only [backgroundCurvatureAction,hF]

include he in
theorem exterior_connection_germ (P : EuclideanFour → Fin 4 → MatrixFiber rank) (i j : Fin 4) :
    exterior A P x i j=exterior B P x i j := by
  unfold MetricOneFormWeitzenbock.exterior
  rw [derivative_eq_of_germs A B he (Filter.EventuallyEq.rfl) i,
    derivative_eq_of_germs A B he (Filter.EventuallyEq.rfl) j]

end Germ

end
end YangMillsUniqueness.Geometry.MetricCurvatureSecondTrace

namespace YangMillsUniqueness.Geometry.FixedRoughSmoothSourceCurvatureTrace
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open MetricCurvatureSecondTrace JointSmoothCurvatureTimeVariation
open scoped Bundle Topology ENNReal ContDiff
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U,S x∈G.carrier)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K⊆V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 j) (Ioo 0 T×ˢV))
local notation "s" => CompactBundleCover.patches i
local notation "p" => CompactBundleCover.centers i
local notation "E" => FixedRoughSmoothSourcePDE.extension G c i hV hKV B

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem extension_germ (t : ℝ) {x : Domain} (hx : x∈(s).U) (k : Fin 4) :
    (fun y => E t y k)=ᶠ[𝓝 x] fun y => B t y k := by
  filter_upwards [(s).open_patch.mem_nhds hx] with y hy
  exact CompactPatchSmoothExtension.extend_eq (s).compact hV hKV (B t) ((s).patch_compact hy) k

include hV hKV hB in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem source_bianchi {t : ℝ} (ht : t∈Ioo 0 T) {x : Domain} (hx : x∈(s).U) (n a b : Fin 4) :
    MetricChristoffelCurvature.derivativeCurvature (metric p) (B t) x n a b+
      MetricChristoffelCurvature.derivativeCurvature (metric p) (B t) x a b n+
      MetricChristoffelCurvature.derivativeCurvature (metric p) (B t) x b n a=0 := by
  have hb := MetricChristoffelCurvature.bianchi (metric p)
    (MetricTensorCovariantCommutation.metric_symmetric p) (E t)
    (FixedRoughSmoothSourcePDE.extension_smooth G c i hV hKV B hB ht) x n a b
  rw [first_eq_of_germs p (E t) (B t) (extension_germ G c i hV hKV B t hx) n a b,
    first_eq_of_germs p (E t) (B t) (extension_germ G c i hV hKV B t hx) a b n,
    first_eq_of_germs p (E t) (B t) (extension_germ G c i hV hKV B t hx) b n a] at hb
  exact hb

variable (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hLie : ∀ t∈Ioo 0 T,∀ x∈V,∀ j,B t x j∈G.lie)
  (hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.valueField (B t))

include hV hKV hB hw hLie hImage in
theorem source_rough_trace (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T)
    {x : Domain} (hx : x∈(s).U) (a b : Fin 4) :
    roughCurvatureTrace p (B t) x a b=
      MetricOneFormWeitzenbock.exterior (B t) (fun y k => velocity B t y k) x a b+
        gaugeCurvatureAction p (B t) x a b+backgroundCurvatureAction p (B t) x a b := by
  have hEquation : ∀ y∈(s).U,∀ k,velocity B t y k=
      -JointSmoothMetricCodifferentialTime.curvatureCodifferential (metric p) (E t) y k := by
    intro y hy k
    rw [FixedRoughSmoothSourcePDE.extension_codifferential_eq G c i hV hKV B t hy k]
    exact FixedRoughSmoothSourcePDE.source_yangMills G c i S D hG u hV hKV B hB hw hLie hImage hT
      (t,y) ⟨ht,hy⟩ k
  have hs := rough_trace_eq_source p (E t)
    (FixedRoughSmoothSourcePDE.extension_smooth G c i hV hKV B hB ht)
    (fun y k => velocity B t y k) (s).open_patch hEquation hx ((s).patch_target hx) a b
  rw [rough_trace_germ p (E t) (B t) (extension_germ G c i hV hKV B t hx) a b,
    exterior_connection_germ (E t) (B t) (extension_germ G c i hV hKV B t hx) (fun y k => velocity B t y k) a b,
    gauge_action_germ p (E t) (B t) (extension_germ G c i hV hKV B t hx) a b,
    background_action_germ p (E t) (B t) (extension_germ G c i hV hKV B t hx) a b] at hs
  exact hs

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothSourceCurvatureTrace
