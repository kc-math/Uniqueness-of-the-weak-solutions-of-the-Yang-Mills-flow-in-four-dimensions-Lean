import YangMillsUniqueness.Geometry.MetricCurvatureNoether

/-! Literal local metric one-form Hodge identity. The full background
curvature action and gauge curvature reaction are retained. -/
namespace YangMillsUniqueness.Geometry.MetricOneFormWeitzenbock
noncomputable section
open CoordinateCurvature CoordinateCovariant CoordinateGauge Set Filter
open MetricCurvatureNoether MetricCodifferentialFluxIdentity
open JointSmoothCurvatureTimeVariation JointSmoothMetricCodifferentialTime
open MetricTensorCovariantCommutation
open Spatial WeakCoulombAlignment
open scoped ContDiff Topology BigOperators Matrix
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ}

section LocalBackground
variable {J : Type*} [Fintype J]

theorem derivative_first_at (A : MatrixConnection rank) {x : EuclideanFour}
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (K : Background J) (q : J → EuclideanFour → MatrixFiber rank)
    (hq : ∀ a,ContDiffAt ℝ (⊤ : ℕ∞) (q a) x)
    (hK : ∀ i a b,DifferentiableAt ℝ (K i a b) x) (i j : Fin 4) (a : J) :
    derivative A (fun y => first A K q y j a) x i=
      derivative A (fun y => derivative A (q a) y j) x i-
        ∑ b : J,(testDerivative (K j a b) x i • q b x+K j a b x • derivative A (q b) x i) := by
  have hD := (covariant_smoothAt A hA (q a) (hq a) j).differentiableAt (by simp)
  have hprod (b : J) : DifferentiableAt ℝ (fun y => K j a b y • q b y) x :=
    (hK j a b).smul ((hq b).differentiableAt (by simp))
  have hs : DifferentiableAt ℝ (fun y => correction K q y j a) x :=
    DifferentiableAt.fun_sum (fun b (_ : b∈(Finset.univ : Finset J)) => hprod b)
  change derivative A (fun y => derivative A (q a) y j-correction K q y j a) x i=_
  rw [NodeIntrinsicCurvatureDerivative.covDerivative_sub A _ _ x hD hs i]
  congr 1
  rw [show (fun y => correction K q y j a)=(fun y => ∑ b : J,K j a b y • q b y) from rfl,
    MetricTensorCovariantCommutation.derivative_sum A (fun b y => K j a b y • q b y) x hprod i]
  exact Finset.sum_congr rfl (fun b _ => NodeIntrinsicCurvatureDerivative.covDerivative_smul A _ _ x
    (hK j a b) ((hq b).differentiableAt (by simp)) i)

theorem background_commutation_at (A : MatrixConnection rank) {x : EuclideanFour}
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (K : Background J) (q : J → EuclideanFour → MatrixFiber rank)
    (hq : ∀ a,ContDiffAt ℝ (⊤ : ℕ∞) (q a) x)
    (hK : ∀ i a b,DifferentiableAt ℝ (K i a b) x) (i j : Fin 4) (a : J) :
    second A K q x i j a-second A K q x j i a=
      ⁅curvature A x i j,q a x⁆-∑ b : J,backgroundCurvature K x i j a b • q b x := by
  have hc := covariant_commute_at A hA (q a) (hq a) i j
  rw [backgroundCurvature_sum]
  unfold second
  rw [derivative_first_at A hA K q hq hK i j a,derivative_first_at A hA K q hq hK j i a]
  simp only [correction,first,smul_sub,Finset.smul_sum,smul_smul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,sub_smul]
  rw [←hc]
  abel

end LocalBackground

def oneBackground (g : MetricChristoffelCurvature.MetricField) : Background (Fin 4) :=
  fun n j a x => MetricChristoffelCurvature.christoffel g x a n j

/-- The derivative covector slot and the original one-form slot both
receive their actual Christoffel correction. -/
def secondOne (g : MetricChristoffelCurvature.MetricField) (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) (x : EuclideanFour) (n m j : Fin 4) : MatrixFiber rank :=
  tensorDerivative g A (fun y a b => oneDerivative g A P y a b) x n m j

theorem secondOne_eq (g : MetricChristoffelCurvature.MetricField) (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) (x : EuclideanFour) (n m j : Fin 4) :
    secondOne g A P x n m j=
      second A (oneBackground g) (fun a y => P y a) x n m j-
        ∑ a : Fin 4,MetricChristoffelCurvature.christoffel g x a n m • oneDerivative g A P x a j := by
  simp only [secondOne,tensorDerivative,second,first,correction,oneBackground,oneDerivative]
  abel

def exterior (A : MatrixConnection rank) (P : EuclideanFour → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) (i j : Fin 4) : MatrixFiber rank :=
  derivative A (fun y => P y j) x i-derivative A (fun y => P y i) x j

theorem trace_first_reindex (H : Mat) (Γ : Fin 4 → Mat) (P : Fin 4 → Fin 4 → MatrixFiber rank)
    (n : Fin 4) :
    (∑ i : Fin 4,∑ k : Fin 4,H i k • (∑ a : Fin 4,Γ n a i • P a k))=
      ∑ i : Fin 4,∑ k : Fin 4,∑ a : Fin 4,(Γ n i a*H a k) • P i k := by
  simp only [Finset.smul_sum,smul_smul]
  rw [sum_reverse_three]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm]

theorem trace_second_reindex (H : Mat) (Γ : Fin 4 → Mat) (P : Fin 4 → Fin 4 → MatrixFiber rank)
    (n : Fin 4) :
    (∑ i : Fin 4,∑ k : Fin 4,H i k • (∑ a : Fin 4,Γ n a k • P i a))=
      ∑ i : Fin 4,∑ k : Fin 4,∑ a : Fin 4,(H i a*Γ n k a) • P i k := by
  simp only [Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem inverseVariation_trace_contract (H : Mat) (Γ : Fin 4 → Mat)
    (P : Fin 4 → Fin 4 → MatrixFiber rank) (n : Fin 4) :
    (∑ i : Fin 4,∑ k : Fin 4,inverseVariation H Γ n i k • P i k)=
      -(∑ i : Fin 4,∑ k : Fin 4,H i k • (∑ a : Fin 4,Γ n a i • P a k))-
        ∑ i : Fin 4,∑ k : Fin 4,H i k • (∑ a : Fin 4,Γ n a k • P i a) := by
  rw [trace_first_reindex,trace_second_reindex]
  simp only [inverseVariation_explicit,sub_smul,neg_smul,Finset.sum_smul,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  abel

theorem inverse_trace_algebra (H : Mat) (Γ : Fin 4 → Mat)
    (P C : Fin 4 → Fin 4 → MatrixFiber rank) (n : Fin 4) :
    (∑ i : Fin 4,∑ k : Fin 4,(inverseVariation H Γ n i k • P i k+H i k • C i k))=
      ∑ i : Fin 4,∑ k : Fin 4,H i k •
        (C i k-(∑ a : Fin 4,Γ n a i • P a k)-∑ a : Fin 4,Γ n a k • P i a) := by
  simp only [Finset.sum_add_distrib]
  rw [inverseVariation_trace_contract]
  simp only [smul_sub,Finset.sum_sub_distrib]
  abel

theorem oneDerivative_neg (g : MetricChristoffelCurvature.MetricField) (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) (x : EuclideanFour) (n j : Fin 4) :
    oneDerivative g A (fun y a => -P y a) x n j= -oneDerivative g A P x n j := by
  simp only [oneDerivative,covariant_neg,smul_neg,Finset.sum_neg_distrib]
  abel

theorem oneCodifferential_neg (g : MetricChristoffelCurvature.MetricField) (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) (x : EuclideanFour) :
    oneCodifferential g A (fun y a => -P y a) x= -oneCodifferential g A P x := by
  simp only [oneCodifferential,oneDerivative_neg,smul_neg,Finset.sum_neg_distrib,neg_neg]

theorem oneDerivative_germ (g : MetricChristoffelCurvature.MetricField) (A : MatrixConnection rank)
    {P Q : EuclideanFour → Fin 4 → MatrixFiber rank} {x : EuclideanFour}
    (he : ∀ a,(fun y => P y a)=ᶠ[𝓝 x] fun y => Q y a) (n j : Fin 4) :
    oneDerivative g A P x n j=oneDerivative g A Q x n j := by
  unfold oneDerivative
  rw [covariant_germ A (he j) n]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [(he a).eq_of_nhds]

theorem oneCodifferential_germ (g : MetricChristoffelCurvature.MetricField) (A : MatrixConnection rank)
    {P Q : EuclideanFour → Fin 4 → MatrixFiber rank} {x : EuclideanFour}
    (he : ∀ a,(fun y => P y a)=ᶠ[𝓝 x] fun y => Q y a) :
    oneCodifferential g A P x=oneCodifferential g A Q x := by
  unfold oneCodifferential
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro j _
  rw [oneDerivative_germ g A he n j]

section Manifold
open Bundle Manifold ManifoldTangentMetric
open scoped Bundle
variable {M : Type*} [TopologicalSpace M] [ChartedSpace EuclideanFour M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)]
  (p : M)

theorem oneDerivative_smoothAt (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target)
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (hP : ∀ a,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => P y a) x) (n j : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => oneDerivative (metric p) A P y n j) x :=
  (covariant_smoothAt A hA (fun y => P y j) (hP j) n).sub
    (ContDiffAt.sum (fun a _ => ((NodeIntrinsicCurvatureDerivative.gamma_smooth (p := p) a n j).contDiffAt
      ((chartAt EuclideanFour p).open_target.mem_nhds hx)).smul (hP a)))

theorem secondOne_commute (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target)
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (hP : ∀ a,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => P y a) x) (n m j : Fin 4) :
    secondOne (metric p) A P x n m j-secondOne (metric p) A P x m n j=
      ⁅curvature A x n m,P x j⁆-
        ∑ a : Fin 4,backgroundCurvature (oneBackground (metric p)) x n m j a • P x a := by
  have hK (i a b : Fin 4) : DifferentiableAt ℝ (oneBackground (metric p) i a b) x :=
    ((NodeIntrinsicCurvatureDerivative.gamma_smooth (p := p) b i a).contDiffAt
      ((chartAt EuclideanFour p).open_target.mem_nhds hx)).differentiableAt (by simp)
  have he : (∑ a : Fin 4,MetricChristoffelCurvature.christoffel (metric p) x a n m •
      oneDerivative (metric p) A P x a j)=
      ∑ a : Fin 4,MetricChristoffelCurvature.christoffel (metric p) x a m n •
        oneDerivative (metric p) A P x a j :=
    Finset.sum_congr rfl (fun a _ => congrArg (fun c : ℝ => c • oneDerivative (metric p) A P x a j)
      (MetricTensorCovariantCommutation.christoffel_symmetric p x a n m))
  rw [secondOne_eq,secondOne_eq,he,sub_sub_sub_cancel_right]
  exact background_commutation_at A hA (oneBackground (metric p)) (fun a y => P y a) hP hK n m j

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem exterior_eq_alternating (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) (x : EuclideanFour) (i j : Fin 4) :
    exterior A P x i j=oneDerivative (metric p) A P x i j-oneDerivative (metric p) A P x j i := by
  have he : (∑ a : Fin 4,MetricChristoffelCurvature.christoffel (metric p) x a i j • P x a)=
      ∑ a : Fin 4,MetricChristoffelCurvature.christoffel (metric p) x a j i • P x a :=
    Finset.sum_congr rfl (fun a _ => congrArg (fun c : ℝ => c • P x a)
      (MetricTensorCovariantCommutation.christoffel_symmetric p x a i j))
  unfold exterior oneDerivative
  rw [he]
  abel

theorem tensorDerivative_exterior (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target)
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (hP : ∀ a,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => P y a) x) (n i j : Fin 4) :
    tensorDerivative (metric p) A (exterior A P) x n i j=
      secondOne (metric p) A P x n i j-secondOne (metric p) A P x n j i := by
  rw [show exterior A P=(fun y a b => oneDerivative (metric p) A P y a b-oneDerivative (metric p) A P y b a)
    from funext (fun y => funext (fun a => funext (fun b => exterior_eq_alternating p A P y a b)))]
  unfold tensorDerivative
  rw [NodeIntrinsicCurvatureDerivative.covDerivative_sub A _ _ x
    ((oneDerivative_smoothAt p A P hx hA hP i j).differentiableAt (by simp))
    ((oneDerivative_smoothAt p A P hx hA hP j i).differentiableAt (by simp)) n]
  simp only [secondOne,tensorDerivative,smul_sub,Finset.sum_sub_distrib]
  abel

theorem testDerivative_inverse {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target)
    (j i k : Fin 4) : testDerivative (fun y => (metric p y)⁻¹ i k) x j=
      inverseVariation ((metric p x)⁻¹) (gammaMatrix (metric p) x) j i k := by
  simpa only [testDerivative,EuclideanSpace.basisFun_apply] using actual_inverse_variation p hx j i k

theorem trace_covariant_derivative (A : MatrixConnection rank)
    (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target)
    (hT : ∀ i k,DifferentiableAt ℝ (fun y => T y i k) x) (j : Fin 4) :
    derivative A (fun y => ∑ i : Fin 4,∑ k : Fin 4,(metric p y)⁻¹ i k • T y i k) x j=
      ∑ i : Fin 4,∑ k : Fin 4,(metric p x)⁻¹ i k • tensorDerivative (metric p) A T x j i k := by
  have hp (i k : Fin 4) : DifferentiableAt ℝ (fun y => (metric p y)⁻¹ i k • T y i k) x :=
    (actual_inverse_differentiable p hx i k).smul (hT i k)
  calc
    _ = ∑ i : Fin 4,derivative A (fun y => ∑ k : Fin 4,(metric p y)⁻¹ i k • T y i k) x j :=
      NodeIntrinsicCurvatureDerivative.covDerivative_sum A _ x
        (fun i => DifferentiableAt.fun_sum (fun k _ => hp i k)) j
    _ = ∑ i : Fin 4,∑ k : Fin 4,derivative A (fun y => (metric p y)⁻¹ i k • T y i k) x j :=
      Finset.sum_congr rfl (fun i _ => NodeIntrinsicCurvatureDerivative.covDerivative_sum A _ x (hp i) j)
    _ = ∑ i : Fin 4,∑ k : Fin 4,
        (inverseVariation ((metric p x)⁻¹) (gammaMatrix (metric p) x) j i k • T x i k+
          (metric p x)⁻¹ i k • derivative A (fun y => T y i k) x j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      rw [NodeIntrinsicCurvatureDerivative.covDerivative_smul A _ _ x
        (actual_inverse_differentiable p hx i k) (hT i k) j,testDerivative_inverse p hx]
    _ = _ := inverse_trace_algebra _ _ (T x) (fun i k => derivative A (fun y => T y i k) x j) j

def roughTrace (A : MatrixConnection rank) (P : EuclideanFour → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) (j : Fin 4) : MatrixFiber rank :=
  ∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m • secondOne (metric p) A P x n m j

def gaugeAction (A : MatrixConnection rank) (P : EuclideanFour → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) (j : Fin 4) : MatrixFiber rank :=
  ∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m • ⁅curvature A x n j,P x m⁆

/-- The background curvature is the literal finite coefficient expression
from the actual one-form Christoffel action. No Ricci identification is assumed. -/
def backgroundAction (P : EuclideanFour → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) (j : Fin 4) : MatrixFiber rank :=
  -(∑ n : Fin 4,∑ m : Fin 4,∑ a : Fin 4,
    ((metric p x)⁻¹ n m*backgroundCurvature (oneBackground (metric p)) x n j m a) • P x a)

theorem derivative_oneCodifferential (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target)
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (hP : ∀ a,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => P y a) x) (j : Fin 4) :
    derivative A (fun y => oneCodifferential (metric p) A P y) x j=
      -(∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m • secondOne (metric p) A P x j n m) := by
  change derivative A (fun y => -(∑ n : Fin 4,∑ m : Fin 4,(metric p y)⁻¹ n m •
    oneDerivative (metric p) A P y n m)) x j=_
  rw [covariant_neg,trace_covariant_derivative p A (fun y n m => oneDerivative (metric p) A P y n m)
    hx (fun n m => (oneDerivative_smoothAt p A P hx hA hP n m).differentiableAt (by simp))]
  rfl

theorem codifferential_exterior (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target)
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (hP : ∀ a,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => P y a) x) (j : Fin 4) :
    codifferential (metric p) A (exterior A P) x j=
      -(∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m •
        (secondOne (metric p) A P x n m j-secondOne (metric p) A P x n j m)) := by
  unfold codifferential
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  rw [tensorDerivative_exterior p A P hx hA hP]

theorem contracted_commutation (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target)
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (hP : ∀ a,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => P y a) x) (j : Fin 4) :
    (∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m •
      (secondOne (metric p) A P x n j m-secondOne (metric p) A P x j n m))=
        gaugeAction p A P x j+backgroundAction p P x j := by
  calc
    _ = ∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m •
        (⁅curvature A x n j,P x m⁆-
          ∑ a : Fin 4,backgroundCurvature (oneBackground (metric p)) x n j m a • P x a) := by
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro m _
      rw [secondOne_commute p A P hx hA hP]
    _ = _ := by
      simp only [gaugeAction,backgroundAction,smul_sub,Finset.smul_sum,smul_smul,Finset.sum_sub_distrib]
      abel

/-- The actual one-form Hodge identity, with full rough second derivative,
the literal finite background curvature action, and gauge curvature reaction. -/
theorem hodge_identity (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target)
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (hP : ∀ a,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => P y a) x) (j : Fin 4) :
    codifferential (metric p) A (exterior A P) x j+
      derivative A (fun y => oneCodifferential (metric p) A P y) x j=
        -roughTrace p A P x j+gaugeAction p A P x j+backgroundAction p P x j := by
  rw [codifferential_exterior p A P hx hA hP,derivative_oneCodifferential p A P hx hA hP]
  calc
    _ = -roughTrace p A P x j+
        ∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m •
          (secondOne (metric p) A P x n j m-secondOne (metric p) A P x j n m) := by
      simp only [roughTrace,smul_sub,Finset.sum_sub_distrib]
      abel
    _ = _ := by rw [contracted_commutation p A P hx hA hP]; abel

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem gaugeAction_eq_neg_reaction (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target) (j : Fin 4) :
    gaugeAction p A P x j=
      -JointSmoothMetricCodifferentialTime.reaction (metric p) P (fun y a b => curvature A y a b) x j := by
  calc
    _ = ∑ i : Fin 4,∑ k : Fin 4,(metric p x)⁻¹ k i • ⁅curvature A x k j,P x i⁆ := Finset.sum_comm
    _ = ∑ i : Fin 4,∑ k : Fin 4,-((metric p x)⁻¹ i k • ⁅P x i,curvature A x k j⁆) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      rw [MetricOneFormFluxCoefficients.inverse_symmetric p hx k i,
        show ⁅curvature A x k j,P x i⁆ = -⁅P x i,curvature A x k j⁆ by
          simp only [Ring.lie_def]
          abel,smul_neg]
    _ = _ := by simp only [JointSmoothMetricCodifferentialTime.reaction,Finset.sum_neg_distrib]

theorem hodge_identity_reaction (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target)
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (hP : ∀ a,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => P y a) x) (j : Fin 4) :
    codifferential (metric p) A (exterior A P) x j+
      derivative A (fun y => oneCodifferential (metric p) A P y) x j=
        -roughTrace p A P x j-
          JointSmoothMetricCodifferentialTime.reaction (metric p) P (fun y a b => curvature A y a b) x j+
            backgroundAction p P x j := by
  rw [hodge_identity p A P hx hA hP,gaugeAction_eq_neg_reaction p A P hx,sub_eq_add_neg]

/-- Local substitution of the explicit source equation yields the velocity
constraint; the source equation itself is not supplied by this theorem. -/
theorem source_velocity_noether (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank)
    {U : Set EuclideanFour} (hU : IsOpen U) (hTarget : U⊆(chartAt EuclideanFour p).target)
    (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U)
    (hEquation : ∀ y∈U,∀ j,P y j= -curvatureCodifferential (metric p) A y j)
    {x : EuclideanFour} (hx : x∈U) : oneCodifferential (metric p) A P x=0 := by
  have he (j : Fin 4) : (fun y => P y j)=ᶠ[𝓝 x]
      fun y => -curvatureCodifferential (metric p) A y j := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hEquation y hy j
  calc
    _ = oneCodifferential (metric p) A
        (fun y j => -curvatureCodifferential (metric p) A y j) x :=
      oneCodifferential_germ (metric p) A he
    _ = -oneCodifferential (metric p) A
        (fun y j => curvatureCodifferential (metric p) A y j) x :=
      oneCodifferential_neg (metric p) A _ x
    _ = 0 := by rw [curvature_noether p A hU hTarget hA hx,neg_zero]

end Manifold

end
end YangMillsUniqueness.Geometry.MetricOneFormWeitzenbock
