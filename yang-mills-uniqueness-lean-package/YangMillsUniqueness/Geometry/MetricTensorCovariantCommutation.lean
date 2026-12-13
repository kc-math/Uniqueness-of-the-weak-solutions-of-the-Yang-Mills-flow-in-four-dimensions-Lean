import YangMillsUniqueness.Geometry.CoordinateCovariantCommutation
import YangMillsUniqueness.Geometry.NodeIntrinsicCurvatureDerivative
import YangMillsUniqueness.Gauge.OpenGaugeTestCovariance

/-! Genuine commutation of gauge derivatives with finite background
connection coefficients. The background curvature is made from literal
Frechet derivatives and coefficient products, not supplied as a law. -/
namespace YangMillsUniqueness.Geometry.MetricTensorCovariantCommutation
noncomputable section
open MeasureTheory Spatial Gauge Set Metric Filter
open CoordinateGauge WeakCoulombAlignment
open scoped ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {J : Type*} [Fintype J]

abbrev Background (J : Type*) := Fin 4 → J → J → EuclideanFour → ℝ

def correction (K : Background J) (q : J → EuclideanFour → MatrixFiber rank)
    (x : EuclideanFour) (i : Fin 4) (a : J) : MatrixFiber rank := ∑ b : J,K i a b x • q b x

def first (A : MatrixConnection rank) (K : Background J) (q : J → EuclideanFour → MatrixFiber rank)
    (x : EuclideanFour) (i : Fin 4) (a : J) : MatrixFiber rank :=
  CoordinateCovariant.derivative A (q a) x i-correction K q x i a

def second (A : MatrixConnection rank) (K : Background J) (q : J → EuclideanFour → MatrixFiber rank)
    (x : EuclideanFour) (i j : Fin 4) (a : J) : MatrixFiber rank :=
  CoordinateCovariant.derivative A (fun y => first A K q y j a) x i-
    correction K (fun b y => first A K q y j b) x i a

def backgroundCurvature (K : Background J) (x : EuclideanFour) (i j : Fin 4) (a b : J) : ℝ :=
  testDerivative (K j a b) x i-testDerivative (K i a b) x j-
    ∑ c : J,(K i a c x*K j c b x-K j a c x*K i c b x)

theorem derivative_sum (A : MatrixConnection rank) (f : J → EuclideanFour → MatrixFiber rank)
    (x : EuclideanFour) (hf : ∀ a,DifferentiableAt ℝ (f a) x) (i : Fin 4) :
    CoordinateCovariant.derivative A (fun y => ∑ a : J,f a y) x i=
      ∑ a : J,CoordinateCovariant.derivative A (f a) x i := by
  unfold CoordinateCovariant.derivative
  rw [fderiv_fun_sum (fun a _ => hf a)]
  simp only [sum_apply,Ring.lie_def,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem derivative_first (A : MatrixConnection rank)
    (hA : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (K : Background J) (q : J → EuclideanFour → MatrixFiber rank)
    (hq : ∀ a,ContDiff ℝ (⊤ : ℕ∞) (q a)) (x : EuclideanFour)
    (hK : ∀ i a b,DifferentiableAt ℝ (K i a b) x) (i j : Fin 4) (a : J) :
    CoordinateCovariant.derivative A (fun y => first A K q y j a) x i=
      CoordinateCovariant.derivative A (fun y => CoordinateCovariant.derivative A (q a) y j) x i-
        ∑ b : J,(testDerivative (K j a b) x i • q b x+
          K j a b x • CoordinateCovariant.derivative A (q b) x i) := by
  have hD : DifferentiableAt ℝ (fun y => CoordinateCovariant.derivative A (q a) y j) x :=
    (WeakCovariantGauge.smooth_covariantCoefficients A hA (q a) (hq a) j).differentiable (by simp) x
  have hprod (b : J) : DifferentiableAt ℝ (fun y => K j a b y • q b y) x :=
    (hK j a b).smul ((hq b).differentiable (by simp) x)
  have hsum : DifferentiableAt ℝ (fun y => correction K q y j a) x :=
    DifferentiableAt.fun_sum (fun b (_ : b∈(Finset.univ : Finset J)) => hprod b)
  change CoordinateCovariant.derivative A (fun y =>
    CoordinateCovariant.derivative A (q a) y j-correction K q y j a) x i=_
  rw [NodeIntrinsicCurvatureDerivative.covDerivative_sub A _ _ x hD hsum i]
  congr 1
  rw [show (fun y => correction K q y j a)=(fun y => ∑ b : J,K j a b y • q b y) from rfl,
    derivative_sum A (fun b y => K j a b y • q b y) x hprod i]
  exact Finset.sum_congr rfl (fun b _ => NodeIntrinsicCurvatureDerivative.covDerivative_smul A _ _ x
    (hK j a b) ((hq b).differentiable (by simp) x) i)

theorem backgroundCurvature_sum (K : Background J) (q : J → EuclideanFour → MatrixFiber rank)
    (x : EuclideanFour) (i j : Fin 4) (a : J) :
    (∑ b : J,backgroundCurvature K x i j a b • q b x)=
      (∑ b : J,(testDerivative (K j a b) x i-testDerivative (K i a b) x j) • q b x)-
        ∑ b : J,∑ c : J,(K i a b x*K j b c x-K j a b x*K i b c x) • q c x := by
  have hs : (∑ b : J,∑ c : J,(K i a c x*K j c b x-K j a c x*K i c b x) • q b x)=
      ∑ b : J,∑ c : J,(K i a b x*K j b c x-K j a b x*K i b c x) • q c x :=
    Finset.sum_comm
  simp only [backgroundCurvature,sub_smul,Finset.sum_smul,Finset.sum_sub_distrib]
  simpa only [sub_smul,Finset.sum_sub_distrib] using congrArg
    (fun v : MatrixFiber rank => (∑ b : J,testDerivative (K j a b) x i • q b x)-
      (∑ b : J,testDerivative (K i a b) x j • q b x)-v) hs

theorem commutation (A : MatrixConnection rank)
    (hA : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (K : Background J) (q : J → EuclideanFour → MatrixFiber rank)
    (hq : ∀ a,ContDiff ℝ (⊤ : ℕ∞) (q a)) (x : EuclideanFour)
    (hK : ∀ i a b,DifferentiableAt ℝ (K i a b) x) (i j : Fin 4) (a : J) :
    second A K q x i j a-second A K q x j i a=
      ⁅CoordinateCurvature.curvature A x i j,q a x⁆-
        ∑ b : J,backgroundCurvature K x i j a b • q b x := by
  have hcomm := CoordinateCovariantCommutation.smooth A hA (q a) (hq a) x i j
  rw [backgroundCurvature_sum]
  unfold second
  rw [derivative_first A hA K q hq x hK i j a,derivative_first A hA K q hq x hK j i a]
  simp only [correction,first,smul_sub,Finset.smul_sum,smul_smul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,sub_smul]
  rw [←hcomm]
  abel

abbrev Pair := Fin 4×Fin 4

def twoSlots (Γ : EuclideanFour → Fin 4 → Fin 4 → Fin 4 → ℝ) : Background Pair :=
  fun i a b x => (if b.2=a.2 then Γ x b.1 i a.1 else 0)+
    (if b.1=a.1 then Γ x b.2 i a.2 else 0)

theorem correction_twoSlots (Γ : EuclideanFour → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (q : Pair → EuclideanFour → MatrixFiber rank) (x : EuclideanFour) (i : Fin 4) (a : Pair) :
    correction (twoSlots Γ) q x i a=
      (∑ l : Fin 4,Γ x l i a.1 • q (l,a.2) x)+∑ l : Fin 4,Γ x l i a.2 • q (a.1,l) x := by
  simp [correction,twoSlots,Fintype.sum_prod_type,add_smul,Finset.sum_add_distrib]

def curvatureFields (A : MatrixConnection rank) : Pair → EuclideanFour → MatrixFiber rank :=
  fun a x => CoordinateCurvature.curvature A x a.1 a.2

theorem first_curvature_eq (g : MetricChristoffelCurvature.MetricField) (A : MatrixConnection rank)
    (x : EuclideanFour) (i : Fin 4) (a : Pair) :
    first A (twoSlots (MetricChristoffelCurvature.christoffel g)) (curvatureFields A) x i a=
      MetricChristoffelCurvature.derivativeCurvature g A x i a.1 a.2 := by
  rw [first,correction_twoSlots]
  rw [show curvatureFields A a=(fun y => CoordinateCurvature.curvature A y a.1 a.2) from rfl]
  dsimp only [curvatureFields,MetricChristoffelCurvature.derivativeCurvature]
  abel

section ActualMetric
open Bundle Manifold ManifoldTangentMetric
open scoped Bundle
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] (p : M)

def background : Background Pair := twoSlots (MetricChristoffelCurvature.christoffel (metric p))

theorem background_differentiable {x : EuclideanFour} (hx : x∈(chartAt Domain p).target)
    (i : Fin 4) (a b : Pair) : DifferentiableAt ℝ (background p i a b) x := by
  have hd (l j k : Fin 4) : DifferentiableAt ℝ
      (fun y => MetricChristoffelCurvature.christoffel (metric p) y l j k) x :=
    ((NodeIntrinsicCurvatureDerivative.gamma_smooth (p := p) l j k).contDiffAt
      ((chartAt Domain p).open_target.mem_nhds hx)).differentiableAt (by simp)
  have hz : DifferentiableAt ℝ (fun _ : EuclideanFour => (0 : ℝ)) x := differentiableAt_const (0 : ℝ)
  unfold background twoSlots
  split_ifs <;> first | exact (hd _ _ _).add (hd _ _ _) | exact (hd _ _ _).add hz |
    exact hz.add (hd _ _ _) | exact hz.add hz

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem second_source_eq (A : MatrixConnection rank) (x : EuclideanFour) (i j : Fin 4) (a b : Fin 4) :
    second A (background p) (curvatureFields A) x i j (a,b)-
      (∑ l : Fin 4,MetricChristoffelCurvature.christoffel (metric p) x l i j •
        MetricChristoffelCurvature.derivativeCurvature (metric p) A x l a b)=
      NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x a b j i := by
  unfold second
  change CoordinateCovariant.derivative A (fun y => first A
      (twoSlots (MetricChristoffelCurvature.christoffel (metric p))) (curvatureFields A) y j (a,b)) x i-
    correction (twoSlots (MetricChristoffelCurvature.christoffel (metric p)))
      (fun c y => first A (twoSlots (MetricChristoffelCurvature.christoffel (metric p)))
        (curvatureFields A) y j c) x i (a,b)-_=_
  simp_rw [first_curvature_eq]
  rw [correction_twoSlots]
  simp only [NodeIntrinsicCurvatureDerivative.secondSource]
  abel

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem metric_symmetric (x : EuclideanFour) (a b : Fin 4) : metric p x a b=metric p x b a := by
  change inner ℝ (frame p ((chartAt Domain p).symm x) a) (frame p ((chartAt Domain p).symm x) b)=
    inner ℝ (frame p ((chartAt Domain p).symm x) b) (frame p ((chartAt Domain p).symm x) a)
  exact real_inner_comm _ _

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem christoffel_symmetric (x : EuclideanFour) (l i j : Fin 4) :
    MetricChristoffelCurvature.christoffel (metric p) x l i j=
      MetricChristoffelCurvature.christoffel (metric p) x l j i :=
  MetricChristoffelCurvature.christoffel_sym (metric p) (metric_symmetric p) x l i j

theorem source_commutation (A : MatrixConnection rank)
    (hA : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    {x : EuclideanFour} (hx : x∈(chartAt Domain p).target) (i j a b : Fin 4) :
    NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x a b j i-
      NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x a b i j=
      ⁅CoordinateCurvature.curvature A x i j,CoordinateCurvature.curvature A x a b⁆-
        ∑ c : Pair,backgroundCurvature (background p) x i j (a,b) c •
          CoordinateCurvature.curvature A x c.1 c.2 := by
  have hs : (∑ l : Fin 4,MetricChristoffelCurvature.christoffel (metric p) x l i j •
      MetricChristoffelCurvature.derivativeCurvature (metric p) A x l a b)=
      ∑ l : Fin 4,MetricChristoffelCurvature.christoffel (metric p) x l j i •
        MetricChristoffelCurvature.derivativeCurvature (metric p) A x l a b := by
    exact Finset.sum_congr rfl (fun l _ => congrArg (fun v : ℝ => v •
      MetricChristoffelCurvature.derivativeCurvature (metric p) A x l a b)
        (christoffel_symmetric p x l i j))
  rw [←second_source_eq p A x i j a b,←second_source_eq p A x j i a b,hs,sub_sub_sub_cancel_right]
  exact commutation A hA (background p) (curvatureFields A)
    (fun c => CoordinateCovariant.contDiff_curvature A hA c.1 c.2) x
    (background_differentiable p hx) i j (a,b)

theorem background_smooth (i : Fin 4) (a b : Pair) :
    ContDiffOn ℝ (⊤ : ℕ∞) (background p i a b) (chartAt Domain p).target := by
  have hΓ (l j k : Fin 4) := NodeIntrinsicCurvatureDerivative.gamma_smooth (p := p) l j k
  have hz : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : EuclideanFour => (0 : ℝ)) (chartAt Domain p).target := contDiffOn_const
  unfold background twoSlots
  split_ifs <;> first | exact (hΓ _ _ _).add (hΓ _ _ _) | exact (hΓ _ _ _).add hz |
    exact hz.add (hΓ _ _ _) | exact hz.add hz

theorem backgroundCurvature_smooth (i j : Fin 4) (a b : Pair) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => backgroundCurvature (background p) x i j a b)
      (chartAt Domain p).target := by
  have hd (k : Fin 4) (c d : Pair) (l : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => testDerivative (background p k c d) x l) (chartAt Domain p).target := by
    have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (background p k c d)) (chartAt Domain p).target := by
      intro x hx
      exact (((background_smooth p k c d).contDiffAt ((chartAt Domain p).open_target.mem_nhds hx)).fderiv_right
        (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
    exact hf.clm_apply contDiffOn_const
  exact ((hd j a b i).sub (hd i a b j)).sub (ContDiffOn.sum (fun c _ =>
    ((background_smooth p i a c).mul (background_smooth p j c b)).sub
      ((background_smooth p j a c).mul (background_smooth p i c b))))

variable (s : IntrinsicMetricPatch.Patch p) {b : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}
  (hBU : Metric.ball b r⊆s.U) (P : DiscreteRelativeGenerator.Node G b r)
  (R : SobolevGroupGauge.Data G b r) (B : MatrixConnection rank)
  (hB : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
  (hImage : R.gauged P.physical=SmoothConnectionGauge.valueLp b r B hB)
local notation "μ" => domainMeasure (Metric.ball b r)
local notation "Q" => NodeHigherCovariantCurvatureRegularity.effective P R
local notation "qF" => NodeSmoothOrbitCurvatureRegularity.component P
local notation "w" => IntrinsicMetricPatch.Patch.window (MetricPatchSubdomain.patch s isOpen_ball hBU)

def curvatureBound (i j : Fin 4) (a d : Pair) : ℝ :=
  CompactScalarGradient.bound (V := MatrixFiber rank) s.window
    (fun x => backgroundCurvature (background p) x i j a d)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem curvatureBound_nonneg (i j : Fin 4) (a d : Pair) :
    0≤curvatureBound (rank := rank) p s i j a d := CompactScalarGradient.bound_nonneg _ _

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem curvatureBound_ball_eq (i j : Fin 4) (a d : Pair) :
    CompactScalarGradient.bound (V := MatrixFiber rank) w
      (fun x => backgroundCurvature (background p) x i j a d)=curvatureBound (rank := rank) p s i j a d := rfl

def backgroundAction (i j : Fin 4) (a : Pair) : Lp (MatrixFiber rank) 2 μ :=
  ∑ d : Pair,CompactScalarGradient.multiply w
    (fun x => backgroundCurvature (background p) x i j a d)
    (backgroundCurvature_smooth p i j a d).continuousOn 2 (qF d.1 d.2)

theorem backgroundAction_ae (i j : Fin 4) (a : Pair) :
    backgroundAction p s hBU P i j a =ᵐ[μ] fun x =>
      ∑ d : Pair,backgroundCurvature (background p) x i j a d • qF d.1 d.2 x := by
  filter_upwards [HilbertArrayLp.lp_sum_ae μ 2 Finset.univ (fun d : Pair =>
      CompactScalarGradient.multiply w (fun x => backgroundCurvature (background p) x i j a d)
        (backgroundCurvature_smooth p i j a d).continuousOn 2 (qF d.1 d.2)),
    ae_all_iff.mpr (fun d : Pair => CompactScalarGradient.multiply_ae w
      (fun x => backgroundCurvature (background p) x i j a d)
      (backgroundCurvature_smooth p i j a d).continuousOn 2 (qF d.1 d.2))] with x hs hm
  exact hs.trans (Finset.sum_congr rfl fun d _ => hm d)

theorem norm_backgroundAction_le (i j : Fin 4) (a : Pair) :
    ‖backgroundAction p s hBU P i j a‖≤∑ d : Pair,curvatureBound (rank := rank) p s i j a d*‖qF d.1 d.2‖ := by
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun d _ => by
    simpa only [curvatureBound_ball_eq] using CompactScalarGradient.norm_multiply_le w
      (fun x => backgroundCurvature (background p) x i j a d)
      (backgroundCurvature_smooth p i j a d).continuousOn 2 (qF d.1 d.2))

include hImage in
theorem node_commutation_ae (hr : 0<r) (i j a c : Fin 4) : ∀ᵐ x ∂μ,
    NodeIntrinsicCurvatureDerivative.secondMetric s hBU P R B hB a c j x i-
      NodeIntrinsicCurvatureDerivative.secondMetric s hBU P R B hB a c i x j=
      ⁅qF i j x,qF a c x⁆-
        ∑ d : Pair,backgroundCurvature (background p) x i j (a,c) d • qF d.1 d.2 x := by
  filter_upwards [NodeIntrinsicCurvatureDerivative.secondMetric_source_ae s hBU P R B hB hImage hr a c j,
    NodeIntrinsicCurvatureDerivative.secondMetric_source_ae s hBU P R B hB hImage hr a c i,
    NodeIntrinsicCurvatureDerivative.curvature_source_ae P R B hB hImage hr i j,
    NodeIntrinsicCurvatureDerivative.curvature_source_ae P R B hB hImage hr a c,
    ae_all_iff.mpr (fun d : Pair => NodeIntrinsicCurvatureDerivative.curvature_source_ae P R B hB hImage hr d.1 d.2),
    NodeHigherCovariantCurvatureRegularity.effective_orthogonal P R,ae_restrict_mem measurableSet_ball]
    with x hji hij hF hq hd ho hx
  have htarget := s.patch_target (hBU hx)
  calc
    _ = MatrixFiber.transpose (Q x)*(NodeIntrinsicCurvatureDerivative.secondSource (p := p) B x a c j i-
        NodeIntrinsicCurvatureDerivative.secondSource (p := p) B x a c i j)*Q x := by
      rw [hji,hij]
      simp only [PiLp.toLp_apply,mul_sub,sub_mul]
    _ = MatrixFiber.transpose (Q x)*(⁅CoordinateCurvature.curvature B x i j,CoordinateCurvature.curvature B x a c⁆-
        ∑ d : Pair,backgroundCurvature (background p) x i j (a,c) d • CoordinateCurvature.curvature B x d.1 d.2)*Q x :=
      congrArg (fun v : MatrixFiber rank => MatrixFiber.transpose (Q x)*v*Q x)
        (source_commutation p B hB htarget i j a c)
    _ = _ := by
      rw [hF,hq,OpenGaugeTestCovariance.bracket_conjugate ho]
      simp only [mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,hd]

end ActualMetric

end
end YangMillsUniqueness.Geometry.MetricTensorCovariantCommutation
