import YangMillsUniqueness.Gauge.NodeHigherCovariantCurvatureRegularity
import YangMillsUniqueness.Gauge.NodeSmoothOrbitCovariantBianchi
import YangMillsUniqueness.Geometry.SmoothMetricFluxCoefficients
import YangMillsUniqueness.Geometry.MetricPatchSubdomain
import YangMillsUniqueness.Geometry.MetricChristoffelCurvature
import YangMillsUniqueness.Spatial.CompactScalarGradient

/-! Actual Christoffel corrections of the SAME weak node derivatives.
The metric is the genuine smooth manifold metric. Both curvature slots
are retained, and the corrected first derivative is identified with the
intrinsic smooth-source derivative under the SAME effective weak gauge. -/
namespace YangMillsUniqueness.Geometry.NodeIntrinsicCurvatureDerivative
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric MetricChristoffelCurvature
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)
  {rank : ℕ} {b : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}
  (hBU : ball b r⊆s.U)
local notation "w" => IntrinsicMetricPatch.Patch.window (MetricPatchSubdomain.patch s isOpen_ball hBU)
local notation "μ" => domainMeasure (ball b r)

theorem metricDerivative_smooth (a i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => metricDerivative (metric p) x a i j) (chartAt Domain p).target := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun x => metric p x i j)) (chartAt Domain p).target := by
    intro x hx
    exact (((metric_smooth_entry p i j).contDiffAt ((chartAt Domain p).open_target.mem_nhds hx)).fderiv_right
      (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
  exact hd.clm_apply contDiffOn_const

theorem gamma_smooth (l i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel (metric p) x l i j) (chartAt Domain p).target := by
  apply contDiffOn_const.mul
  apply ContDiffOn.sum
  intro a _
  exact (SmoothMetricFluxCoefficients.inverse_smooth (metric p) (metric_smooth_entry p)
    (fun x hx => (metric_posDef p hx).det_pos.ne') l a).mul
      (((metricDerivative_smooth (p := p) i j a).add (metricDerivative_smooth (p := p) j i a)).sub
        (metricDerivative_smooth (p := p) a i j))

def gammaMultiply (q : ℝ≥0∞) [Fact (1≤q)] (l i j : Fin 4)
    (F : Lp (MatrixFiber rank) q μ) : Lp (MatrixFiber rank) q μ :=
  CompactScalarGradient.multiply w (fun x => christoffel (metric p) x l i j)
    (gamma_smooth (p := p) l i j).continuousOn q F

theorem gammaMultiply_ae (q : ℝ≥0∞) [Fact (1≤q)] (l i j : Fin 4)
    (F : Lp (MatrixFiber rank) q μ) : gammaMultiply s hBU q l i j F =ᵐ[μ]
      fun x => christoffel (metric p) x l i j • F x :=
  CompactScalarGradient.multiply_ae w _ (gamma_smooth (p := p) l i j).continuousOn q F

def gammaBound (l i j : Fin 4) : ℝ :=
  CompactScalarGradient.bound (V := MatrixFiber rank) w (fun x => christoffel (metric p) x l i j)

theorem norm_gammaMultiply_le (q : ℝ≥0∞) [Fact (1≤q)] (l i j : Fin 4)
    (F : Lp (MatrixFiber rank) q μ) : ‖gammaMultiply s hBU q l i j F‖≤gammaBound (rank := rank) s hBU l i j*‖F‖ :=
  CompactScalarGradient.norm_multiply_le w _ (gamma_smooth (p := p) l i j).continuousOn q F

variable (P : DiscreteRelativeGenerator.Node G b r) (R : SobolevGroupGauge.Data G b r)
  (B : MatrixConnection rank) (hB : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
  (hImage : R.gauged P.physical=SmoothConnectionGauge.valueLp b r B hB)
local notation "qF" => NodeSmoothOrbitCurvatureRegularity.component P
local notation "CF" => NodeSmoothOrbitCurvatureRegularity.covariant P R B hB
local notation "first" => NodeHigherCovariantCurvatureRegularity.first P R B hB
local notation "Q" => NodeHigherCovariantCurvatureRegularity.effective P R

def firstMetric (i j k : Fin 4) : Lp (MatrixFiber rank) 2 μ := first i j k-
  (∑ l : Fin 4,gammaMultiply s hBU 2 l k i (qF l j))-
  ∑ l : Fin 4,gammaMultiply s hBU 2 l k j (qF i l)

theorem firstMetric_ae (i j k : Fin 4) : firstMetric s hBU P R B hB i j k =ᵐ[μ] fun x =>
    CF i j x k-(∑ l : Fin 4,christoffel (metric p) x l k i • qF l j x)-
      ∑ l : Fin 4,christoffel (metric p) x l k j • qF i l x := by
  filter_upwards [Lp.coeFn_sub
      (first i j k-∑ l : Fin 4,gammaMultiply s hBU 2 l k i (qF l j))
      (∑ l : Fin 4,gammaMultiply s hBU 2 l k j (qF i l)),
    Lp.coeFn_sub (first i j k) (∑ l : Fin 4,gammaMultiply s hBU 2 l k i (qF l j)),
    NodeHigherCovariantCurvatureRegularity.first_ae P R B hB i j k,
    HilbertArrayLp.lp_sum_ae μ 2 Finset.univ (fun l : Fin 4 => gammaMultiply s hBU 2 l k i (qF l j)),
    HilbertArrayLp.lp_sum_ae μ 2 Finset.univ (fun l : Fin 4 => gammaMultiply s hBU 2 l k j (qF i l)),
    ae_all_iff.mpr (fun l : Fin 4 => gammaMultiply_ae s hBU 2 l k i (qF l j)),
    ae_all_iff.mpr (fun l : Fin 4 => gammaMultiply_ae s hBU 2 l k j (qF i l))] with x hs ht hc h1 h2 hg1 hg2
  dsimp only [firstMetric]
  rw [hs]
  simp only [Pi.sub_apply]
  rw [ht]
  simp only [Pi.sub_apply]
  rw [hc,h1,h2]
  rw [Finset.sum_congr rfl (fun l _ => hg1 l),Finset.sum_congr rfl (fun l _ => hg2 l)]

include hImage in
theorem curvature_source (hr : 0<r) : P.connection.curvature=
    TensorCurvatureTransfer.conjugate Q (SmoothConnectionGauge.curvatureLp b r B hB)
      (NodeHigherCovariantCurvatureRegularity.effective_orthogonal P R) := by
  rw [NodeSmoothOrbitCurvatureRegularity.curvature_eq P R B hB hImage hr]
  exact WeakGaugeComposition.conjugate_compose
    (NodeSmoothOrbitCurvatureRegularity.inverseValue R) P.gauge.val
    (NodeSmoothOrbitCurvatureRegularity.inverse_orthogonal R) P.orthogonal.property _

include hImage in
theorem curvature_source_ae (hr : 0<r) (i j : Fin 4) : qF i j =ᵐ[μ]
    fun x => MatrixFiber.transpose (Q x)*CoordinateCurvature.curvature B x i j*Q x := by
  filter_upwards [NodeSmoothOrbitCurvatureRegularity.component_ae P i j,
    TensorCurvatureTransfer.conjugate_ae Q (SmoothConnectionGauge.curvatureLp b r B hB)
      (NodeHigherCovariantCurvatureRegularity.effective_orthogonal P R),
    SmoothConnectionGauge.curvatureLp_ae b r B hB] with x hc hQ hF
  rw [curvature_source P R B hB hImage hr] at hc
  rw [hc,hQ,hF]
  rfl

include hImage in
theorem firstMetric_source_ae (hr : 0<r) (i j k : Fin 4) : firstMetric s hBU P R B hB i j k =ᵐ[μ]
    fun x => MatrixFiber.transpose (Q x)*derivativeCurvature (metric p) B x k i j*Q x := by
  filter_upwards [firstMetric_ae s hBU P R B hB i j k,
    NodeSmoothOrbitCovariantBianchi.covariant_ae P R B hB i j,
    ae_all_iff.mpr (fun l : Fin 4 => curvature_source_ae P R B hB hImage hr l j),
    ae_all_iff.mpr (fun l : Fin 4 => curvature_source_ae P R B hB hImage hr i l)] with x hc hC hF1 hF2
  rw [hc,hC k]
  simp only [hF1,hF2,derivativeCurvature,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  rfl

def curvatureGradient (hr : 0<r) (i j : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  (NodeSmoothOrbitCurvatureRegularity.exists_gradient P R B hB hImage hr i j).choose

theorem curvatureGradient_weak (hr : 0<r) (i j : Fin 4) :
    WeakGradient (ball b r) (qF i j) (curvatureGradient P R B hB hImage hr i j) :=
  (NodeSmoothOrbitCurvatureRegularity.exists_gradient P R B hB hImage hr i j).choose_spec.1

theorem curvatureGradient_relation (hr : 0<r) (i j : Fin 4) : CF i j =ᵐ[μ]
    fun x => curvatureGradient P R B hB hImage hr i j x+
      WeakNeumannSolver.coefficientBracket (P.connection.two x) (qF i j x) := by
  filter_upwards [(NodeSmoothOrbitCurvatureRegularity.exists_gradient P R B hB hImage hr i j).choose_spec.2]
    with x hx
  exact hx.symm

def gammaCovariant (l k i a c : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  CompactScalarGradient.gradient w (fun x => christoffel (metric p) x l k i)
    (gamma_smooth (p := p) l k i) (qF a c) (CF a c)

include hImage in
theorem gamma_hasCovariantGradient (hr : 0<r) (l k i a c : Fin 4) :
    WeakCovariantGauge.HasCovariantGradient (ball b r) P.connection.two
      (gammaMultiply s hBU 2 l k i (qF a c)) (gammaCovariant s hBU P R B hB l k i a c) :=
  CompactScalarGradient.covariant_gradient w _ (gamma_smooth (p := p) l k i) P.connection.two
    (qF a c) (curvatureGradient P R B hB hImage hr a c) (CF a c)
    (curvatureGradient_weak P R B hB hImage hr a c) (curvatureGradient_relation P R B hB hImage hr a c)

theorem covariant_sub {U : Set Domain} (a : Domain → CoefficientFiber rank)
    (f g : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D E : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hf : WeakCovariantGauge.HasCovariantGradient U a f D)
    (hg : WeakCovariantGauge.HasCovariantGradient U a g E) :
    WeakCovariantGauge.HasCovariantGradient U a (f-g : Lp (MatrixFiber rank) 2 (domainMeasure U))
      (D-E : Lp (CoefficientFiber rank) 2 (domainMeasure U)) := by
  apply SmoothWeakGradient.weakGradient_congr (WeakCoulombSubtraction.weakGradient_sub hf hg)
    (Lp.coeFn_sub f g).symm
  filter_upwards [Lp.coeFn_sub f g,Lp.coeFn_sub D E] with x hfg hDE
  rw [hfg,hDE]
  apply PiLp.ext
  intro k
  simp only [Pi.sub_apply,PiLp.sub_apply,WeakNeumannSolver.coefficientBracket_apply,
    Ring.lie_def,mul_sub,sub_mul]
  abel

def firstGaugeCovariant (i j k : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  NodeHigherCovariantCurvatureRegularity.second P R B hB i j k-
    (∑ l : Fin 4,gammaCovariant s hBU P R B hB l k i l j)-
    ∑ l : Fin 4,gammaCovariant s hBU P R B hB l k j i l

include hImage in
theorem firstMetric_hasCovariantGradient (hr : 0<r) (i j k : Fin 4) :
    WeakCovariantGauge.HasCovariantGradient (ball b r) P.connection.two
      (firstMetric s hBU P R B hB i j k) (firstGaugeCovariant s hBU P R B hB i j k) :=
  covariant_sub P.connection.two _ _ _ _
    (covariant_sub P.connection.two _ _ _ _
      (NodeHigherCovariantCurvatureRegularity.first_hasCovariantGradient P R B hB hImage hr i j k)
      (CompactScalarGradient.sum_covariant w Finset.univ P.connection.two _ _
        (fun l _ => gamma_hasCovariantGradient s hBU P R B hB hImage hr l k i l j)))
    (CompactScalarGradient.sum_covariant w Finset.univ P.connection.two _ _
      (fun l _ => gamma_hasCovariantGradient s hBU P R B hB hImage hr l k j i l))

theorem covDerivative_sub (A : MatrixConnection rank) (f g : Domain → MatrixFiber rank) (x : Domain)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin 4) :
    CoordinateCovariant.derivative A (fun y => f y-g y) x k=
      CoordinateCovariant.derivative A f x k-CoordinateCovariant.derivative A g x k := by
  unfold CoordinateCovariant.derivative
  rw [fderiv_fun_sub hf hg]
  simp only [sub_apply,Ring.lie_def,mul_sub,sub_mul]
  abel

theorem covDerivative_sum (A : MatrixConnection rank) (f : Fin 4 → Domain → MatrixFiber rank) (x : Domain)
    (hf : ∀ m,DifferentiableAt ℝ (f m) x) (k : Fin 4) :
    CoordinateCovariant.derivative A (fun y => ∑ m : Fin 4,f m y) x k=
      ∑ m : Fin 4,CoordinateCovariant.derivative A (f m) x k := by
  unfold CoordinateCovariant.derivative
  rw [fderiv_fun_sum (fun m _ => hf m)]
  simp only [sum_apply,Ring.lie_def,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem covDerivative_smul (A : MatrixConnection rank) (f : Domain → ℝ) (q : Domain → MatrixFiber rank)
    (x : Domain) (hf : DifferentiableAt ℝ f x) (hq : DifferentiableAt ℝ q x) (k : Fin 4) :
    CoordinateCovariant.derivative A (fun y => f y • q y) x k=
      testDerivative f x k • q x+f x • CoordinateCovariant.derivative A q x k := by
  unfold CoordinateCovariant.derivative testDerivative
  rw [fderiv_fun_smul hf hq]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    Ring.lie_def,Reuse.mul_real_smul,Reuse.real_smul_mul,smul_sub,smul_add,EuclideanSpace.basisFun_apply]
  abel

include hB in
theorem sourceFirst_smooth (i j k : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun x => derivativeCurvature (metric p) B x k i j) (chartAt Domain p).target := by
  exact ((NodeHigherCovariantCurvatureRegularity.sourceFirst_smooth B hB i j k).contDiffOn.sub
    (ContDiffOn.sum (fun l _ => (gamma_smooth (p := p) l k i).smul
      (CoordinateCovariant.contDiff_curvature B hB l j).contDiffOn))).sub
    (ContDiffOn.sum (fun l _ => (gamma_smooth (p := p) l k j).smul
      (CoordinateCovariant.contDiff_curvature B hB i l).contDiffOn))

include hB in
theorem sourceFirstDerivative_formula {x : Domain} (hx : x∈(chartAt Domain p).target) (i j k n : Fin 4) :
    CoordinateCovariant.derivative B (fun y => derivativeCurvature (metric p) B y k i j) x n=
      CoordinateCovariant.derivative B (NodeHigherCovariantCurvatureRegularity.sourceFirst B i j k) x n-
        (∑ l : Fin 4,CoordinateCovariant.derivative B
          (fun y => christoffel (metric p) y l k i • CoordinateCurvature.curvature B y l j) x n)-
        ∑ l : Fin 4,CoordinateCovariant.derivative B
          (fun y => christoffel (metric p) y l k j • CoordinateCurvature.curvature B y i l) x n := by
  have hF (a c : Fin 4) : DifferentiableAt ℝ (fun y => CoordinateCurvature.curvature B y a c) x :=
    (CoordinateCovariant.contDiff_curvature B hB a c).differentiable (by simp) x
  have hΓ (l a c : Fin 4) : DifferentiableAt ℝ (fun y => christoffel (metric p) y l a c) x :=
    ((gamma_smooth (p := p) l a c).contDiffAt ((chartAt Domain p).open_target.mem_nhds hx)).differentiableAt (by simp)
  have h1 := (NodeHigherCovariantCurvatureRegularity.sourceFirst_smooth B hB i j k).differentiable (by simp) x
  have h2 : DifferentiableAt ℝ (fun y => ∑ l : Fin 4,christoffel (metric p) y l k i • CoordinateCurvature.curvature B y l j) x :=
    DifferentiableAt.fun_sum (fun l (_ : l∈(Finset.univ : Finset (Fin 4))) => (hΓ l k i).smul (hF l j))
  have h3 : DifferentiableAt ℝ (fun y => ∑ l : Fin 4,christoffel (metric p) y l k j • CoordinateCurvature.curvature B y i l) x :=
    DifferentiableAt.fun_sum (fun l (_ : l∈(Finset.univ : Finset (Fin 4))) => (hΓ l k j).smul (hF i l))
  let f₁ := NodeHigherCovariantCurvatureRegularity.sourceFirst B i j k
  let f₂ := fun y => ∑ l : Fin 4,christoffel (metric p) y l k i • CoordinateCurvature.curvature B y l j
  let f₃ := fun y => ∑ l : Fin 4,christoffel (metric p) y l k j • CoordinateCurvature.curvature B y i l
  calc
    _ = CoordinateCovariant.derivative B (fun y => (f₁-f₂) y-f₃ y) x n := rfl
    _ = CoordinateCovariant.derivative B (f₁-f₂) x n-CoordinateCovariant.derivative B f₃ x n :=
      covDerivative_sub B (f₁-f₂) f₃ x (h1.sub h2) h3 n
    _ = _ := by
      change CoordinateCovariant.derivative B (fun y => f₁ y-f₂ y) x n-CoordinateCovariant.derivative B f₃ x n=_
      rw [covDerivative_sub B f₁ f₂ x h1 h2 n]
      change _-CoordinateCovariant.derivative B (fun y => ∑ l : Fin 4,
        christoffel (metric p) y l k j • CoordinateCurvature.curvature B y i l) x n=_
      rw [covDerivative_sum B
        (fun l y => christoffel (metric p) y l k j • CoordinateCurvature.curvature B y i l)
        x (fun l => (hΓ l k j).smul (hF i l)) n]
      change (CoordinateCovariant.derivative B f₁ x n-CoordinateCovariant.derivative B
        (fun y => ∑ l : Fin 4,christoffel (metric p) y l k i • CoordinateCurvature.curvature B y l j) x n)-_=_
      rw [covDerivative_sum B
        (fun l y => christoffel (metric p) y l k i • CoordinateCurvature.curvature B y l j)
        x (fun l => (hΓ l k i).smul (hF l j)) n]

include hImage in
theorem gammaCovariant_source_ae (hr : 0<r) (l k i a c : Fin 4) :
    gammaCovariant s hBU P R B hB l k i a c =ᵐ[μ] fun x => WithLp.toLp 2 (fun n : Fin 4 =>
      MatrixFiber.transpose (Q x)*CoordinateCovariant.derivative B
        (fun y => christoffel (metric p) y l k i • CoordinateCurvature.curvature B y a c) x n*Q x) := by
  filter_upwards [CompactScalarGradient.gradient_ae w (fun x => christoffel (metric p) x l k i)
      (gamma_smooth (p := p) l k i) (qF a c) (CF a c),curvature_source_ae P R B hB hImage hr a c,
    NodeSmoothOrbitCovariantBianchi.covariant_ae P R B hB a c,
    ae_restrict_mem measurableSet_ball] with x hg hF hC hx
  have htarget := s.patch_target (hBU hx)
  have hΓ := ((gamma_smooth (p := p) l k i).contDiffAt
    ((chartAt Domain p).open_target.mem_nhds htarget)).differentiableAt (by simp)
  have hcurv := (CoordinateCovariant.contDiff_curvature B hB a c).differentiable (by simp) x
  dsimp only [gammaCovariant]
  rw [hg]
  apply PiLp.ext
  intro n
  simp only [WeakCutoff.cutoffGradient_apply,PiLp.toLp_apply]
  rw [hF,hC n,covDerivative_smul B _ _ x hΓ hcurv]
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  rfl

include hImage in
theorem firstGaugeCovariant_source_ae (hr : 0<r) (i j k : Fin 4) :
    firstGaugeCovariant s hBU P R B hB i j k =ᵐ[μ] fun x => WithLp.toLp 2 (fun n : Fin 4 =>
      MatrixFiber.transpose (Q x)*CoordinateCovariant.derivative B
        (fun y => derivativeCurvature (metric p) B y k i j) x n*Q x) := by
  filter_upwards [Lp.coeFn_sub
      (NodeHigherCovariantCurvatureRegularity.second P R B hB i j k-
        ∑ l : Fin 4,gammaCovariant s hBU P R B hB l k i l j)
      (∑ l : Fin 4,gammaCovariant s hBU P R B hB l k j i l),
    Lp.coeFn_sub (NodeHigherCovariantCurvatureRegularity.second P R B hB i j k)
      (∑ l : Fin 4,gammaCovariant s hBU P R B hB l k i l j),
    NodeHigherCovariantCurvatureRegularity.second_ae P R B hB i j k,
    HilbertArrayLp.lp_sum_ae μ 2 Finset.univ (fun l : Fin 4 => gammaCovariant s hBU P R B hB l k i l j),
    HilbertArrayLp.lp_sum_ae μ 2 Finset.univ (fun l : Fin 4 => gammaCovariant s hBU P R B hB l k j i l),
    ae_all_iff.mpr (fun l : Fin 4 => gammaCovariant_source_ae s hBU P R B hB hImage hr l k i l j),
    ae_all_iff.mpr (fun l : Fin 4 => gammaCovariant_source_ae s hBU P R B hB hImage hr l k j i l),
    ae_restrict_mem measurableSet_ball] with x hs ht hH h1 h2 hg1 hg2 hx
  dsimp only [firstGaugeCovariant]
  rw [hs]
  simp only [Pi.sub_apply]
  rw [ht]
  simp only [Pi.sub_apply]
  rw [h1,h2]
  apply PiLp.ext
  intro n
  simp only [PiLp.sub_apply,PiLp.toLp_apply]
  have hsum (q : Fin 4 → CoefficientFiber rank) : (∑ l : Fin 4,q l) n=∑ l : Fin 4,q l n :=
    map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) n) q Finset.univ
  rw [hsum,hsum,hH n,sourceFirstDerivative_formula B hB (s.patch_target (hBU hx)) i j k n]
  simp only [hg1,hg2,PiLp.toLp_apply,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul]

def secondSource (x : Domain) (i j k n : Fin 4) : MatrixFiber rank :=
  CoordinateCovariant.derivative B (fun y => derivativeCurvature (metric p) B y k i j) x n-
    (∑ l : Fin 4,christoffel (metric p) x l n k • derivativeCurvature (metric p) B x l i j)-
    (∑ l : Fin 4,christoffel (metric p) x l n i • derivativeCurvature (metric p) B x k l j)-
    ∑ l : Fin 4,christoffel (metric p) x l n j • derivativeCurvature (metric p) B x k i l

def secondCorrection (i j k : Fin 4) : Lp (CoefficientFiber rank) 2 μ := HilbertArrayLp.assemble μ 2
  (fun n : Fin 4 => (∑ l : Fin 4,gammaMultiply s hBU 2 l n k (firstMetric s hBU P R B hB i j l))+
    (∑ l : Fin 4,gammaMultiply s hBU 2 l n i (firstMetric s hBU P R B hB l j k))+
    ∑ l : Fin 4,gammaMultiply s hBU 2 l n j (firstMetric s hBU P R B hB i l k))

def secondMetric (i j k : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  firstGaugeCovariant s hBU P R B hB i j k-secondCorrection s hBU P R B hB i j k

theorem secondCorrection_ae (i j k : Fin 4) : secondCorrection s hBU P R B hB i j k =ᵐ[μ]
    fun x => WithLp.toLp 2 (fun n : Fin 4 =>
      (∑ l : Fin 4,christoffel (metric p) x l n k • firstMetric s hBU P R B hB i j l x)+
      (∑ l : Fin 4,christoffel (metric p) x l n i • firstMetric s hBU P R B hB l j k x)+
      ∑ l : Fin 4,christoffel (metric p) x l n j • firstMetric s hBU P R B hB i l k x) := by
  have hslot (n a c d : Fin 4) :
      (∑ l : Fin 4,gammaMultiply s hBU 2 l n a (firstMetric s hBU P R B hB c d l) : Lp (MatrixFiber rank) 2 μ) =ᵐ[μ]
      fun x => ∑ l : Fin 4,christoffel (metric p) x l n a • firstMetric s hBU P R B hB c d l x := by
    filter_upwards [HilbertArrayLp.lp_sum_ae μ 2 Finset.univ
        (fun l : Fin 4 => gammaMultiply s hBU 2 l n a (firstMetric s hBU P R B hB c d l)),
      ae_all_iff.mpr (fun l : Fin 4 => gammaMultiply_ae s hBU 2 l n a (firstMetric s hBU P R B hB c d l))] with x hs hg
    exact hs.trans (Finset.sum_congr rfl fun l _ => hg l)
  have hslot2 (n : Fin 4) : (∑ l : Fin 4,gammaMultiply s hBU 2 l n i (firstMetric s hBU P R B hB l j k) : Lp (MatrixFiber rank) 2 μ) =ᵐ[μ]
      fun x => ∑ l : Fin 4,christoffel (metric p) x l n i • firstMetric s hBU P R B hB l j k x := by
    filter_upwards [HilbertArrayLp.lp_sum_ae μ 2 Finset.univ
        (fun l : Fin 4 => gammaMultiply s hBU 2 l n i (firstMetric s hBU P R B hB l j k)),
      ae_all_iff.mpr (fun l : Fin 4 => gammaMultiply_ae s hBU 2 l n i (firstMetric s hBU P R B hB l j k))] with x hs hg
    exact hs.trans (Finset.sum_congr rfl fun l _ => hg l)
  have hslot3 (n : Fin 4) : (∑ l : Fin 4,gammaMultiply s hBU 2 l n j (firstMetric s hBU P R B hB i l k) : Lp (MatrixFiber rank) 2 μ) =ᵐ[μ]
      fun x => ∑ l : Fin 4,christoffel (metric p) x l n j • firstMetric s hBU P R B hB i l k x := by
    filter_upwards [HilbertArrayLp.lp_sum_ae μ 2 Finset.univ
        (fun l : Fin 4 => gammaMultiply s hBU 2 l n j (firstMetric s hBU P R B hB i l k)),
      ae_all_iff.mpr (fun l : Fin 4 => gammaMultiply_ae s hBU 2 l n j (firstMetric s hBU P R B hB i l k))] with x hs hg
    exact hs.trans (Finset.sum_congr rfl fun l _ => hg l)
  let A := fun n : Fin 4 => ∑ l : Fin 4,gammaMultiply s hBU 2 l n k (firstMetric s hBU P R B hB i j l)
  let B₀ := fun n : Fin 4 => ∑ l : Fin 4,gammaMultiply s hBU 2 l n i (firstMetric s hBU P R B hB l j k)
  let C := fun n : Fin 4 => ∑ l : Fin 4,gammaMultiply s hBU 2 l n j (firstMetric s hBU P R B hB i l k)
  have hsum (n : Fin 4) : (A n+B₀ n+C n : Lp (MatrixFiber rank) 2 μ) =ᵐ[μ] fun x =>
      (∑ l : Fin 4,christoffel (metric p) x l n k • firstMetric s hBU P R B hB i j l x)+
      (∑ l : Fin 4,christoffel (metric p) x l n i • firstMetric s hBU P R B hB l j k x)+
      ∑ l : Fin 4,christoffel (metric p) x l n j • firstMetric s hBU P R B hB i l k x := by
    filter_upwards [Lp.coeFn_add (A n+B₀ n) (C n),Lp.coeFn_add (A n) (B₀ n),hslot n k i j,hslot2 n,hslot3 n]
      with x ha hb h1 h2 h3
    rw [ha]
    simp only [Pi.add_apply]
    rw [hb]
    simp only [Pi.add_apply]
    rw [h1,h2,h3]
  filter_upwards [HilbertArrayLp.assemble_ae μ 2 (fun n : Fin 4 =>
      (∑ l : Fin 4,gammaMultiply s hBU 2 l n k (firstMetric s hBU P R B hB i j l))+
      (∑ l : Fin 4,gammaMultiply s hBU 2 l n i (firstMetric s hBU P R B hB l j k))+
      ∑ l : Fin 4,gammaMultiply s hBU 2 l n j (firstMetric s hBU P R B hB i l k)),
    ae_all_iff.mpr hsum] with x ha hs
  dsimp only [secondCorrection]
  rw [ha]
  exact PiLp.ext (fun n => hs n)

include hImage in
theorem secondMetric_source_ae (hr : 0<r) (i j k : Fin 4) : secondMetric s hBU P R B hB i j k =ᵐ[μ]
    fun x => WithLp.toLp 2 (fun n : Fin 4 => MatrixFiber.transpose (Q x)*secondSource (p := p) B x i j k n*Q x) := by
  filter_upwards [Lp.coeFn_sub (firstGaugeCovariant s hBU P R B hB i j k) (secondCorrection s hBU P R B hB i j k),
    firstGaugeCovariant_source_ae s hBU P R B hB hImage hr i j k,secondCorrection_ae s hBU P R B hB i j k,
    ae_all_iff.mpr (fun l : Fin 4 => firstMetric_source_ae s hBU P R B hB hImage hr i j l),
    ae_all_iff.mpr (fun l : Fin 4 => firstMetric_source_ae s hBU P R B hB hImage hr l j k),
    ae_all_iff.mpr (fun l : Fin 4 => firstMetric_source_ae s hBU P R B hB hImage hr i l k)] with x hs hD hΓ h1 h2 h3
  dsimp only [secondMetric]
  rw [hs]
  simp only [Pi.sub_apply]
  rw [hD,hΓ]
  apply PiLp.ext
  intro n
  simp only [PiLp.sub_apply,PiLp.toLp_apply,h1,h2,h3,secondSource,mul_sub,sub_mul,
    Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  abel

include hImage in
theorem secondMetric_weak (hr : 0<r) (i j k : Fin 4) : WeakGradient (ball b r)
    (firstMetric s hBU P R B hB i j k) (fun x => secondMetric s hBU P R B hB i j k x+
      secondCorrection s hBU P R B hB i j k x-
        WeakNeumannSolver.coefficientBracket (P.connection.two x) (firstMetric s hBU P R B hB i j k x)) := by
  apply SmoothWeakGradient.weakGradient_congr
    (firstMetric_hasCovariantGradient s hBU P R B hB hImage hr i j k) (EventuallyEq.refl _ _)
  filter_upwards [Lp.coeFn_sub (firstGaugeCovariant s hBU P R B hB i j k) (secondCorrection s hBU P R B hB i j k)] with x hx
  rw [show secondMetric s hBU P R B hB i j k x=
    firstGaugeCovariant s hBU P R B hB i j k x-secondCorrection s hBU P R B hB i j k x from hx]
  simp only [sub_add_cancel]

def curvatureFour (hr : 0<r) (i j : Fin 4) : Lp (MatrixFiber rank) 4 μ :=
  (NodeSmoothOrbitCurvatureRegularity.component_memLp_four P R B hB hImage hr i j).toLp (qF i j)

theorem curvatureFour_ae (hr : 0<r) (i j : Fin 4) : curvatureFour P R B hB hImage hr i j =ᵐ[μ] qF i j :=
  MemLp.coeFn_toLp _

def firstMetricFour (hr : 0<r) (i j k : Fin 4) : Lp (MatrixFiber rank) 4 μ :=
  NodeHigherCovariantCurvatureRegularity.critical P R B hB hImage hr i j k-
    (∑ l : Fin 4,gammaMultiply s hBU 4 l k i (curvatureFour P R B hB hImage hr l j))-
    ∑ l : Fin 4,gammaMultiply s hBU 4 l k j (curvatureFour P R B hB hImage hr i l)

theorem firstMetricFour_ae (hr : 0<r) (i j k : Fin 4) :
    firstMetricFour s hBU P R B hB hImage hr i j k =ᵐ[μ] firstMetric s hBU P R B hB i j k := by
  have hC := (NodeHigherCovariantCurvatureRegularity.critical_ae P R B hB hImage hr i j k).trans
    (NodeHigherCovariantCurvatureRegularity.first_ae P R B hB i j k)
  have h1 (l : Fin 4) := (gammaMultiply_ae s hBU 4 l k i (curvatureFour P R B hB hImage hr l j)).trans
    ((curvatureFour_ae P R B hB hImage hr l j).mono (fun x hx => congrArg (fun v => christoffel (metric p) x l k i • v) hx))
  have h2 (l : Fin 4) := (gammaMultiply_ae s hBU 4 l k j (curvatureFour P R B hB hImage hr i l)).trans
    ((curvatureFour_ae P R B hB hImage hr i l).mono (fun x hx => congrArg (fun v => christoffel (metric p) x l k j • v) hx))
  filter_upwards [Lp.coeFn_sub
      (NodeHigherCovariantCurvatureRegularity.critical P R B hB hImage hr i j k-
        ∑ l : Fin 4,gammaMultiply s hBU 4 l k i (curvatureFour P R B hB hImage hr l j))
      (∑ l : Fin 4,gammaMultiply s hBU 4 l k j (curvatureFour P R B hB hImage hr i l)),
    Lp.coeFn_sub (NodeHigherCovariantCurvatureRegularity.critical P R B hB hImage hr i j k)
      (∑ l : Fin 4,gammaMultiply s hBU 4 l k i (curvatureFour P R B hB hImage hr l j)),hC,
    HilbertArrayLp.lp_sum_ae μ 4 Finset.univ (fun l : Fin 4 => gammaMultiply s hBU 4 l k i (curvatureFour P R B hB hImage hr l j)),
    HilbertArrayLp.lp_sum_ae μ 4 Finset.univ (fun l : Fin 4 => gammaMultiply s hBU 4 l k j (curvatureFour P R B hB hImage hr i l)),
    ae_all_iff.mpr h1,ae_all_iff.mpr h2,firstMetric_ae s hBU P R B hB i j k] with x hs ht hc ha hb hga hgb hmetric
  dsimp only [firstMetricFour]
  rw [hs]
  simp only [Pi.sub_apply]
  rw [ht]
  simp only [Pi.sub_apply]
  rw [hc,ha,hb,hmetric]
  rw [Finset.sum_congr rfl (fun l _ => hga l),Finset.sum_congr rfl (fun l _ => hgb l)]

def firstGradient (hr : 0<r) (i j k : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  firstGaugeCovariant s hBU P R B hB i j k-
    WeakNeumannSolver.bracketL μ P.connection.four (firstMetricFour s hBU P R B hB hImage hr i j k)

theorem firstGradient_weak (hr : 0<r) (i j k : Fin 4) : WeakGradient (ball b r)
    (firstMetric s hBU P R B hB i j k) (firstGradient s hBU P R B hB hImage hr i j k) := by
  apply SmoothWeakGradient.weakGradient_congr
    (firstMetric_hasCovariantGradient s hBU P R B hB hImage hr i j k) (EventuallyEq.refl _ _)
  filter_upwards [Lp.coeFn_sub (firstGaugeCovariant s hBU P R B hB i j k)
      (WeakNeumannSolver.bracketL μ P.connection.four (firstMetricFour s hBU P R B hB hImage hr i j k)),
    WeakNeumannSolver.bracketL_ae μ P.connection.four (firstMetricFour s hBU P R B hB hImage hr i j k),
    firstMetricFour_ae s hBU P R B hB hImage hr i j k,
    P.connection.four_ae.trans P.connection.two_ae.symm] with x hs hb hf ha
  dsimp only [firstGradient]
  rw [hs]
  simp only [Pi.sub_apply]
  rw [hb,hf,ha]

theorem norm_firstMetricFour_le (hr : 0<r) (i j k : Fin 4) :
    ‖firstMetricFour s hBU P R B hB hImage hr i j k‖≤
      ‖NodeHigherCovariantCurvatureRegularity.critical P R B hB hImage hr i j k‖+
      (∑ l : Fin 4,gammaBound (rank := rank) s hBU l k i*‖curvatureFour P R B hB hImage hr l j‖)+
      ∑ l : Fin 4,gammaBound (rank := rank) s hBU l k j*‖curvatureFour P R B hB hImage hr i l‖ := by
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply (norm_sub_le _ _).trans
    apply add_le_add_right
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => norm_gammaMultiply_le s hBU 4 l k i _))
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => norm_gammaMultiply_le s hBU 4 l k j _))

theorem norm_coordinateFour_le (hr : 0<r) (i j k : Fin 4) :
    ‖NodeHigherCovariantCurvatureRegularity.critical P R B hB hImage hr i j k‖≤
      ‖firstMetricFour s hBU P R B hB hImage hr i j k‖+
      (∑ l : Fin 4,gammaBound (rank := rank) s hBU l k i*‖curvatureFour P R B hB hImage hr l j‖)+
      ∑ l : Fin 4,gammaBound (rank := rank) s hBU l k j*‖curvatureFour P R B hB hImage hr i l‖ := by
  have he : NodeHigherCovariantCurvatureRegularity.critical P R B hB hImage hr i j k=
      (firstMetricFour s hBU P R B hB hImage hr i j k+
        ∑ l : Fin 4,gammaMultiply s hBU 4 l k i (curvatureFour P R B hB hImage hr l j))+
        ∑ l : Fin 4,gammaMultiply s hBU 4 l k j (curvatureFour P R B hB hImage hr i l) := by
    dsimp only [firstMetricFour]
    abel
  calc
    _ = ‖(firstMetricFour s hBU P R B hB hImage hr i j k+
        ∑ l : Fin 4,gammaMultiply s hBU 4 l k i (curvatureFour P R B hB hImage hr l j))+
        ∑ l : Fin 4,gammaMultiply s hBU 4 l k j (curvatureFour P R B hB hImage hr i l)‖ := congrArg norm he
    _ ≤ _ := ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
      (add_le_add
        (add_le_add_right ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => norm_gammaMultiply_le s hBU 4 l k i _))) _)
        ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => norm_gammaMultiply_le s hBU 4 l k j _))))

include hImage in
theorem firstMetricFour_source_norm_ae (hr : 0<r) (i j k : Fin 4) : ∀ᵐ x ∂μ,
    ‖firstMetricFour s hBU P R B hB hImage hr i j k x‖=‖derivativeCurvature (metric p) B x k i j‖ := by
  filter_upwards [firstMetricFour_ae s hBU P R B hB hImage hr i j k,
    firstMetric_source_ae s hBU P R B hB hImage hr i j k,
    NodeHigherCovariantCurvatureRegularity.effective_orthogonal P R] with x h4 hsource ho
  rw [h4,hsource,Gauge.norm_right_mul_orthogonal _ _ ho,Gauge.norm_left_mul_orthogonal]
  simpa only [MatrixFiber.transpose_transpose] using ho

include hImage in
theorem norm_firstMetricFour_source (hr : 0<r) (i j k : Fin 4) :
    ‖firstMetricFour s hBU P R B hB hImage hr i j k‖=
      (eLpNorm (fun x => derivativeCurvature (metric p) B x k i j) 4 μ).toReal := by
  rw [Lp.norm_def]
  have hm : AEStronglyMeasurable (fun x => derivativeCurvature (metric p) B x k i j) μ :=
    (((sourceFirst_smooth (p := p) B hB i j k).continuousOn).mono
      (fun x hx => s.patch_target (hBU hx))).aestronglyMeasurable measurableSet_ball
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) hm
    (firstMetricFour_source_norm_ae s hBU P R B hB hImage hr i j k))

include hImage in
theorem secondMetric_source_norm_ae (hr : 0<r) (i j k : Fin 4) : ∀ᵐ x ∂μ,
    ‖secondMetric s hBU P R B hB i j k x‖=‖WithLp.toLp 2 (fun n : Fin 4 => secondSource (p := p) B x i j k n)‖ := by
  filter_upwards [secondMetric_source_ae s hBU P R B hB hImage hr i j k,
    NodeHigherCovariantCurvatureRegularity.effective_orthogonal P R] with x hs ho
  rw [hs]
  exact GaugeForcing.norm_action (Q x) (Q x) (WithLp.toLp 2 (fun n : Fin 4 => secondSource (p := p) B x i j k n)) ho ho


include hB in
theorem sourceSecond_smooth (i j k n : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun x => secondSource (p := p) B x i j k n) (chartAt Domain p).target := by
  have hφ := sourceFirst_smooth (p := p) B hB i j k
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun x => derivativeCurvature (metric p) B x k i j))
      (chartAt Domain p).target := by
    intro x hx
    exact ((hφ.contDiffAt ((chartAt Domain p).open_target.mem_nhds hx)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
  have hcov : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => CoordinateCovariant.derivative B (fun y => derivativeCurvature (metric p) B y k i j) x n)
      (chartAt Domain p).target :=
    (hd.clm_apply contDiffOn_const).add (((hB n).contDiffOn.mul hφ).sub (hφ.mul (hB n).contDiffOn))
  exact ((hcov.sub (ContDiffOn.sum (fun l _ => (gamma_smooth (p := p) l n k).smul
    (sourceFirst_smooth (p := p) B hB i j l)))).sub
    (ContDiffOn.sum (fun l _ => (gamma_smooth (p := p) l n i).smul
      (sourceFirst_smooth (p := p) B hB l j k)))).sub
    (ContDiffOn.sum (fun l _ => (gamma_smooth (p := p) l n j).smul
      (sourceFirst_smooth (p := p) B hB i l k)))

include s hBU hImage in
theorem sourceSecond_memLp (hr : 0<r) (i j k : Fin 4) :
    MemLp (fun x => WithLp.toLp 2 (fun n : Fin 4 => secondSource (p := p) B x i j k n)) 2 μ := by
  have hc : ContinuousOn (fun x => WithLp.toLp 2 (fun n : Fin 4 => secondSource (p := p) B x i j k n)) (ball b r) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 => MatrixFiber rank)).comp_continuousOn
      (continuousOn_pi.mpr (fun n => ((sourceSecond_smooth (p := p) B hB i j k n).continuousOn).mono
        (fun x hx => s.patch_target (hBU hx))))
  exact (Lp.memLp (secondMetric s hBU P R B hB i j k)).congr_norm
    (hc.aestronglyMeasurable measurableSet_ball) (secondMetric_source_norm_ae s hBU P R B hB hImage hr i j k)

include hImage in
theorem norm_secondMetric_source (hr : 0<r) (i j k : Fin 4) : ‖secondMetric s hBU P R B hB i j k‖=
    (eLpNorm (fun x => WithLp.toLp 2 (fun n : Fin 4 => secondSource (p := p) B x i j k n)) 2 μ).toReal := by
  rw [Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
    (sourceSecond_memLp s hBU P R B hB hImage hr i j k).aestronglyMeasurable
    (secondMetric_source_norm_ae s hBU P R B hB hImage hr i j k))


def sourceSecondClass (hr : 0<r) (i j k : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  (sourceSecond_memLp s hBU P R B hB hImage hr i j k).toLp
    (fun x => WithLp.toLp 2 (fun n : Fin 4 => secondSource (p := p) B x i j k n))

theorem sourceSecondClass_ae (hr : 0<r) (i j k : Fin 4) : sourceSecondClass s hBU P R B hB hImage hr i j k =ᵐ[μ]
    fun x => WithLp.toLp 2 (fun n : Fin 4 => secondSource (p := p) B x i j k n) := MemLp.coeFn_toLp _

theorem norm_secondMetric (hr : 0<r) (i j k : Fin 4) : ‖secondMetric s hBU P R B hB i j k‖=
    ‖sourceSecondClass s hBU P R B hB hImage hr i j k‖ := by
  rw [norm_secondMetric_source s hBU P R B hB hImage hr i j k,Lp.norm_def,
    eLpNorm_congr_ae (sourceSecondClass_ae s hBU P R B hB hImage hr i j k)]

end
end YangMillsUniqueness.Geometry.NodeIntrinsicCurvatureDerivative
