import YangMillsUniqueness.Geometry.SupportedIntrinsicCurvatureKato
import YangMillsUniqueness.Geometry.NodeIntrinsicCriticalSobolev
import YangMillsUniqueness.Geometry.MetricIntrinsicCurvatureKatoEstimate

/-! The SAME curvature GN L4 rows are controlled by the genuine compact
intrinsic first derivative and an outer curvature cutoff. Both curvature
Christoffel actions and the actual inner cutoff differential remain. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureGNSRowEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open MetricCurvatureNoether MetricChristoffelCurvature SupportedThreeCutoffKato
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤4) := ⟨by norm_num⟩
private theorem triple_norm_le {V : Type*} [NormedAddCommGroup V]
    (R Q : PiLp 2 (fun _ : Fin 4 => PiLp 2 (fun _ : Fin 4 => PiLp 2 (fun _ : Fin 4 => V))))
    (c : ℝ) (hc : 0≤c) (h : ∀ n i j,‖R n i j-Q n i j‖≤c) : ‖R-Q‖≤8*c := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hc)).mp
  simp only [PiLp.norm_sq_eq_of_L2,PiLp.sub_apply]
  calc
    _ ≤ ∑ n : Fin 4,∑ i : Fin 4,∑ j : Fin 4,c^2 :=
      Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
        (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h n i j) 2)))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring

private theorem norm_square_transfer {V : Type*} [NormedAddCommGroup V]
    (R Q : V) (e d g : ℝ) (he : ‖R-Q‖≤8*(d+8*g)*e) :
    ‖R‖^2≤2*‖Q‖^2+(256*d^2+16384*g^2)*e^2 := by
  have ht : ‖R‖≤‖Q‖+‖R-Q‖ := by
    calc
      _ = ‖Q+(R-Q)‖ := congrArg norm (by abel : R=Q+(R-Q))
      _ ≤ _ := norm_add_le _ _
  have hs : ‖R‖^2≤2*‖Q‖^2+2*‖R-Q‖^2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2,sq_nonneg (‖Q‖-‖R-Q‖)]
  have hc : 2*(8*(d+8*g))^2≤256*d^2+16384*g^2 := by nlinarith [sq_nonneg (d-8*g)]
  calc
    _ ≤ _ := hs
    _ ≤ 2*‖Q‖^2+2*(8*(d+8*g)*e)^2 := by linarith [pow_le_pow_left₀ (norm_nonneg _) he 2]
    _ = 2*‖Q‖^2+(2*(8*(d+8*g))^2)*e^2 := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hc (sq_nonneg e)) _

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) (s : IntrinsicMetricPatch.Patch p)

def differentialBound (ψ : Domain → ℝ) : ℝ := ∑ n : Fin 4,
  CompactScalarGradient.bound (V := MatrixFiber rank) s.window (fun x => testDerivative ψ x n)

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem differentialBound_nonneg (ψ : Domain → ℝ) : 0≤differentialBound (rank := rank) p s ψ :=
  Finset.sum_nonneg (fun _n _ => CompactScalarGradient.bound_nonneg _ _)

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem differential_action_le (ψ : Domain → ℝ) (hψ : ContDiff ℝ 1 ψ)
    {x : Domain} (hx : x∈s.K) (F : TensorFiber rank) (n i j : Fin 4) :
    ‖testDerivative ψ x n • F i j‖≤differentialBound (rank := rank) p s ψ*‖F‖ := by
  let L := CompactScalarGradient.scalarField (V := MatrixFiber rank) (fun y => testDerivative ψ y n)
  have hd : Continuous (fun y => testDerivative ψ y n) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : ContinuousOn L s.window.chart.source :=
    CompactScalarGradient.scalarField_continuousOn s.window hd.continuousOn
  have h := (L x).le_opNorm (F i j)
  change ‖testDerivative ψ x n • F i j‖≤_ at h
  have hb := CompactChartOperator.norm_le_bound s.window L hc hx
  have hsum : CompactScalarGradient.bound (V := MatrixFiber rank) s.window (fun y => testDerivative ψ y n)≤
      differentialBound (rank := rank) p s ψ :=
    Finset.single_le_sum (f := fun k : Fin 4 => CompactScalarGradient.bound (V := MatrixFiber rank) s.window (fun y => testDerivative ψ y k))
      (fun k _ => CompactScalarGradient.bound_nonneg (V := MatrixFiber rank) s.window _) (Finset.mem_univ n)
  exact (h.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))).trans
    (mul_le_mul hsum ((PiLp.norm_apply_le (F i) j).trans (PiLp.norm_apply_le F i))
      (norm_nonneg _) (differentialBound_nonneg p s ψ))

def correction (F : TensorFiber rank) (x : Domain) (n i j : Fin 4) : MatrixFiber rank :=
  (∑ l : Fin 4,christoffel (metric p) x l n i • F l j)+
    ∑ l : Fin 4,christoffel (metric p) x l n j • F i l

theorem gamma_action_le {x : Domain} (hx : x∈s.K) (F : TensorFiber rank) (l n a i j : Fin 4) :
    ‖christoffel (metric p) x l n a • F i j‖≤NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s*‖F‖ := by
  let L := CompactScalarGradient.scalarField (V := MatrixFiber rank) (fun y => christoffel (metric p) y l n a)
  have hc : ContinuousOn L s.window.chart.source := CompactScalarGradient.scalarField_continuousOn s.window
    (NodeIntrinsicCurvatureDerivative.gamma_smooth (p := p) l n a).continuousOn
  have h := (L x).le_opNorm (F i j)
  change ‖christoffel (metric p) x l n a • F i j‖≤_ at h
  exact (h.trans (mul_le_mul_of_nonneg_right (CompactChartOperator.norm_le_bound s.window L hc hx) (norm_nonneg _))).trans
    (mul_le_mul (NodeIntrinsicCriticalSobolev.parentGamma_le_total (rank := rank) s l n a)
      ((PiLp.norm_apply_le (F i) j).trans (PiLp.norm_apply_le F i)) (norm_nonneg _)
      (NodeIntrinsicCriticalSobolev.gammaTotal_nonneg s))

theorem correction_le {x : Domain} (hx : x∈s.K) (F : TensorFiber rank) (n i j : Fin 4) :
    ‖correction p F x n i j‖≤8*NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s*‖F‖ := by
  apply ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))).trans
  calc
    _ ≤ (∑ l : Fin 4,NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s*‖F‖)+
        ∑ l : Fin 4,NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s*‖F‖ :=
      add_le_add (Finset.sum_le_sum (fun l _ => gamma_action_le p s hx F l n i l j))
        (Finset.sum_le_sum (fun l _ => gamma_action_le p s hx F l n j i l))
    _ = _ := by simp;ring

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem derivative_cutoff_curvature (A : MatrixConnection rank) (ψ : Domain → ℝ) {x : Domain}
    (hψ : DifferentiableAt ℝ ψ x)
    (n i j : Fin 4) (hF : DifferentiableAt ℝ (fun y => CoordinateCurvature.curvature A y i j) x) :
    CoordinateCovariant.derivative A (fun y => ψ y • CoordinateCurvature.curvature A y i j) x n=
      ψ x • derivativeCurvature (metric p) A x n i j+
        testDerivative ψ x n • CoordinateCurvature.curvature A x i j+
        ψ x • correction p (SmoothConnectionGauge.curvatureField A x) x n i j := by
  rw [NodeIntrinsicCurvatureDerivative.covDerivative_smul A _ _ x hψ hF]
  simp only [derivativeCurvature,correction,SmoothConnectionGauge.curvatureField,PiLp.toLp_apply,smul_sub,smul_add]
  abel

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem curvature_smoothOn (A : MatrixConnection rank)
    (hA : ∀ n,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x n) s.U) :
    ContDiffOn ℝ 1 (SmoothConnectionGauge.curvatureField A) s.U := by
  intro x hx
  have hij (i j : Fin 4) : ContDiffAt ℝ 1 (fun y => CoordinateCurvature.curvature A y i j) x :=
    (curvature_smoothAt A (fun n => (hA n).contDiffAt (s.open_patch.mem_nhds hx)) i j).of_le (by simp)
  have hi (i : Fin 4) : ContDiffAt ℝ 1 (fun y => WithLp.toLp 2 (fun j : Fin 4 => CoordinateCurvature.curvature A y i j)) x :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => MatrixFiber rank)).symm.contDiff.contDiffAt.comp x
      ((contDiffAt_pi (F' := fun _ : Fin 4 => MatrixFiber rank)
        (Φ := fun y : Domain => fun j : Fin 4 => CoordinateCurvature.curvature A y i j)).mpr (hij i))
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => CoefficientFiber rank)).symm.contDiff.contDiffAt.comp x
    ((contDiffAt_pi (F' := fun _ : Fin 4 => CoefficientFiber rank)
      (Φ := fun y : Domain => fun i : Fin 4 => WithLp.toLp 2 (fun j : Fin 4 => CoordinateCurvature.curvature A y i j))).mpr hi)).contDiffWithinAt

variable (A : MatrixConnection rank) (hA : ∀ n,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x n) s.U)
  (ψ : Domain → ℝ) (hψ : ContDiff ℝ 1 ψ) (hcψ : HasCompactSupport ψ) (hψU : tsupport ψ⊆s.U)
  (η : Domain → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η) (hηU : tsupport η⊆s.U)

def gnsRows (W : Set Domain) : Lp (TripleFiber rank) 4 (domainMeasure W) :=
  SupportedCurvatureCutoffGNS.rowsFour s.open_patch A (fun n => (hA n).continuousOn)
    ψ hψ hcψ hψU (SmoothConnectionGauge.curvatureField A) (curvature_smoothOn p s A hA) W

def intrinsicFour (W : Set Domain) : Lp (TripleFiber rank) 4 (domainMeasure W) :=
  SupportedIntrinsicCurvatureKato.cutoffFour p A s.open_patch s.patch_target hA ψ hψ hcψ hψU W

def outerFour (W : Set Domain) : Lp (TensorFiber rank) 4 (domainMeasure W) :=
  SupportedCurvatureCutoffGNS.cutoffFour s.open_patch η hη hcη hηU
    (SmoothConnectionGauge.curvatureField A) (curvature_smoothOn p s A hA) W

include hA hψ hψU in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem raw_row_components {x : Domain} (hx : x∈s.U) (n i j : Fin 4) :
    SupportedCurvatureCutoffGNS.tensorRows A
      (SupportedCurvatureCutoffGNS.field ψ (SmoothConnectionGauge.curvatureField A)) x n i j=
      ψ x • SupportedIntrinsicCurvatureKato.firstField p A x n i j+
        testDerivative ψ x n • CoordinateCurvature.curvature A x i j+
        ψ x • correction p (SmoothConnectionGauge.curvatureField A x) x n i j := by
  rw [SupportedCurvatureCutoffGNS.tensorRows_apply A _
    (SupportedCurvatureCutoffGNS.field_smooth s.open_patch ψ hψ hψU _ (curvature_smoothOn p s A hA))]
  exact derivative_cutoff_curvature p A ψ (hψ.differentiable (by simp) x) n i j
    ((curvature_smoothAt A (fun a => (hA a).contDiffAt (s.open_patch.mem_nhds hx)) i j).differentiableAt (by simp))

include hA hψ hψU in
theorem component_error_le {x : Domain} (hx : x∈s.U) (hψb : abs (ψ x)≤1)
    (hplateau : ∀ y∈tsupport ψ,η y=1) (n i j : Fin 4) :
    ‖SupportedCurvatureCutoffGNS.tensorRows A
      (SupportedCurvatureCutoffGNS.field ψ (SmoothConnectionGauge.curvatureField A)) x n i j-
      (ψ x • SupportedIntrinsicCurvatureKato.firstField p A x) n i j‖≤
      (differentialBound (rank := rank) p s ψ+8*NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)*
        ‖η x • SmoothConnectionGauge.curvatureField A x‖ := by
  by_cases hs : x∈tsupport ψ
  · rw [hplateau x hs,one_smul,PiLp.smul_apply,PiLp.smul_apply,PiLp.smul_apply,
      raw_row_components p s A hA ψ hψ hψU hx n i j]
    have he (a b c : MatrixFiber rank) : a+b+c-a=b+c := by abel
    rw [he]
    apply (norm_add_le _ _).trans
    have hg := correction_le p s (s.patch_compact hx) (SmoothConnectionGauge.curvatureField A x) n i j
    have hp : ‖ψ x • correction p (SmoothConnectionGauge.curvatureField A x) x n i j‖≤
        8*NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s*‖SmoothConnectionGauge.curvatureField A x‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hψb (norm_nonneg _)).trans ((one_mul _).le.trans hg)
    exact (add_le_add (differential_action_le p s ψ hψ (s.patch_compact hx)
      (SmoothConnectionGauge.curvatureField A x) n i j) hp).trans_eq (by ring)
  · have hz : ψ x=0 := image_eq_zero_of_notMem_tsupport hs
    have hn : x∉tsupport (SupportedCurvatureCutoffGNS.field ψ (SmoothConnectionGauge.curvatureField A)) :=
      fun h => hs (SupportedCurvatureCutoffGNS.field_support ψ _ h)
    have hr := CovariantSquaredNormGNS.rows_zero_off
      (SupportedCurvatureCutoffGNS.field ψ (SmoothConnectionGauge.curvatureField A))
      (fun y a => SupportedCurvatureCutoffGNS.tensorActionBilin (A y a)) hn
    change SupportedCurvatureCutoffGNS.tensorRows A _ x=0 at hr
    rw [hr,hz,zero_smul,PiLp.zero_apply,PiLp.zero_apply,PiLp.zero_apply,sub_self,norm_zero]
    exact mul_nonneg (add_nonneg (differentialBound_nonneg p s ψ)
      (mul_nonneg (by norm_num) (NodeIntrinsicCriticalSobolev.gammaTotal_nonneg s))) (norm_nonneg _)

include hA hψ hψU in
theorem pointwise_error_le {x : Domain} (hx : x∈s.U) (hψb : abs (ψ x)≤1)
    (hplateau : ∀ y∈tsupport ψ,η y=1) :
    ‖SupportedCurvatureCutoffGNS.tensorRows A
      (SupportedCurvatureCutoffGNS.field ψ (SmoothConnectionGauge.curvatureField A)) x-
      ψ x • SupportedIntrinsicCurvatureKato.firstField p A x‖≤
      (8*(differentialBound (rank := rank) p s ψ+8*NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s))*
        ‖η x • SmoothConnectionGauge.curvatureField A x‖ := by
  have hd := differentialBound_nonneg (rank := rank) p s ψ
  have hg := NodeIntrinsicCriticalSobolev.gammaTotal_nonneg (rank := rank) s
  have h := triple_norm_le
    (SupportedCurvatureCutoffGNS.tensorRows A (SupportedCurvatureCutoffGNS.field ψ (SmoothConnectionGauge.curvatureField A)) x)
    (ψ x • SupportedIntrinsicCurvatureKato.firstField p A x)
    ((differentialBound (rank := rank) p s ψ+8*NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)*‖η x • SmoothConnectionGauge.curvatureField A x‖)
    (mul_nonneg (add_nonneg hd (mul_nonneg (by norm_num) hg)) (norm_nonneg _))
    (fun n i j => component_error_le p s A hA ψ hψ hψU η hx hψb hplateau n i j)
  exact h.trans_eq (by ring)

include hA hψ hcψ hψU hη hcη hηU in
theorem norm_row_error_le {W : Set Domain} (hW : MeasurableSet W) (hWU : W⊆s.U)
    (hψb : ∀ x∈W,abs (ψ x)≤1) (hplateau : ∀ x∈tsupport ψ,η x=1) :
    ‖gnsRows p s A hA ψ hψ hcψ hψU W-intrinsicFour p s A hA ψ hψ hcψ hψU W‖≤
      (8*(differentialBound (rank := rank) p s ψ+8*NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s))*
        ‖outerFour p s A hA η hη hcη hηU W‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (gnsRows p s A hA ψ hψ hcψ hψU W) (intrinsicFour p s A hA ψ hψ hcψ hψU W),
    SupportedCurvatureCutoffGNS.rowsFour_ae s.open_patch A (fun n => (hA n).continuousOn)
      ψ hψ hcψ hψU _ (curvature_smoothOn p s A hA) W,
    SupportedIntrinsicCurvatureKato.cutoffFour_ae p A s.open_patch s.patch_target hA ψ hψ hcψ hψU W,
    SupportedCurvatureCutoffGNS.cutoffFour_ae s.open_patch η hη hcη hηU _ (curvature_smoothOn p s A hA) W,
    ae_restrict_mem hW] with x hs hr hm he hx
  change gnsRows p s A hA ψ hψ hcψ hψU W x=_ at hr
  change intrinsicFour p s A hA ψ hψ hcψ hψU W x=_ at hm
  change outerFour p s A hA η hη hcη hηU W x=η x • SmoothConnectionGauge.curvatureField A x at he
  rw [hs,Pi.sub_apply,hr,hm,he]
  exact pointwise_error_le p s A hA ψ hψ hψU η (hWU hx) (hψb x hx) hplateau

include hA hψ hcψ hψU hη hcη hηU in
theorem norm_rows_sq_le {W : Set Domain} (hW : MeasurableSet W) (hWU : W⊆s.U)
    (hψb : ∀ x∈W,abs (ψ x)≤1) (hplateau : ∀ x∈tsupport ψ,η x=1) :
    ‖gnsRows p s A hA ψ hψ hcψ hψU W‖^2≤
      2*‖intrinsicFour p s A hA ψ hψ hcψ hψU W‖^2+
        (256*(differentialBound (rank := rank) p s ψ)^2+
          16384*(NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2)*
            ‖outerFour p s A hA η hη hcη hηU W‖^2 := by
  exact norm_square_transfer (gnsRows p s A hA ψ hψ hcψ hψU W) (intrinsicFour p s A hA ψ hψ hcψ hψU W)
    ‖outerFour p s A hA η hη hcη hηU W‖ (differentialBound (rank := rank) p s ψ)
    (NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)
    (norm_row_error_le p s A hA ψ hψ hcψ hψU η hη hcη hηU hW hWU hψb hplateau)

def curvatureFour (W : Set Domain) : Lp (TensorFiber rank) 4 (domainMeasure W) :=
  SupportedCurvatureCutoffGNS.cutoffFour s.open_patch ψ hψ hcψ hψU
    (SmoothConnectionGauge.curvatureField A) (curvature_smoothOn p s A hA) W

def hessianCost : ℝ :=
  3*MetricIntrinsicCurvatureKatoEstimate.secondFactor p s*
    (∫ x,ψ x^2*MetricCurvatureSecondNormComparison.secondDensity p A x ∂domainMeasure s.U)+
  3*(∫ x,MetricCurvatureSecondNormComparison.coordinateError p ψ A x ∂domainMeasure s.U)+
  3*MetricIntrinsicCurvatureKatoEstimate.lowerFactor (rank := rank) p s*
    (∫ x,ψ x^2*MetricCurvatureSecondNormComparison.firstDensity p A x ∂domainMeasure s.U)

include hA hψ hcψ hψU hη hcη hηU in
theorem quartic_hessian_le (G : ClosedMatrixGroup rank) (hLie : ∀ x∈s.U,∀ n,A x n∈G.lie)
    (hψSmooth : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψb : ∀ x∈s.U,abs (ψ x)≤1)
    (hplateau : ∀ x∈tsupport ψ,η x=1)
    (Fq : Lp (TensorFiber rank) 2 (domainMeasure s.U))
    (hFq : Fq =ᵐ[domainMeasure s.U] SmoothConnectionGauge.curvatureField A) :
    ‖curvatureFour p s A hA ψ hψ hcψ hψU s.U‖^4≤
      (CovariantSquaredNormGNS.interpolationConstant : ℝ)^2*‖Fq‖^2*
        (2*(CovariantKatoSobolev.scalarConstant : ℝ)^2*hessianCost p s A ψ+
          (256*(differentialBound (rank := rank) p s ψ)^2+
            16384*(NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2)*
              ‖outerFour p s A hA η hη hcη hηU s.U‖^2) := by
  have hGN : ‖curvatureFour p s A hA ψ hψ hcψ hψU s.U‖^4≤
      (CovariantSquaredNormGNS.interpolationConstant : ℝ)^2*‖Fq‖^2*
        ‖gnsRows p s A hA ψ hψ hcψ hψU s.U‖^2 :=
    SupportedCurvatureCutoffGNS.norm_cutoffFour_four_le s.open_patch A (fun n => (hA n).continuousOn)
      ψ hψ hcψ hψU _ (curvature_smoothOn p s A hA) G hLie s.U s.open_patch.measurableSet hψU hψb Fq hFq
  have hM : ‖intrinsicFour p s A hA ψ hψ hcψ hψU s.U‖^2≤
      (CovariantKatoSobolev.scalarConstant : ℝ)^2*hessianCost p s A ψ :=
    MetricIntrinsicCurvatureKatoEstimate.norm_cutoffFirstFour_sq_le p s A hA ψ hψSmooth hcψ hψU G hLie
  have hR := (norm_rows_sq_le p s A hA ψ hψ hcψ hψU η hη hcη hηU s.open_patch.measurableSet (Subset.rfl) hψb hplateau).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ)≤2)) _)
  have hR' : ‖gnsRows p s A hA ψ hψ hcψ hψU s.U‖^2≤
      2*(CovariantKatoSobolev.scalarConstant : ℝ)^2*hessianCost p s A ψ+
        (256*(differentialBound (rank := rank) p s ψ)^2+
          16384*(NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2)*
            ‖outerFour p s A hA η hη hcη hηU s.U‖^2 := by
    simpa only [mul_assoc] using hR
  exact hGN.trans (mul_le_mul_of_nonneg_left hR' (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem differentialBound_subpatch {W : Set Domain} (hW : IsOpen W) (hWU : W⊆s.U) :
    differentialBound (rank := rank) p (MetricPatchSubdomain.patch s hW hWU) ψ=
      differentialBound (rank := rank) p s ψ := rfl

end
end YangMillsUniqueness.Geometry.MetricCurvatureGNSRowEstimate
