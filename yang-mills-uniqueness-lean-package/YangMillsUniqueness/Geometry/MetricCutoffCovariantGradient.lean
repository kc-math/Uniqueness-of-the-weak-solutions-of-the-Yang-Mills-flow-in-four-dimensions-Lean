import YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffEnergyIdentity
import YangMillsUniqueness.Geometry.MetricOneFormAnnularYoung
import YangMillsUniqueness.Geometry.MetricOneFormBackgroundEstimate

/-! Actual full metric gradient conversion for the compact Kato derivative.
The fixed-parent Christoffel cost and literal cutoff differential remain. -/
namespace YangMillsUniqueness.Geometry.MetricCutoffCovariantGradient
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric MetricCurvatureNoether
open CoordinateCovariant MetricOneFormCompactGreen MetricCutoffEnergyIntegrands
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem norm_three_sq_le {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a+b+c‖^2≤3*(‖a‖^2+‖b‖^2+‖c‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg (a+b+c))
    ((norm_add_le (a+b) c).trans (add_le_add_left (norm_add_le a b) _)) 2
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖)]

theorem invert_lower {a b x y : ℝ} (ha : 0<a) (hb : 0<b) (h : (a/b)*x≤y) :
    x≤(b/a)*y := by
  have hi := mul_le_mul_of_nonneg_left h (div_nonneg hb.le ha.le)
  have he : (b/a)*(a/b)=1 := by field_simp
  rwa [←mul_assoc,he,one_mul] at hi

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) (s : IntrinsicMetricPatch.Patch p)

def gammaCoefficient (n i a : Fin 4) (x : Domain) : ℝ :=
  MetricChristoffelCurvature.christoffel (metric p) x a n i

theorem gammaCoefficient_smooth (n i a : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (gammaCoefficient p n i a) (chartAt Domain p).target :=
  NodeIntrinsicCurvatureDerivative.gamma_smooth (p := p) a n i

def gammaRow (n : Fin 4) (x : Domain) : CoefficientFiber rank →L[ℝ] CoefficientFiber rank :=
  MetricDensityPullback.act (fun i a => gammaCoefficient p n i a x)

theorem gammaRow_continuousOn (n : Fin 4) :
    ContinuousOn (gammaRow (rank := rank) p n) (chartAt Domain p).target :=
  MetricCoulombFlux.continuous_matrixAction.comp_continuousOn
    (continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (fun a =>
      (gammaCoefficient_smooth p n a i).continuousOn)))

def gammaBound (n : Fin 4) : ℝ := CompactChartOperator.bound s.window (gammaRow (rank := rank) p n)
def gammaSquare : ℝ := ∑ n : Fin 4,(gammaBound (rank := rank) p s n)^2

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem gammaSquare_nonneg : 0≤gammaSquare (rank := rank) p s :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem gammaRow_norm_le {x : Domain} (hx : x∈s.K) (n : Fin 4) (X : CoefficientFiber rank) :
    ‖gammaRow p n x X‖≤gammaBound (rank := rank) p s n*‖X‖ :=
  ((gammaRow p n x).le_opNorm X).trans (mul_le_mul_of_nonneg_right
    (CompactChartOperator.norm_le_bound s.window (gammaRow p n) (gammaRow_continuousOn p n) hx)
    (norm_nonneg X))

theorem gamma_rows_sq_le {x : Domain} (hx : x∈s.K) (X : CoefficientFiber rank) :
    (∑ n : Fin 4,‖gammaRow p n x X‖^2)≤gammaSquare (rank := rank) p s*‖X‖^2 := by
  rw [gammaSquare,Finset.sum_mul]
  exact Finset.sum_le_sum (fun n _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (gammaRow_norm_le p s hx n X) 2).trans_eq (mul_pow _ _ _))

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem gammaRow_apply (n : Fin 4) (x : Domain) (X : CoefficientFiber rank) (i : Fin 4) :
    gammaRow p n x X i=∑ a : Fin 4,MetricChristoffelCurvature.christoffel (metric p) x a n i • X a :=
  MetricDensityPullback.act_apply _ _ _

def twoFactor : ℝ := s.traceBound^2/s.densityLower
def oneFactor : ℝ := s.traceBound/s.densityLower

theorem twoFactor_nonneg : 0≤twoFactor p s := div_nonneg (sq_nonneg _) s.densityLower_pos.le
theorem oneFactor_nonneg : 0≤oneFactor p s := div_nonneg s.traceBound_pos.le s.densityLower_pos.le

theorem tensor_norm_sq_le {x : Domain} (hx : x∈s.K) (Q : TensorFiber rank) :
    ‖Q‖^2≤twoFactor p s*(RiemannianChartVolume.density p x*
      ManifoldIntrinsicEnergy.tensorNormSq p x (fun n i => Q n i)) :=
  invert_lower s.densityLower_pos (sq_pos_of_pos s.traceBound_pos) (s.tensor_pointwise_bounds hx Q).1

theorem one_norm_sq_le {x : Domain} (hx : x∈s.K) (P : CoefficientFiber rank) :
    ‖P‖^2≤oneFactor p s*(RiemannianChartVolume.density p x*
      ManifoldIntrinsicEnergy.oneNormSq p x (fun i => P i)) :=
  invert_lower s.densityLower_pos s.traceBound_pos (s.one_pointwise_bounds hx P).1

/-- Coordinate gauge derivative of the literal cutoff field, with no metric
connection removed or gauge size bound assumed. -/
def rowSquare (A : MatrixConnection rank) (φ : Domain → ℝ) (P : MatrixConnection rank) (x : Domain) : ℝ :=
  ∑ n : Fin 4,∑ i : Fin 4,‖derivative A (fun y => φ y • P y i) x n‖^2

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem rowSquare_nonneg (A : MatrixConnection rank) (φ : Domain → ℝ) (P : MatrixConnection rank) (x : Domain) :
    0≤rowSquare A φ P x := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem derivative_cutoff_split (A : MatrixConnection rank) (φ : Domain → ℝ) (P : MatrixConnection rank)
    {x : Domain} (hφ : DifferentiableAt ℝ φ x)
    (hP : ∀ i,DifferentiableAt ℝ (fun y => P y i) x) (n i : Fin 4) :
    derivative A (fun y => φ y • P y i) x n=
      φ x • oneDerivative (metric p) A P x n i+testDerivative φ x n • P x i+
        gammaRow p n x (WithLp.toLp 2 (fun a => φ x • P x a)) i := by
  have h := oneDerivative_smul (metric p) A φ P hφ hP n i
  change derivative A (fun y => φ y • P y i) x n-
    (∑ a : Fin 4,MetricChristoffelCurvature.christoffel (metric p) x a n i • (φ x • P x a))=
      testDerivative φ x n • P x i+φ x • oneDerivative (metric p) A P x n i at h
  rw [gammaRow_apply]
  simp only [PiLp.toLp_apply]
  rw [sub_eq_iff_eq_add.mp h]
  abel

theorem sum_cutoff_sq (φ : Domain → ℝ) (P : MatrixConnection rank) (x : Domain) :
    (∑ n : Fin 4,∑ i : Fin 4,‖testDerivative φ x n • P x i‖^2)=
      MetricOneFormAnnularYoung.coordinateError φ P x := by
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,MetricOneFormAnnularYoung.coordinateError,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem main_sum_le {x : Domain} (hx : x∈s.K) (A : MatrixConnection rank)
    (φ : Domain → ℝ) (P : MatrixConnection rank) :
    (∑ n : Fin 4,∑ i : Fin 4,‖φ x • oneDerivative (metric p) A P x n i‖^2)≤
      twoFactor p s*(φ x^2*gradientDensity p A P x) := by
  let Q : TensorFiber rank := WithLp.toLp 2 (fun n => WithLp.toLp 2 (fun i => oneDerivative (metric p) A P x n i))
  have h := mul_le_mul_of_nonneg_left (tensor_norm_sq_le p s hx Q) (sq_nonneg (φ x))
  rw [gradientDensity_eq_normSq p A P (s.compact_target hx)]
  rw [RiemannianChartVolume.density_eq p (s.compact_target hx)] at h
  simp only [Q,PiLp.norm_sq_eq_of_L2,PiLp.toLp_apply] at h
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,←Finset.mul_sum]
  convert h using 1
  ring

theorem gamma_sum_le {x : Domain} (hx : x∈s.K) (φ : Domain → ℝ) (P : MatrixConnection rank) :
    (∑ n : Fin 4,∑ i : Fin 4,‖gammaRow p n x (WithLp.toLp 2 (fun a => φ x • P x a)) i‖^2)≤
      gammaSquare (rank := rank) p s*oneFactor p s*(φ x^2*oneDensity p P P x) := by
  let X : CoefficientFiber rank := WithLp.toLp 2 (P x)
  have hsum : (∑ n : Fin 4,∑ i : Fin 4,
      ‖gammaRow p n x (WithLp.toLp 2 (fun a => φ x • P x a)) i‖^2)=
      ∑ n : Fin 4,‖gammaRow p n x (φ x • X)‖^2 := by
    apply Finset.sum_congr rfl
    intro n _
    exact (PiLp.norm_sq_eq_of_L2 _ _).symm
  rw [hsum,oneDensity_eq_riemannian p P P (s.compact_target hx)]
  calc
    _ ≤ gammaSquare (rank := rank) p s*‖φ x • X‖^2 := gamma_rows_sq_le p s hx _
    _ = (gammaSquare (rank := rank) p s*φ x^2)*‖X‖^2 := by
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      ring
    _ ≤ (gammaSquare (rank := rank) p s*φ x^2)*(oneFactor p s*
        (RiemannianChartVolume.density p x*ManifoldIntrinsicEnergy.oneNormSq p x (fun i => X i))) :=
      mul_le_mul_of_nonneg_left (one_norm_sq_le p s hx X)
        (mul_nonneg (gammaSquare_nonneg (rank := rank) p s) (sq_nonneg _))
    _ = _ := by
      dsimp only [X,ManifoldIntrinsicEnergy.oneNormSq]
      ring

theorem rowSquare_le {x : Domain} (hx : x∈s.K) (A : MatrixConnection rank)
    (φ : Domain → ℝ) (P : MatrixConnection rank) (hφ : DifferentiableAt ℝ φ x)
    (hP : ∀ i,DifferentiableAt ℝ (fun y => P y i) x) :
    rowSquare A φ P x≤3*(twoFactor p s*(φ x^2*gradientDensity p A P x)+
      MetricOneFormAnnularYoung.coordinateError φ P x+
      gammaSquare (rank := rank) p s*oneFactor p s*(φ x^2*oneDensity p P P x)) := by
  calc
    _ ≤ ∑ n : Fin 4,∑ i : Fin 4,3*(‖φ x • oneDerivative (metric p) A P x n i‖^2+
        ‖testDerivative φ x n • P x i‖^2+
        ‖gammaRow p n x (WithLp.toLp 2 (fun a => φ x • P x a)) i‖^2) := by
      apply Finset.sum_le_sum
      intro n _
      apply Finset.sum_le_sum
      intro i _
      rw [derivative_cutoff_split p A φ P hφ hP]
      exact norm_three_sq_le _ _ _
    _ = 3*((∑ n : Fin 4,∑ i : Fin 4,‖φ x • oneDerivative (metric p) A P x n i‖^2)+
        (∑ n : Fin 4,∑ i : Fin 4,‖testDerivative φ x n • P x i‖^2)+
        (∑ n : Fin 4,∑ i : Fin 4,‖gammaRow p n x (WithLp.toLp 2 (fun a => φ x • P x a)) i‖^2)) := by
      simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]
    _ ≤ _ := by
      rw [sum_cutoff_sq]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add_left (main_sum_le p s hx A φ P) _) (gamma_sum_le p s hx φ P)) (by norm_num)

theorem rowSquare_zero_off (A : MatrixConnection rank) (φ : Domain → ℝ) (P : MatrixConnection rank)
    {x : Domain} (hx : x∉tsupport φ) : rowSquare A φ P x=0 := by
  have hz : φ x=0 := image_eq_zero_of_notMem_tsupport hx
  have hd (i : Fin 4) : fderiv ℝ (fun y => φ y • P y i) x=0 :=
    fderiv_of_notMem_tsupport ℝ (fun h => hx (tsupport_smul_subset_left φ (fun y => P y i) h))
  simp only [rowSquare,derivative,hd,zero_apply,hz,zero_smul,Ring.lie_def,mul_zero,zero_mul,sub_self,
    add_zero,norm_zero,zero_pow (by norm_num : 2≠0),Finset.sum_const_zero]

theorem rowSquare_smooth_compact {U : Set Domain} (hU : IsOpen U)
    (A P : MatrixConnection rank)
    (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U)
    (hP : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => P y i) U)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφs : HasCompactSupport φ) (hφU : tsupport φ⊆U) :
    ContDiff ℝ (⊤ : ℕ∞) (rowSquare A φ P)∧HasCompactSupport (rowSquare A φ P) := by
  apply smooth_compact_of_local_zero hU hφs hφU
  · apply ContDiffOn.sum
    intro n _
    apply ContDiffOn.sum
    intro i _ x hx
    have hq := MetricCurvatureNoether.covariant_smoothAt A
      (fun a => (hA a).contDiffAt (hU.mem_nhds hx)) (fun y => φ y • P y i)
      (hφ.contDiffAt.smul ((hP i).contDiffAt (hU.mem_nhds hx))) n
    exact (hq.norm_sq ℝ).contDiffWithinAt
  · exact fun x hx => rowSquare_zero_off A φ P hx

theorem rowSquare_integrable {U : Set Domain} (hU : IsOpen U)
    (A P : MatrixConnection rank)
    (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U)
    (hP : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => P y i) U)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφs : HasCompactSupport φ) (hφU : tsupport φ⊆U) :
    Integrable (rowSquare A φ P) volume := by
  obtain ⟨hf,hs⟩ := rowSquare_smooth_compact hU A P hA hP φ hφ hφs hφU
  exact hf.continuous.integrable_of_hasCompactSupport hs

theorem rowSquare_le_global {U : Set Domain} (hU : IsOpen U) (hUS : U⊆s.K)
    (A P : MatrixConnection rank) (hP : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => P y i) U)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφU : tsupport φ⊆U) (x : Domain) :
    rowSquare A φ P x≤3*(twoFactor p s*(φ x^2*gradientDensity p A P x)+
      MetricOneFormAnnularYoung.coordinateError φ P x+
      gammaSquare (rank := rank) p s*oneFactor p s*(φ x^2*oneDensity p P P x)) := by
  by_cases hx : x∈U
  · exact rowSquare_le p s (hUS hx) A φ P (hφ.differentiable (by simp) x)
      (fun i => ((hP i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
  · have hn : x∉tsupport φ := fun h => hx (hφU h)
    have hz : φ x=0 := image_eq_zero_of_notMem_tsupport hn
    have hd (n : Fin 4) : testDerivative φ x n=0 := by
      rw [testDerivative,fderiv_of_notMem_tsupport ℝ hn]
      rfl
    simp only [rowSquare_zero_off A φ P hn,hz,zero_pow (by norm_num : 2≠0),zero_mul,mul_zero,
      MetricOneFormAnnularYoung.coordinateError,hd,Finset.sum_const_zero,add_zero,le_refl]

theorem integral_scaled_three (f g h : Domain → ℝ) (hf : Integrable f volume)
    (hg : Integrable g volume) (hh : Integrable h volume) (a b c : ℝ) :
    (∫ x,c*(a*f x+g x+b*h x))=c*(a*(∫ x,f x)+(∫ x,g x)+b*(∫ x,h x)) := by
  rw [integral_const_mul]
  congr 1
  calc
    _ = (∫ x,a*f x+g x)+(∫ x,b*h x) := integral_add ((hf.const_mul a).add hg) (hh.const_mul b)
    _ = _ := by rw [integral_add (hf.const_mul a) hg,integral_const_mul,integral_const_mul]

/-- The actual coordinate gauge derivative in Kato is controlled by the
same full intrinsic gradient, literal annular forcing and actual metric energy.
Every constant is selected on the fixed parent compact K. -/
theorem integral_rowSquare_le {U : Set Domain} (hU : IsOpen U) (hUS : U⊆s.K)
    (A P : MatrixConnection rank)
    (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U)
    (hP : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => P y i) U)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφs : HasCompactSupport φ) (hφU : tsupport φ⊆U) :
    (∫ x,rowSquare A φ P x)≤3*(twoFactor p s*(∫ x,φ x^2*gradientDensity p A P x)+
      (∫ x,MetricOneFormAnnularYoung.coordinateError φ P x)+
      gammaSquare (rank := rank) p s*oneFactor p s*(∫ x,φ x^2*oneDensity p P P x)) := by
  have hTarget : U⊆(chartAt Domain p).target := hUS.trans s.compact_target
  have hiD := cutoff_gradient_integrable p hU hTarget A P hA hP φ hφ hφs hφU
  have hiF := MetricOneFormAnnularYoung.coordinateError_integrable hU φ hφ P hP hφs hφU
  have hiE := cutoff_pair_integrable p hU hTarget P P hP hP φ hφ hφs hφU
  have hiR := rowSquare_integrable hU A P hA hP φ hφ hφs hφU
  have hi := (((hiD.const_mul (twoFactor p s)).add hiF).add
    (hiE.const_mul (gammaSquare (rank := rank) p s*oneFactor p s))).const_mul 3
  calc
    _ ≤ ∫ x,3*(twoFactor p s*(φ x^2*gradientDensity p A P x)+
        MetricOneFormAnnularYoung.coordinateError φ P x+
        gammaSquare (rank := rank) p s*oneFactor p s*(φ x^2*oneDensity p P P x)) :=
      integral_mono hiR hi (rowSquare_le_global p s hU hUS A P hP φ hφ hφU)
    _ = _ := integral_scaled_three _ _ _ hiD hiF hiE _ _ _

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem constants_subdomain_eq {W : Set Domain} (hW : IsOpen W) (hWU : W⊆s.U) :
    gammaSquare (rank := rank) p (MetricPatchSubdomain.patch s hW hWU)=gammaSquare (rank := rank) p s ∧
    twoFactor p (MetricPatchSubdomain.patch s hW hWU)=twoFactor p s ∧
    oneFactor p (MetricPatchSubdomain.patch s hW hWU)=oneFactor p s := ⟨rfl,rfl,rfl⟩

/-- No extension of the source or its derivative is assumed outside W. -/
theorem integral_rowSquare_restrict {W : Set Domain} (A : MatrixConnection rank)
    (φ : Domain → ℝ) (P : MatrixConnection rank) (hφW : tsupport φ⊆W) :
    (∫ x,rowSquare A φ P x ∂domainMeasure W)=∫ x,rowSquare A φ P x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _x hx => rowSquare_zero_off A φ P (fun h => hx (hφW h)))

end
end YangMillsUniqueness.Geometry.MetricCutoffCovariantGradient
