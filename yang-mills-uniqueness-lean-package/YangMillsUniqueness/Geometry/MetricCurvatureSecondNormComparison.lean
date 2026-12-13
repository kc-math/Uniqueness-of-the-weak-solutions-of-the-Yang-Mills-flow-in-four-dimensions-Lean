import YangMillsUniqueness.Geometry.MetricCurvatureDerivativeHodgeData
import YangMillsUniqueness.Geometry.NodeIntrinsicCriticalSobolev
import YangMillsUniqueness.Geometry.MetricCutoffCovariantGradient
import YangMillsUniqueness.Geometry.IntrinsicFourTensorEnergy

/-! Fixed-parent comparison of the full intrinsic second curvature tensor
with the componentwise one-form gradient. Both extra curvature-slot
Christoffel actions and the literal compact cutoff differential remain. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureSecondNormComparison
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open MetricCurvatureDerivativeHodgeData MetricCurvatureNoether MetricChristoffelCurvature
open MetricOneFormWeitzenbock MetricOneFormCompactGreen IntrinsicThreeTensorChartTransport IntrinsicThreeTensorEnergyTransport IntrinsicFourTensorEnergy
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
private theorem integral_three_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F H E L : Ω → ℝ) (a b c : ℝ) (hF : Integrable F μ) (hH : Integrable H μ)
    (hE : Integrable E μ) (hL : Integrable L μ)
    (hle : ∀ᵐ x ∂μ,F x≤a*H x+b*E x+c*L x) :
    (∫ x,F x ∂μ)≤a*(∫ x,H x ∂μ)+b*(∫ x,E x ∂μ)+c*(∫ x,L x ∂μ) := by
  have ha := hH.const_mul a
  have hb := hE.const_mul b
  have hc := hL.const_mul c
  calc
    _ ≤ ∫ x,a*H x+b*E x+c*L x ∂μ := integral_mono_ae hF ((ha.add hb).add hc) hle
    _ = _ := by
      have h1 : (∫ x,a*H x+b*E x+c*L x ∂μ)=(∫ x,a*H x+b*E x ∂μ)+(∫ x,c*L x ∂μ) := by
        simpa only [Pi.add_apply] using integral_add (ha.add hb) hc
      have h2 : (∫ x,a*H x+b*E x ∂μ)=(∫ x,a*H x ∂μ)+(∫ x,b*E x ∂μ) := integral_add ha hb
      rw [h1,h2,integral_const_mul,integral_const_mul,integral_const_mul]

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) (s : IntrinsicMetricPatch.Patch p)

def firstArray (A : MatrixConnection rank) (x : Domain) : ThreeFiber (MatrixFiber rank) :=
  WithLp.toLp 2 (fun n : Fin 4 => WithLp.toLp 2 (fun i : Fin 4 => WithLp.toLp 2 (fun j : Fin 4 => field p A i j x n)))
def firstRaw (A : MatrixConnection rank) (x : Domain) : ℝ := rawNormSq (fun n i j => field p A i j x n)
def hodgeRaw (A : MatrixConnection rank) (x : Domain) : ℝ :=
  rawFour (fun m n i j => oneDerivative (metric p) A (field p A i j) x m n)
def secondRaw (A : MatrixConnection rank) (x : Domain) : ℝ :=
  rawFour (fun m n i j => NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m)
def correctionRaw (A : MatrixConnection rank) (x : Domain) : ℝ :=
  rawFour (fun m n i j => curvatureSlotCorrection p A i j x m n)

def firstDensity (A : MatrixConnection rank) (x : Domain) : ℝ :=
  RiemannianChartVolume.density p x*threeContraction ((metric p x)⁻¹)
    (fun n i j => field p A i j x n) (fun n i j => field p A i j x n)
def secondDensity (A : MatrixConnection rank) (x : Domain) : ℝ :=
  RiemannianChartVolume.density p x*fourContraction ((metric p x)⁻¹)
    (fun m n i j => NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m)
    (fun m n i j => NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m)
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem secondDensity_eq_source (A : MatrixConnection rank) (x : Domain) :
    secondDensity p A x=RiemannianChartVolume.density p x*IntrinsicFourTensorEnergy.sourceDensity (p := p) A x := rfl

def hodgeDensity (A : MatrixConnection rank) (x : Domain) : ℝ :=
  ∑ i : Fin 4,∑ j : Fin 4,gradientDensity p A (field p A i j) x

def gammaSquare : ℝ := 16384*(NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2
def fourFactor : ℝ := s.densityUpper*s.inverseTraceBound^4
def threeFactor : ℝ := s.traceBound^3/s.densityLower
def hodgeConstant : ℝ := 2*fourFactor p s*MetricCutoffCovariantGradient.twoFactor p s
def lowerConstant : ℝ := 2*fourFactor p s*gammaSquare (rank := rank) p s*threeFactor p s

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem firstArray_norm_sq (A : MatrixConnection rank) (x : Domain) :
    ‖firstArray p A x‖^2=firstRaw p A x := by simp only [firstArray,PiLp.norm_sq_eq_of_L2,PiLp.toLp_apply,firstRaw,rawNormSq]

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem first_component_le (A : MatrixConnection rank) (x : Domain) (n i j : Fin 4) :
    ‖field p A i j x n‖≤‖firstArray p A x‖ :=
  ((PiLp.norm_apply_le (firstArray p A x n i) j).trans (PiLp.norm_apply_le (firstArray p A x n) i)).trans
    (PiLp.norm_apply_le (firstArray p A x) n)

theorem gamma_term_le {x : Domain} (hx : x∈s.K) (A : MatrixConnection rank) (l m a n i j : Fin 4) :
    ‖christoffel (metric p) x l m a • field p A i j x n‖≤
      NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s*‖firstArray p A x‖ := by
  let L := CompactScalarGradient.scalarField (V := MatrixFiber rank) (fun y => christoffel (metric p) y l m a)
  have hc : ContinuousOn L s.window.chart.source :=
    CompactScalarGradient.scalarField_continuousOn s.window (NodeIntrinsicCurvatureDerivative.gamma_smooth (p := p) l m a).continuousOn
  have hb := CompactChartOperator.norm_le_bound s.window L hc hx
  have h := (L x).le_opNorm (field p A i j x n)
  change ‖christoffel (metric p) x l m a • field p A i j x n‖≤_ at h
  exact (h.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))).trans
    (mul_le_mul ((NodeIntrinsicCriticalSobolev.parentGamma_le_total (rank := rank) s l m a))
      (first_component_le p A x n i j) (norm_nonneg _) (NodeIntrinsicCriticalSobolev.gammaTotal_nonneg s))

theorem gamma_sum_le {x : Domain} (hx : x∈s.K) (A : MatrixConnection rank)
    (m a : Fin 4) (f : Fin 4 → Fin 4×Fin 4×Fin 4) :
    ‖∑ l : Fin 4,christoffel (metric p) x l m a • field p A (f l).2.1 (f l).2.2 x (f l).1‖≤
      4*NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s*‖firstArray p A x‖ := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ l : Fin 4,NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s*‖firstArray p A x‖ :=
      Finset.sum_le_sum (fun l _ => gamma_term_le p s hx A l m a (f l).1 (f l).2.1 (f l).2.2)
    _ = _ := by simp;ring

theorem correction_norm_le {x : Domain} (hx : x∈s.K) (A : MatrixConnection rank) (i j m n : Fin 4) :
    ‖curvatureSlotCorrection p A i j x m n‖≤
      8*NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s*‖firstArray p A x‖ := by
  apply ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))).trans
  calc
    _ ≤ (∑ l : Fin 4,NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s*‖firstArray p A x‖)+
        ∑ l : Fin 4,NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s*‖firstArray p A x‖ :=
      add_le_add (Finset.sum_le_sum (fun l _ => gamma_term_le p s hx A l m i n l j))
        (Finset.sum_le_sum (fun l _ => gamma_term_le p s hx A l m j n i l))
    _ = _ := by simp;ring

theorem correctionRaw_le {x : Domain} (hx : x∈s.K) (A : MatrixConnection rank) :
    correctionRaw p A x≤gammaSquare (rank := rank) p s*firstRaw p A x := by
  calc
    _ ≤ ∑ m : Fin 4,∑ n : Fin 4,∑ i : Fin 4,∑ j : Fin 4,
        (8*NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s*‖firstArray p A x‖)^2 :=
      Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun i _ =>
        Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (correction_norm_le p s hx A i j m n) 2))))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow,firstArray_norm_sq,gammaSquare];ring

private theorem norm_sub_square {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a-b‖^2≤2*‖a‖^2+2*‖b‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem secondRaw_le {x : Domain} (hx : x∈s.K) (A : MatrixConnection rank) :
    secondRaw p A x≤2*hodgeRaw p A x+2*gammaSquare (rank := rank) p s*firstRaw p A x := by
  have hn (m n i j : Fin 4) : NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m=
      oneDerivative (metric p) A (field p A i j) x m n-curvatureSlotCorrection p A i j x m n := by
    rw [oneDerivative_eq_second_add];abel
  calc
    _ ≤ ∑ m : Fin 4,∑ n : Fin 4,∑ i : Fin 4,∑ j : Fin 4,
      (2*‖oneDerivative (metric p) A (field p A i j) x m n‖^2+2*‖curvatureSlotCorrection p A i j x m n‖^2) := by
      dsimp only [secondRaw,rawFour]
      apply Finset.sum_le_sum;intro m _;apply Finset.sum_le_sum;intro n _;apply Finset.sum_le_sum;intro i _;apply Finset.sum_le_sum;intro j _
      rw [hn];exact norm_sub_square _ _
    _ = 2*hodgeRaw p A x+2*correctionRaw p A x := by
      simp only [hodgeRaw,correctionRaw,rawFour,Finset.sum_add_distrib,←Finset.mul_sum]
    _ ≤ _ := by linarith [correctionRaw_le p s hx A]

theorem firstRaw_le {x : Domain} (hx : x∈s.K) (A : MatrixConnection rank) :
    firstRaw p A x≤threeFactor p s*firstDensity p A x :=
  MetricCutoffCovariantGradient.invert_lower s.densityLower_pos (pow_pos s.traceBound_pos 3)
    (IntrinsicThreeTensorEnergyTransport.parent_weighted_bounds s hx (fun n i j => field p A i j x n)).1

theorem hodgeRaw_le {x : Domain} (hx : x∈s.K) (A : MatrixConnection rank) :
    hodgeRaw p A x≤MetricCutoffCovariantGradient.twoFactor p s*hodgeDensity p A x := by
  have hh (i j : Fin 4) : (∑ m : Fin 4,∑ n : Fin 4,‖oneDerivative (metric p) A (field p A i j) x m n‖^2)≤
      MetricCutoffCovariantGradient.twoFactor p s*gradientDensity p A (field p A i j) x := by
    have h := MetricCutoffCovariantGradient.tensor_norm_sq_le p s hx
      (WithLp.toLp 2 (fun m : Fin 4 => WithLp.toLp 2 (fun n : Fin 4 => oneDerivative (metric p) A (field p A i j) x m n)))
    rw [gradientDensity_eq_normSq p A (field p A i j) (s.compact_target hx)]
    rw [RiemannianChartVolume.density_eq p (s.compact_target hx)] at h
    simpa only [PiLp.norm_sq_eq_of_L2,PiLp.toLp_apply] using h
  calc
    _ = ∑ i : Fin 4,∑ j : Fin 4,∑ m : Fin 4,∑ n : Fin 4,‖oneDerivative (metric p) A (field p A i j) x m n‖^2 :=
      MetricCodifferentialFluxIdentity.sum_two_two _
    _ ≤ ∑ i : Fin 4,∑ j : Fin 4,MetricCutoffCovariantGradient.twoFactor p s*gradientDensity p A (field p A i j) x :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hh i j))
    _ = _ := by simp only [hodgeDensity,Finset.mul_sum]

theorem secondDensity_le {x : Domain} (hx : x∈s.K) (A : MatrixConnection rank) :
    secondDensity p A x≤hodgeConstant p s*hodgeDensity p A x+
      lowerConstant (rank := rank) p s*firstDensity p A x := by
  have hf : 0≤fourFactor p s := mul_nonneg s.densityUpper_pos.le (pow_nonneg s.inverseTraceBound_pos.le 4)
  have hg : 0≤gammaSquare (rank := rank) p s := by dsimp only [gammaSquare];positivity
  have hn := (IntrinsicFourTensorEnergy.parent_weighted_bounds s hx
    (fun m n i j => NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m)).2
  change secondDensity p A x≤fourFactor p s*secondRaw p A x at hn
  calc
    _ ≤ _ := hn
    _ ≤ fourFactor p s*(2*hodgeRaw p A x+2*gammaSquare (rank := rank) p s*firstRaw p A x) :=
      mul_le_mul_of_nonneg_left (secondRaw_le p s hx A) hf
    _ ≤ fourFactor p s*(2*(MetricCutoffCovariantGradient.twoFactor p s*hodgeDensity p A x)+
        2*gammaSquare (rank := rank) p s*(threeFactor p s*firstDensity p A x)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hodgeRaw_le p s hx A) (by norm_num))
        (mul_le_mul_of_nonneg_left (firstRaw_le p s hx A) (mul_nonneg (by norm_num) hg))) hf
    _ = _ := by dsimp only [hodgeConstant,lowerConstant];ring

def cutoffField (φ : Domain → ℝ) (A : MatrixConnection rank) (i j : Fin 4) : MatrixConnection rank :=
  fun x n => φ x • field p A i j x n
def cutoffHodgeRaw (φ : Domain → ℝ) (A : MatrixConnection rank) (x : Domain) : ℝ :=
  rawFour (fun m n i j => oneDerivative (metric p) A (cutoffField p φ A i j) x m n)
def cutoffHodgeDensity (φ : Domain → ℝ) (A : MatrixConnection rank) (x : Domain) : ℝ :=
  ∑ i : Fin 4,∑ j : Fin 4,gradientDensity p A (cutoffField p φ A i j) x
def coordinateError (φ : Domain → ℝ) (A : MatrixConnection rank) (x : Domain) : ℝ :=
  (∑ m : Fin 4,WeakCoulombAlignment.testDerivative φ x m^2)*firstRaw p A x

def cutoffHodgeConstant : ℝ := 3*fourFactor p s*MetricCutoffCovariantGradient.twoFactor p s
def cutoffErrorConstant : ℝ := 3*fourFactor p s
def cutoffLowerConstant : ℝ := 3*fourFactor p s*gammaSquare (rank := rank) p s*threeFactor p s

theorem cutoff_second_identity (φ : Domain → ℝ) (A : MatrixConnection rank)
    {x : Domain} (hx : x∈(chartAt Domain p).target) (hφ : DifferentiableAt ℝ φ x)
    (hA : ∀ a,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y a) x) (m n i j : Fin 4) :
    φ x • NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m=
      oneDerivative (metric p) A (cutoffField p φ A i j) x m n-
        WeakCoulombAlignment.testDerivative φ x m • field p A i j x n-
        φ x • curvatureSlotCorrection p A i j x m n := by
  change φ x • NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m=
    oneDerivative (metric p) A (fun y a => φ y • field p A i j y a) x m n-
      WeakCoulombAlignment.testDerivative φ x m • field p A i j x n-φ x • curvatureSlotCorrection p A i j x m n
  rw [oneDerivative_smul (metric p) A φ (field p A i j) hφ
    (fun n => (field_smoothAt p A hx hA i j n).differentiableAt (by simp)),oneDerivative_eq_second_add,smul_add]
  abel

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem sum_coordinateError (φ : Domain → ℝ) (A : MatrixConnection rank) (x : Domain) :
    (∑ m : Fin 4,∑ n : Fin 4,∑ i : Fin 4,∑ j : Fin 4,
      ‖WeakCoulombAlignment.testDerivative φ x m • field p A i j x n‖^2)=coordinateError p φ A x := by
  simp only [coordinateError,firstRaw,rawNormSq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,←Finset.mul_sum,←Finset.sum_mul]

theorem cutoff_secondRaw_le {x : Domain} (hx : x∈s.K) (φ : Domain → ℝ) (A : MatrixConnection rank)
    (hφ : DifferentiableAt ℝ φ x) (hA : ∀ a,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y a) x) :
    φ x^2*secondRaw p A x≤3*cutoffHodgeRaw p φ A x+3*coordinateError p φ A x+
      3*gammaSquare (rank := rank) p s*(φ x^2*firstRaw p A x) := by
  have hn (m n i j : Fin 4) : ‖φ x • NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m‖^2≤
      3*(‖oneDerivative (metric p) A (cutoffField p φ A i j) x m n‖^2+
        ‖WeakCoulombAlignment.testDerivative φ x m • field p A i j x n‖^2+
        ‖φ x • curvatureSlotCorrection p A i j x m n‖^2) := by
    rw [cutoff_second_identity p φ A (s.compact_target hx) hφ hA]
    simpa only [norm_neg,sub_eq_add_neg] using MetricCutoffCovariantGradient.norm_three_sq_le
      (oneDerivative (metric p) A (cutoffField p φ A i j) x m n)
      (-(WeakCoulombAlignment.testDerivative φ x m • field p A i j x n))
      (-(φ x • curvatureSlotCorrection p A i j x m n))
  calc
    _ = ∑ m : Fin 4,∑ n : Fin 4,∑ i : Fin 4,∑ j : Fin 4,
        ‖φ x • NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m‖^2 := by
      simp only [secondRaw,rawFour,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Finset.mul_sum]
    _ ≤ ∑ m : Fin 4,∑ n : Fin 4,∑ i : Fin 4,∑ j : Fin 4,
        3*(‖oneDerivative (metric p) A (cutoffField p φ A i j) x m n‖^2+
        ‖WeakCoulombAlignment.testDerivative φ x m • field p A i j x n‖^2+
        ‖φ x • curvatureSlotCorrection p A i j x m n‖^2) :=
      Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hn m n i j))))
    _ = 3*cutoffHodgeRaw p φ A x+3*coordinateError p φ A x+3*(φ x^2*correctionRaw p A x) := by
      rw [←sum_coordinateError p φ A x]
      simp only [cutoffHodgeRaw,correctionRaw,rawFour,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Finset.sum_add_distrib,←Finset.mul_sum]
      ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (correctionRaw_le p s hx A) (sq_nonneg (φ x))]

theorem cutoffHodgeRaw_le {x : Domain} (hx : x∈s.K) (φ : Domain → ℝ) (A : MatrixConnection rank) :
    cutoffHodgeRaw p φ A x≤MetricCutoffCovariantGradient.twoFactor p s*cutoffHodgeDensity p φ A x := by
  have hh (i j : Fin 4) : (∑ m : Fin 4,∑ n : Fin 4,‖oneDerivative (metric p) A (cutoffField p φ A i j) x m n‖^2)≤
      MetricCutoffCovariantGradient.twoFactor p s*gradientDensity p A (cutoffField p φ A i j) x := by
    have h := MetricCutoffCovariantGradient.tensor_norm_sq_le p s hx
      (WithLp.toLp 2 (fun m : Fin 4 => WithLp.toLp 2 (fun n : Fin 4 => oneDerivative (metric p) A (cutoffField p φ A i j) x m n)))
    rw [gradientDensity_eq_normSq p A (cutoffField p φ A i j) (s.compact_target hx)]
    rw [RiemannianChartVolume.density_eq p (s.compact_target hx)] at h
    simpa only [PiLp.norm_sq_eq_of_L2,PiLp.toLp_apply] using h
  calc
    _ = ∑ i : Fin 4,∑ j : Fin 4,∑ m : Fin 4,∑ n : Fin 4,‖oneDerivative (metric p) A (cutoffField p φ A i j) x m n‖^2 :=
      MetricCodifferentialFluxIdentity.sum_two_two _
    _ ≤ ∑ i : Fin 4,∑ j : Fin 4,MetricCutoffCovariantGradient.twoFactor p s*gradientDensity p A (cutoffField p φ A i j) x :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hh i j))
    _ = _ := by simp only [cutoffHodgeDensity,Finset.mul_sum]

theorem cutoff_secondDensity_le {x : Domain} (hx : x∈s.K) (φ : Domain → ℝ) (A : MatrixConnection rank)
    (hφ : DifferentiableAt ℝ φ x) (hA : ∀ a,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y a) x) :
    φ x^2*secondDensity p A x≤cutoffHodgeConstant p s*cutoffHodgeDensity p φ A x+
      cutoffErrorConstant p s*coordinateError p φ A x+
      cutoffLowerConstant (rank := rank) p s*(φ x^2*firstDensity p A x) := by
  have hf : 0≤fourFactor p s := mul_nonneg s.densityUpper_pos.le (pow_nonneg s.inverseTraceBound_pos.le 4)
  have hg : 0≤gammaSquare (rank := rank) p s := by dsimp only [gammaSquare];positivity
  have hn := mul_le_mul_of_nonneg_left (IntrinsicFourTensorEnergy.parent_weighted_bounds s hx
    (fun m n i j => NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m)).2 (sq_nonneg (φ x))
  change φ x^2*secondDensity p A x≤φ x^2*(fourFactor p s*secondRaw p A x) at hn
  calc
    _ ≤ _ := hn
    _ = fourFactor p s*(φ x^2*secondRaw p A x) := by ring
    _ ≤ fourFactor p s*(3*cutoffHodgeRaw p φ A x+3*coordinateError p φ A x+
        3*gammaSquare (rank := rank) p s*(φ x^2*firstRaw p A x)) :=
      mul_le_mul_of_nonneg_left (cutoff_secondRaw_le p s hx φ A hφ hA) hf
    _ ≤ fourFactor p s*(3*(MetricCutoffCovariantGradient.twoFactor p s*cutoffHodgeDensity p φ A x)+3*coordinateError p φ A x+
        3*gammaSquare (rank := rank) p s*(φ x^2*(threeFactor p s*firstDensity p A x))) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left
        (mul_le_mul_of_nonneg_left (cutoffHodgeRaw_le p s hx φ A) (by norm_num)) _)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (firstRaw_le p s hx A) (sq_nonneg (φ x)))
          (mul_nonneg (by norm_num) hg))) hf
    _ = _ := by dsimp only [cutoffHodgeConstant,cutoffErrorConstant,cutoffLowerConstant];ring

theorem first_smoothOn (A : MatrixConnection rank)
    (hA : ∀ a,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y a) s.U) (n i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => field p A i j x n) s.U := by
  intro x hx
  exact (field_smoothAt p A (s.patch_target hx)
    (fun a => (hA a).contDiffAt (s.open_patch.mem_nhds hx)) i j n).contDiffWithinAt

theorem second_smoothOn (A : MatrixConnection rank)
    (hA : ∀ a,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y a) s.U) (m n i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m) s.U := by
  have he : (fun x => NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m)=
      fun x => oneDerivative (metric p) A (field p A i j) x m n-curvatureSlotCorrection p A i j x m n := by
    funext x;rw [oneDerivative_eq_second_add];abel
  rw [he,s.open_patch.contDiffOn_iff]
  intro x hx
  have hM (a b k : Fin 4) := (first_smoothOn p s A hA k a b).contDiffAt (s.open_patch.mem_nhds hx)
  have hΓ (a b k : Fin 4) := (NodeIntrinsicCurvatureDerivative.gamma_smooth (p := p) a b k).contDiffAt
    ((chartAt Domain p).open_target.mem_nhds (s.patch_target hx))
  exact (oneDerivative_smoothAt p A (field p A i j) (s.patch_target hx)
    (fun a => (hA a).contDiffAt (s.open_patch.mem_nhds hx)) (hM i j) m n).sub
      ((ContDiffAt.sum (fun l _ => (hΓ l m i).smul (hM l j n))).add
        (ContDiffAt.sum (fun l _ => (hΓ l m j).smul (hM i l n))))

private theorem inverse_continuous (i j : Fin 4) : ContinuousOn (fun x => (metric p x)⁻¹ i j) s.U :=
  (continuousOn_pi.mp (continuousOn_pi.mp (IntrinsicMetricPatch.Patch.inverse_continuousOn (p := p)) i) j).mono s.patch_target

private theorem density_continuous : ContinuousOn (RiemannianChartVolume.density p) s.U := by
  apply ((ManifoldTangentMetric.density_continuousOn p).mono s.patch_target).congr
  intro x hx
  exact RiemannianChartVolume.density_eq p (s.patch_target hx)

private theorem three_continuous (C D : Domain → Fin 4 → Fin 4 → Fin 4 → MatrixFiber rank)
    (hC : ∀ n i j,ContinuousOn (fun x => C x n i j) s.U)
    (hD : ∀ n i j,ContinuousOn (fun x => D x n i j) s.U) :
    ContinuousOn (fun x => threeContraction ((metric p x)⁻¹) (C x) (D x)) s.U := by
  unfold threeContraction
  apply continuousOn_finsetSum;intro k _
  apply continuousOn_finsetSum;intro l _
  apply continuousOn_finsetSum;intro i _
  apply continuousOn_finsetSum;intro a _
  apply continuousOn_finsetSum;intro j _
  apply continuousOn_finsetSum;intro b _
  exact (((inverse_continuous p s k l).mul (inverse_continuous p s i a)).mul
    (inverse_continuous p s j b)).mul ((hC k i j).inner (hD l a b))

private theorem four_continuous (C : Domain → Fin 4 → Fin 4 → Fin 4 → Fin 4 → MatrixFiber rank)
    (hC : ∀ m n i j,ContinuousOn (fun x => C x m n i j) s.U) :
    ContinuousOn (fun x => fourContraction ((metric p x)⁻¹) (C x) (C x)) s.U := by
  unfold fourContraction
  apply continuousOn_finsetSum;intro m _
  apply continuousOn_finsetSum;intro n _
  exact (inverse_continuous p s m n).mul
    (three_continuous p s (fun x => C x m) (fun x => C x n) (hC m) (hC n))

variable (A : MatrixConnection rank) (hA : ∀ a,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y a) s.U)
  (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (hφU : tsupport φ⊆s.U)

include hA in
theorem firstDensity_continuousOn : ContinuousOn (firstDensity p A) s.U :=
  (density_continuous p s).mul (three_continuous p s _ _
    (fun n i j => (first_smoothOn p s A hA n i j).continuousOn)
    (fun n i j => (first_smoothOn p s A hA n i j).continuousOn))

include hA in
theorem secondDensity_continuousOn : ContinuousOn (secondDensity p A) s.U :=
  (density_continuous p s).mul (four_continuous p s _
    (fun m n i j => (second_smoothOn p s A hA m n i j).continuousOn))

include hA in
theorem firstRaw_continuousOn : ContinuousOn (firstRaw p A) s.U := by
  change ContinuousOn (fun x => ∑ n : Fin 4,∑ i : Fin 4,∑ j : Fin 4,‖field p A i j x n‖^2) s.U
  apply continuousOn_finsetSum;intro n _
  apply continuousOn_finsetSum;intro i _
  apply continuousOn_finsetSum;intro j _
  exact (first_smoothOn p s A hA n i j).continuousOn.norm.pow 2

include hφ hc hφU in
omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
private theorem weighted_integrable (f : Domain → ℝ) (hf : ContinuousOn f s.U) :
    Integrable (fun x => φ x^2*f x) (domainMeasure s.U) := by
  have hs : tsupport (fun x => φ x^2)⊆tsupport φ := by
    simpa only [pow_two] using (tsupport_mul_subset_left (f := φ) (g := φ))
  have hcont : Continuous (fun x => φ x^2*f x) :=
    LocalSmoothWeakGradient.continuous_smul_on_support s.open_patch (hφ.pow 2).continuous hf (hs.trans hφU)
  have hc2 : HasCompactSupport (fun x => φ x^2) := hc.comp_left (g := fun r : ℝ => r^2) (by norm_num)
  exact (hcont.integrable_of_hasCompactSupport hc2.mul_right).restrict

include hA hφ hc hφU in
theorem firstDensity_integrable : Integrable (fun x => φ x^2*firstDensity p A x) (domainMeasure s.U) :=
  weighted_integrable p s φ hφ hc hφU _ (firstDensity_continuousOn p s A hA)

include hA hφ hc hφU in
theorem secondDensity_integrable : Integrable (fun x => φ x^2*secondDensity p A x) (domainMeasure s.U) :=
  weighted_integrable p s φ hφ hc hφU _ (secondDensity_continuousOn p s A hA)

private theorem differential_support (n : Fin 4) : tsupport (fun x => WeakCoulombAlignment.testDerivative φ x n)⊆tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  by_contra hn
  exact hx (by simp only [WeakCoulombAlignment.testDerivative,fderiv_of_notMem_tsupport ℝ hn,zero_apply])

include hA hφ hc hφU in
theorem coordinateError_integrable : Integrable (coordinateError p φ A) (domainMeasure s.U) := by
  have hi (n : Fin 4) : Integrable (fun x => WeakCoulombAlignment.testDerivative φ x n^2*firstRaw p A x) (domainMeasure s.U) := by
    have hs := differential_support φ n
    have hd : Continuous (fun x => WeakCoulombAlignment.testDerivative φ x n) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hs2 : tsupport (fun x => WeakCoulombAlignment.testDerivative φ x n^2)⊆tsupport φ := by
      simpa only [pow_two] using (tsupport_mul_subset_left (f := fun x => WeakCoulombAlignment.testDerivative φ x n)
        (g := fun x => WeakCoulombAlignment.testDerivative φ x n)).trans hs
    have hcont : Continuous (fun x => WeakCoulombAlignment.testDerivative φ x n^2*firstRaw p A x) :=
      LocalSmoothWeakGradient.continuous_smul_on_support s.open_patch (hd.pow 2) (firstRaw_continuousOn p s A hA) (hs2.trans hφU)
    have hcd : HasCompactSupport (fun x => WeakCoulombAlignment.testDerivative φ x n) :=
      hc.fderiv_apply ℝ (EuclideanSpace.single n 1)
    have hc2 : HasCompactSupport (fun x => WeakCoulombAlignment.testDerivative φ x n^2) :=
      hcd.comp_left (g := fun r : ℝ => r^2) (by norm_num)
    exact (hcont.integrable_of_hasCompactSupport hc2.mul_right).restrict
  change Integrable (fun x => (∑ n : Fin 4,WeakCoulombAlignment.testDerivative φ x n^2)*firstRaw p A x) (domainMeasure s.U)
  simpa only [Finset.sum_mul] using integrable_finsetSum Finset.univ (fun n _ => hi n)

include hA hφ hc hφU in
theorem cutoffHodgeDensity_integrable : Integrable (cutoffHodgeDensity p φ A) (domainMeasure s.U) := by
  have hi (i j : Fin 4) : Integrable (gradientDensity p A (cutoffField p φ A i j)) volume := by
    have hM (n : Fin 4) := LocalSmoothScalarMultiplier.smooth_smul_on_support s.open_patch hφ
      (first_smoothOn p s A hA n i j) hφU
    have hloc := gradientDensity_smoothOn p s.open_patch s.patch_target A (cutoffField p φ A i j) hA (fun n => (hM n).contDiffOn)
    have hz (x : Domain) (hx : x∉tsupport φ) : gradientDensity p A (cutoffField p φ A i j) x=0 := by
      have h0 (m n : Fin 4) := oneDerivative_zero_off (metric p) A (cutoffField p φ A i j)
        (fun n => tsupport_smul_subset_left φ (fun y => field p A i j y n)) hx m n
      simp only [gradientDensity,tensorTesting,h0,inner_zero_left,Finset.sum_const_zero]
    obtain ⟨hf,hfc⟩ := smooth_compact_of_local_zero s.open_patch hc hφU hloc hz
    exact hf.continuous.integrable_of_hasCompactSupport hfc
  change Integrable (fun x => ∑ i : Fin 4,∑ j : Fin 4,gradientDensity p A (cutoffField p φ A i j) x) (domainMeasure s.U)
  exact integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => (hi i j).restrict))

include hA hφ hc hφU in
theorem integral_cutoff_secondDensity_le :
    (∫ x,φ x^2*secondDensity p A x ∂domainMeasure s.U)≤
      cutoffHodgeConstant p s*(∫ x,cutoffHodgeDensity p φ A x ∂domainMeasure s.U)+
      cutoffErrorConstant p s*(∫ x,coordinateError p φ A x ∂domainMeasure s.U)+
      cutoffLowerConstant (rank := rank) p s*(∫ x,φ x^2*firstDensity p A x ∂domainMeasure s.U) := by
  exact integral_three_le (domainMeasure s.U) (fun x => φ x^2*secondDensity p A x)
    (cutoffHodgeDensity p φ A) (coordinateError p φ A) (fun x => φ x^2*firstDensity p A x)
    (cutoffHodgeConstant p s) (cutoffErrorConstant p s) (cutoffLowerConstant (rank := rank) p s)
    (secondDensity_integrable p s A hA φ hφ hc hφU)
    (cutoffHodgeDensity_integrable p s A hA φ hφ hc hφU)
    (coordinateError_integrable p s A hA φ hφ hc hφU)
    (firstDensity_integrable p s A hA φ hφ hc hφU) (by
      filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with x hx
      exact cutoff_secondDensity_le p s (s.patch_compact hx) φ A (hφ.differentiable (by simp) x)
        (fun a => (hA a).contDiffAt (s.open_patch.mem_nhds hx)))

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem parent_constants_subpatch {W : Set Domain} (hW : IsOpen W) (hWU : W⊆s.U) :
    cutoffHodgeConstant p (MetricPatchSubdomain.patch s hW hWU)=cutoffHodgeConstant p s ∧
    cutoffErrorConstant p (MetricPatchSubdomain.patch s hW hWU)=cutoffErrorConstant p s ∧
    cutoffLowerConstant (rank := rank) p (MetricPatchSubdomain.patch s hW hWU)=cutoffLowerConstant (rank := rank) p s :=
  ⟨rfl,rfl,rfl⟩

end
end YangMillsUniqueness.Geometry.MetricCurvatureSecondNormComparison
