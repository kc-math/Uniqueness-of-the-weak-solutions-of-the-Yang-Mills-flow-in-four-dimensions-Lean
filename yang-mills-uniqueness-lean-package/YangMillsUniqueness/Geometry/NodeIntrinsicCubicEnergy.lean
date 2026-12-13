import YangMillsUniqueness.Spatial.CriticalMatrixProducts
import YangMillsUniqueness.Geometry.NodeIntrinsicCurvatureDerivative
import YangMillsUniqueness.Geometry.NodeIntrinsicCriticalSobolev

/-! Actual cubic norm integrals as genuine L2 scalar pairings. The
higher-derivative estimate is kept separate from its time/PDE use. -/
namespace YangMillsUniqueness.Spatial.CubicLpEnergy
noncomputable section
open MeasureTheory Geometry Filter
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  convert Reuse.LpCommutator.holderTriple_double 2 using 1 <;> norm_num
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]

def normClass {p : ℝ≥0∞} [Fact (1≤p)] {W : Type*} [NormedAddCommGroup W]
    (F : Lp W p μ) : Lp ℝ p μ := (Lp.memLp F).norm.toLp (fun x => ‖F x‖)

theorem normClass_ae {p : ℝ≥0∞} [Fact (1≤p)] {W : Type*} [NormedAddCommGroup W]
    (F : Lp W p μ) : normClass F =ᵐ[μ] fun x => ‖F x‖ := MemLp.coeFn_toLp _

theorem norm_normClass {p : ℝ≥0∞} [Fact (1≤p)] {W : Type*} [NormedAddCommGroup W]
    (F : Lp W p μ) : ‖normClass F‖=‖F‖ := by
  rw [normClass,Lp.norm_toLp,eLpNorm_norm,Lp.norm_def]
  exact Lp.aestronglyMeasurable _

def square (M : Lp V 4 μ) : Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2 (normClass M) (normClass M)

theorem square_ae (M : Lp V 4 μ) : square M =ᵐ[μ] fun x => ‖M x‖^2 := by
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (normClass M) (normClass M),
    normClass_ae M] with x hs hm
  change square M x=_ at hs
  rw [hs,hm]
  exact (sq _).symm

theorem norm_square_le (M : Lp V 4 μ) : ‖square M‖≤‖M‖^2 := by
  have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (by norm_num)
    intro a b
    change ‖a*b‖≤1*‖a‖*‖b‖
    simpa only [one_mul] using norm_mul_le a b
  have he := (ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le (r := 2) (normClass M) (normClass M)
  rw [norm_normClass] at he
  exact he.trans (by nlinarith [sq_nonneg ‖M‖])

theorem integrand_ae (F : Lp E 2 μ) (M : Lp V 4 μ) :
    (fun x => inner ℝ (normClass F x) (square M x)) =ᵐ[μ] fun x => ‖F x‖*‖M x‖^2 := by
  filter_upwards [normClass_ae F,square_ae M] with x hF hM
  rw [hF,hM]
  simp [mul_comm]

theorem integrable (F : Lp E 2 μ) (M : Lp V 4 μ) : Integrable (fun x => ‖F x‖*‖M x‖^2) μ :=
  (L2.integrable_inner (𝕜 := ℝ) (normClass F) (square M)).congr (integrand_ae F M)

theorem integral_le (F : Lp E 2 μ) (M : Lp V 4 μ) :
    (∫ x,‖F x‖*‖M x‖^2 ∂μ)≤‖F‖*‖M‖^2 := by
  have he : (∫ x,‖F x‖*‖M x‖^2 ∂μ)=inner ℝ (normClass F) (square M) := by
    rw [L2.inner_def]
    exact integral_congr_ae (integrand_ae F M).symm
  rw [he]
  exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (norm_square_le M)
    (norm_nonneg (normClass F))).trans_eq (by rw [norm_normClass]))

theorem sum_integral_le {J : Type*} [Fintype J] (F : Lp E 2 μ) (M : J → Lp V 4 μ) :
    (∑ a : J,∫ x,‖F x‖*‖M a x‖^2 ∂μ)≤‖F‖*(∑ a : J,‖M a‖^2) := by
  calc
    _ ≤ ∑ a : J,‖F‖*‖M a‖^2 := Finset.sum_le_sum (fun a _ => integral_le F (M a))
    _ = _ := (Finset.mul_sum _ _ _).symm

end
end YangMillsUniqueness.Spatial.CubicLpEnergy

namespace YangMillsUniqueness.Geometry.NodeIntrinsicCubicEnergy
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric NodeIntrinsicCriticalSobolev
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) {rank : ℕ} {b : Domain} {r : ℝ}
  {G : ClosedMatrixGroup rank} (hBU : ball b r⊆s.U) (P : DiscreteRelativeGenerator.Node G b r)
  (R : SobolevGroupGauge.Data G b r) (B : MatrixConnection rank)
  (hB : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
  (hImage : R.gauged P.physical=SmoothConnectionGauge.valueLp b r B hB)
local notation "μ" => domainMeasure (ball b r)
local notation "M₄" => NodeIntrinsicCurvatureDerivative.firstMetricFour s hBU P R B hB hImage

def energy (hr : 0<r) : ℝ := ∑ a : Triple,∫ x,‖P.connection.curvature x‖*‖M₄ hr a.1 a.2.1 a.2.2 x‖^2 ∂μ

theorem component_integrable (hr : 0<r) (a : Triple) :
    Integrable (fun x => ‖P.connection.curvature x‖*‖M₄ hr a.1 a.2.1 a.2.2 x‖^2) μ :=
  CubicLpEnergy.integrable P.connection.curvature (M₄ hr a.1 a.2.1 a.2.2)

theorem energy_nonneg (hr : 0<r) : 0≤energy s hBU P R B hB hImage hr :=
  Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)))

theorem energy_le_critical (hr : 0<r) : energy s hBU P R B hB hImage hr≤
    ‖P.connection.curvature‖*criticalEnergy s hBU P R B hB hImage hr :=
  CubicLpEnergy.sum_integral_le P.connection.curvature (fun a : Triple => M₄ hr a.1 a.2.1 a.2.2)

theorem energy_le_second (hr : 0<r) (hP : ‖P.connection.four‖≤UniformSmoothCoulombBall.rho rank) :
    energy s hBU P R B hB hImage hr≤12*(SmoothBallSobolev.smoothConstant : ℝ)^2*‖P.connection.curvature‖*
      (secondEnergy s hBU P R B hB+
        ((gammaConstant (rank := rank) s)^2+4/r^2)*firstEnergy s hBU P R B hB) :=
  (energy_le_critical s hBU P R B hB hImage hr).trans
    ((mul_le_mul_of_nonneg_left (criticalEnergy_le_uniform s hBU P R B hB hImage hr hP)
      (norm_nonneg P.connection.curvature)).trans_eq (by ring))

def curvatureThreshold (δ : ℝ) : ℝ := δ/(12*(SmoothBallSobolev.smoothConstant : ℝ)^2+1)

theorem curvatureThreshold_pos {δ : ℝ} (hδ : 0<δ) : 0<curvatureThreshold δ := by
  exact div_pos hδ (by positivity)

theorem threshold_coefficient_le {δ : ℝ} (hδ : 0≤δ) :
    12*(SmoothBallSobolev.smoothConstant : ℝ)^2*curvatureThreshold δ≤δ := by
  have hd : 0<12*(SmoothBallSobolev.smoothConstant : ℝ)^2+1 := by positivity
  have he : curvatureThreshold δ*(12*(SmoothBallSobolev.smoothConstant : ℝ)^2+1)=δ := by
    dsimp only [curvatureThreshold]
    exact div_mul_cancel₀ δ hd.ne'
  have hn : 0≤curvatureThreshold δ := div_nonneg hδ hd.le
  nlinarith

theorem energy_le_of_small (hr : 0<r)
    (hP : ‖P.connection.four‖≤UniformSmoothCoulombBall.rho rank) {δ : ℝ} (hδ : 0≤δ)
    (hF : ‖P.connection.curvature‖≤curvatureThreshold δ) :
    energy s hBU P R B hB hImage hr≤δ*
      (secondEnergy s hBU P R B hB+
        ((gammaConstant (rank := rank) s)^2+4/r^2)*firstEnergy s hBU P R B hB) := by
  have hN : 0≤secondEnergy s hBU P R B hB := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hY := firstEnergy_nonneg s hBU P R B hB
  have hZ : 0≤secondEnergy s hBU P R B hB+
      ((gammaConstant (rank := rank) s)^2+4/r^2)*firstEnergy s hBU P R B hB := by positivity
  have hc : 12*(SmoothBallSobolev.smoothConstant : ℝ)^2*‖P.connection.curvature‖≤δ :=
    (mul_le_mul_of_nonneg_left hF (by positivity)).trans (threshold_coefficient_le hδ)
  exact (energy_le_second s hBU P R B hB hImage hr hP).trans (mul_le_mul_of_nonneg_right hc hZ)

include hImage in
theorem curvature_norm_source_ae (hr : 0<r) : ∀ᵐ x ∂μ,
    ‖P.connection.curvature x‖=‖SmoothConnectionGauge.curvatureField B x‖ := by
  rw [NodeIntrinsicCurvatureDerivative.curvature_source P R B hB hImage hr]
  let Q := NodeHigherCovariantCurvatureRegularity.effective P R
  have hQ := NodeHigherCovariantCurvatureRegularity.effective_orthogonal P R
  filter_upwards [TensorCurvatureTransfer.conjugate_ae Q (SmoothConnectionGauge.curvatureLp b r B hB) hQ,
    SmoothConnectionGauge.curvatureLp_ae b r B hB,hQ] with x hc hF ho
  rw [hc,TensorCurvatureTransfer.norm_action _ _ ho,hF]

def sourceEnergy : ℝ := ∑ a : Triple,∫ x,
  ‖SmoothConnectionGauge.curvatureField B x‖*
    ‖MetricChristoffelCurvature.derivativeCurvature (metric p) B x a.2.2 a.1 a.2.1‖^2 ∂μ

theorem source_integrand_ae (hr : 0<r) (a : Triple) :
    (fun x => ‖P.connection.curvature x‖*‖M₄ hr a.1 a.2.1 a.2.2 x‖^2) =ᵐ[μ]
      fun x => ‖SmoothConnectionGauge.curvatureField B x‖*
        ‖MetricChristoffelCurvature.derivativeCurvature (metric p) B x a.2.2 a.1 a.2.1‖^2 := by
  filter_upwards [curvature_norm_source_ae P R B hB hImage hr,
    NodeIntrinsicCurvatureDerivative.firstMetricFour_source_norm_ae s hBU P R B hB hImage hr a.1 a.2.1 a.2.2]
    with x hF hM
  rw [hF,hM]

include hBU P R hB hImage in
theorem source_component_integrable (hr : 0<r) (a : Triple) :
    Integrable (fun x => ‖SmoothConnectionGauge.curvatureField B x‖*
      ‖MetricChristoffelCurvature.derivativeCurvature (metric p) B x a.2.2 a.1 a.2.1‖^2) μ :=
  (component_integrable s hBU P R B hB hImage hr a).congr (source_integrand_ae s hBU P R B hB hImage hr a)

theorem energy_eq_source (hr : 0<r) : energy s hBU P R B hB hImage hr=sourceEnergy (r := r) (b := b) (p := p) B :=
  Finset.sum_congr rfl (fun a _ => integral_congr_ae (source_integrand_ae s hBU P R B hB hImage hr a))

include hBU R hB hImage in
theorem source_energy_le_of_small (hr : 0<r)
    (hP : ‖P.connection.four‖≤UniformSmoothCoulombBall.rho rank) {δ : ℝ} (hδ : 0≤δ)
    (hF : ‖P.connection.curvature‖≤curvatureThreshold δ) :
    sourceEnergy (r := r) (b := b) (p := p) B≤δ*
      ((∑ a : Triple,(eLpNorm (fun x => WithLp.toLp 2 (fun n : Fin 4 =>
        NodeIntrinsicCurvatureDerivative.secondSource (p := p) B x a.1 a.2.1 a.2.2 n)) 2 μ).toReal^2)+
       ((gammaConstant (rank := rank) s)^2+4/r^2)*
         ∑ a : Triple,(eLpNorm (fun x => MetricChristoffelCurvature.derivativeCurvature (metric p) B x
           a.2.2 a.1 a.2.1) 2 μ).toReal^2) := by
  rw [←energy_eq_source s hBU P R B hB hImage hr,
    ←firstEnergy_source s hBU P R B hB hImage hr,←secondEnergy_source s hBU P R B hB hImage hr]
  exact energy_le_of_small s hBU P R B hB hImage hr hP hδ hF

end
end YangMillsUniqueness.Geometry.NodeIntrinsicCubicEnergy
