import YangMillsUniqueness.Geometry.FixedRoughSmoothCurvatureSecondEstimate
import YangMillsUniqueness.Geometry.MetricNestedBallQuarticEstimate
import YangMillsUniqueness.Geometry.MetricCurvatureAnnularEstimate

/-! Actual single-ball nested-cutoff Hessian control, preserving the
exact highest-order native-curvature coefficient. No absorption occurs. -/
namespace YangMillsUniqueness.Geometry.MetricNestedBallSecondEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open MetricCurvatureSecondNormComparison MetricCurvatureSecondEstimate
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem weighted_integral_eq_global {U : Set Domain} (χ : Domain → ℝ) (f : Domain → ℝ)
    (hχ : tsupport χ ⊆ U) :
    (∫ x, χ x^2*f x ∂domainMeasure U) = ∫ x, χ x^2*f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hχ h)),zero_pow (by norm_num : 2≠0),zero_mul])

theorem assemble_single_ball {N D Q F E Mφ Mψ Mη Nψ z cp cq cf cm ca L g a b k R : ℝ}
    (hN : N≤cp*D+cq*Q+cf*F+cm*Mφ+ca*E)
    (hQ : Q≤L*z*Nψ+g*(a*Mψ+b*Mη+R)) (hF : F≤1) (hE : E≤k*Mψ)
    (hcq : 0≤cq) (hcf : 0≤cf) (hcm : 0≤cm) (hca : 0≤ca) (hg : 0≤g)
    (ha : 0≤a) (hb : 0≤b) (hk : 0≤k) (hMφ : 0≤Mφ) (hMψ : 0≤Mψ) (hMη : 0≤Mη) :
    N≤cp*D+(cq*L)*z*Nψ+
      (cm+(cq*g*a+ca*k)+cq*g*b)*(Mφ+Mψ+Mη)+(cq*g*R+cf) := by
  have hq := mul_le_mul_of_nonneg_left hQ hcq
  have hf := mul_le_mul_of_nonneg_left hF hcf
  have he := mul_le_mul_of_nonneg_left hE hca
  have hψ : 0≤cq*g*a+ca*k := add_nonneg (mul_nonneg (mul_nonneg hcq hg) ha) (mul_nonneg hca hk)
  have hη : 0≤cq*g*b := mul_nonneg (mul_nonneg hcq hg) hb
  have hp := mul_le_mul_of_nonneg_right (show cm≤cm+(cq*g*a+ca*k)+cq*g*b by linarith only [hψ,hη]) hMφ
  have hs := mul_le_mul_of_nonneg_right (show cq*g*a+ca*k≤cm+(cq*g*a+ca*k)+cq*g*b by linarith only [hcm,hη]) hMψ
  have ht := mul_le_mul_of_nonneg_right (show cq*g*b≤cm+(cq*g*a+ca*k)+cq*g*b by linarith only [hcm,hψ]) hMη
  nlinarith only [hN,hq,hf,he,hp,hs,ht]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) (s : IntrinsicMetricPatch.Patch p) (b : Domain) (r : ℝ) (hr : 0<r)
  (hBU : ball b r ⊆ s.U)
local notation "μ" => domainMeasure (ball b r)
local notation "φ" => NestedBallCurvatureCutoff.phi b r hr
local notation "ψ" => NestedBallCurvatureCutoff.psi b r hr
local notation "η" => NestedBallCurvatureCutoff.eta b r hr
local notation "SK" => (CovariantKatoSobolev.scalarConstant : ℝ)
local notation "CGN" => (CovariantSquaredNormGNS.interpolationConstant : ℝ)

def firstEnergy (A : MatrixConnection rank) (χ : Domain → ℝ) : ℝ :=
  ∫ x, χ x^2*firstDensity p A x ∂μ
def secondEnergy (A : MatrixConnection rank) (χ : Domain → ℝ) : ℝ :=
  ∫ x, χ x^2*secondDensity p A x ∂μ
def velocityEnergy (A : MatrixConnection rank) (χ : Domain → ℝ) (P : MatrixConnection rank) : ℝ :=
  ∫ x, χ x^2*MetricOneFormCompactGreen.gradientDensity p A P x ∂μ

include hBU in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem firstCost_eq (A : MatrixConnection rank) (χ : Domain → ℝ) (hχ : tsupport χ ⊆ ball b r) :
    firstCost p s A χ = firstEnergy p b r A χ := by
  unfold firstCost firstEnergy
  rw [weighted_integral_eq_global χ _ (hχ.trans hBU),weighted_integral_eq_global χ _ hχ]

include hBU in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem secondCost_eq (A : MatrixConnection rank) (χ : Domain → ℝ) (hχ : tsupport χ ⊆ ball b r) :
    secondCost p s A χ = secondEnergy p b r A χ := by
  unfold secondCost secondEnergy
  rw [weighted_integral_eq_global χ _ (hχ.trans hBU),weighted_integral_eq_global χ _ hχ]

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem quarticCost_eq (A : MatrixConnection rank) (χ : Domain → ℝ) (hχ : tsupport χ ⊆ ball b r) :
    quarticCost A χ = ∫ x, χ x^2*‖SmoothConnectionGauge.curvatureField A x‖^4 ∂μ :=
  (weighted_integral_eq_global χ _ hχ).symm

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem curvatureCost_eq (A : MatrixConnection rank) (χ : Domain → ℝ) (hχ : tsupport χ ⊆ ball b r) :
    curvatureCost A χ = ∫ x, χ x^2*‖SmoothConnectionGauge.curvatureField A x‖^2 ∂μ :=
  (weighted_integral_eq_global χ _ hχ).symm

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem velocityCost_eq (A : MatrixConnection rank) (χ : Domain → ℝ) (hχ : tsupport χ ⊆ ball b r)
    (P : MatrixConnection rank) : velocityCost p A χ P = velocityEnergy p b r A χ P :=
  (weighted_integral_eq_global χ _ hχ).symm

include hBU in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem annularCost_eq (A : MatrixConnection rank) (χ : Domain → ℝ) (hχ : tsupport χ ⊆ ball b r) :
    annularCost p s A χ = ∫ x, coordinateError p χ A x ∂μ := by
  have h₁ := MetricCurvatureSecondEstimate.error_integral_eq p s A χ (hχ.trans hBU)
  have h₂ : (∫ x, coordinateError p χ A x ∂μ) = ∫ x, coordinateError p χ A x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      MetricCurvatureAnnularEstimate.coordinateError_zero_off p χ A (fun h => hx (hχ h)))
  exact h₁.symm.trans h₂.symm

def psiLower : ℝ := 6*SK^2*MetricIntrinsicCurvatureKatoEstimate.lowerFactor (rank := rank) p s
def etaLower : ℝ :=
  6*SK^2*MetricCurvatureAnnularEstimate.coefficient (rank := rank) p s ψ +
    2*MetricNestedBallQuarticEstimate.errorCost (rank := rank) p s ψ*SK^2*threeFactor p s
def lowerRemainder : ℝ := MetricNestedBallQuarticEstimate.errorCost (rank := rank) p s ψ*SK^2*
  MetricNestedBallQuarticEstimate.errorCost (rank := rank) p s η

theorem psiLower_nonneg : 0≤psiLower (rank := rank) p s :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (MetricIntrinsicCurvatureKatoEstimate.lowerFactor_nonneg p s)
theorem etaLower_nonneg : 0≤etaLower (rank := rank) p s b r hr := by
  have h₁ := MetricCurvatureAnnularEstimate.coefficient_nonneg (rank := rank) p s ψ
  have h₂ := MetricNestedBallQuarticEstimate.errorCost_nonneg (rank := rank) p s ψ
  have h₃ : 0≤threeFactor p s := div_nonneg (pow_nonneg s.traceBound_pos.le 3) s.densityLower_pos.le
  unfold etaLower
  positivity
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem lowerRemainder_nonneg : 0≤lowerRemainder (rank := rank) p s b r hr :=
  mul_nonneg (mul_nonneg (MetricNestedBallQuarticEstimate.errorCost_nonneg p s ψ) (sq_nonneg _))
    (MetricNestedBallQuarticEstimate.errorCost_nonneg p s η)

def lowerConstant : ℝ := firstConstant (rank := rank) p s +
  (quarticConstant p s*CGN^2*psiLower (rank := rank) p s+
    annularConstant p s*MetricCurvatureAnnularEstimate.coefficient (rank := rank) p s φ)+
      quarticConstant p s*CGN^2*etaLower (rank := rank) p s b r hr
def remainder : ℝ := quarticConstant p s*CGN^2*lowerRemainder (rank := rank) p s b r hr+
  curvatureConstant (rank := rank) p s

theorem lowerConstant_nonneg : 0≤lowerConstant (rank := rank) p s b r hr := by
  have hc := MetricCurvatureSecondEstimate.constants_nonneg (rank := rank) p s
  have hQ := hc.2.1
  have hM := hc.2.2.2.1
  have hA := hc.2.2.2.2
  have hψ := psiLower_nonneg (rank := rank) p s
  have hη := etaLower_nonneg (rank := rank) p s b r hr
  have hφ := MetricCurvatureAnnularEstimate.coefficient_nonneg (rank := rank) p s φ
  unfold lowerConstant
  positivity
theorem remainder_nonneg : 0≤remainder (rank := rank) p s b r hr := by
  have hc := MetricCurvatureSecondEstimate.constants_nonneg (rank := rank) p s
  have hQ := hc.2.1
  have hF := hc.2.2.1
  have hR := lowerRemainder_nonneg (rank := rank) p s b r hr
  unfold remainder
  positivity

include hBU in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem firstEnergy_nonneg (A : MatrixConnection rank) (χ : Domain → ℝ) :
    0≤firstEnergy p b r A χ := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact mul_nonneg (sq_nonneg _) (MetricCurvatureAnnularEstimate.firstDensity_nonneg p s (s.patch_compact (hBU hx)) A)

variable (A : MatrixConnection rank)
  (hA : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x n) (ball b r))
  (Fq : Lp (TensorFiber rank) 2 (domainMeasure (Metric.ball b r)))

include hBU hA in
theorem lowerCost_le (hnorm : ‖Fq‖≤1) :
    MetricNestedBallQuarticEstimate.lowerCost p s b r hr A Fq ≤
      psiLower (rank := rank) p s*firstEnergy p b r A ψ +
        etaLower (rank := rank) p s b r hr*firstEnergy p b r A η +
          lowerRemainder (rank := rank) p s b r hr := by
  have hAnn := MetricNestedBallAnnularEstimate.psi_error_le_eta p s b r hr hBU A hA
  have hz : ‖Fq‖^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg Fq) hnorm 2
  have hE := mul_le_mul_of_nonneg_left hAnn (mul_nonneg (show (0 : ℝ)≤6 by norm_num) (sq_nonneg SK))
  have hR := mul_le_mul_of_nonneg_left hz (lowerRemainder_nonneg (rank := rank) p s b r hr)
  have heq : MetricNestedBallQuarticEstimate.lowerCost p s b r hr A Fq =
      6*SK^2*(∫ x,coordinateError p ψ A x ∂μ)+psiLower (rank := rank) p s*firstEnergy p b r A ψ+
        2*MetricNestedBallQuarticEstimate.errorCost (rank := rank) p s ψ*SK^2*threeFactor p s*firstEnergy p b r A η+
          lowerRemainder (rank := rank) p s b r hr*‖Fq‖^2 := by
    unfold MetricNestedBallQuarticEstimate.lowerCost psiLower firstEnergy lowerRemainder
    ring
  rw [heq]
  change 6*SK^2*(∫ x,coordinateError p ψ A x ∂μ) ≤
    6*SK^2*(MetricCurvatureAnnularEstimate.coefficient (rank := rank) p s ψ*firstEnergy p b r A η) at hE
  unfold etaLower
  nlinarith only [hE,hR]

include hBU hA in
theorem quartic_le (G : ClosedMatrixGroup rank) (hLie : ∀ x∈ball b r,∀ n,A x n∈G.lie)
    (hFq : Fq =ᵐ[μ] SmoothConnectionGauge.curvatureField A) (hnorm : ‖Fq‖≤1) :
    (∫ x, φ x^2*‖SmoothConnectionGauge.curvatureField A x‖^4 ∂μ) ≤
      MetricNestedBallQuarticEstimate.leadingConstant p s*‖Fq‖^2*secondEnergy p b r A ψ +
        CGN^2*(psiLower (rank := rank) p s*firstEnergy p b r A ψ+
          etaLower (rank := rank) p s b r hr*firstEnergy p b r A η+lowerRemainder (rank := rank) p s b r hr) := by
  have hQ := MetricNestedBallQuarticEstimate.integral_quartic_le p s b r hr hBU A hA G hLie Fq hFq
  have hL := lowerCost_le p s b r hr hBU A hA Fq hnorm
  have h0 : 0≤psiLower (rank := rank) p s*firstEnergy p b r A ψ+
      etaLower (rank := rank) p s b r hr*firstEnergy p b r A η+lowerRemainder (rank := rank) p s b r hr :=
    add_nonneg (add_nonneg (mul_nonneg (psiLower_nonneg p s) (firstEnergy_nonneg p s b r hBU A ψ))
      (mul_nonneg (etaLower_nonneg p s b r hr) (firstEnergy_nonneg p s b r hBU A η))) (lowerRemainder_nonneg p s b r hr)
  have hz : ‖Fq‖^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg Fq) hnorm 2
  have h1 := mul_le_mul_of_nonneg_left hL (mul_nonneg (sq_nonneg CGN) (sq_nonneg ‖Fq‖))
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz h0) (sq_nonneg CGN)
  have h2' : CGN^2*‖Fq‖^2*(psiLower (rank := rank) p s*firstEnergy p b r A ψ+
      etaLower (rank := rank) p s b r hr*firstEnergy p b r A η+lowerRemainder (rank := rank) p s b r hr) ≤
        CGN^2*(psiLower (rank := rank) p s*firstEnergy p b r A ψ+
          etaLower (rank := rank) p s b r hr*firstEnergy p b r A η+lowerRemainder (rank := rank) p s b r hr) := by
    simpa only [mul_assoc,one_mul] using h2
  exact hQ.trans (add_le_add_right (h1.trans h2') _)

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem curvature_integral_le_norm_sq
    (hFq : Fq =ᵐ[μ] SmoothConnectionGauge.curvatureField A) :
    (∫ x, φ x^2*‖SmoothConnectionGauge.curvatureField A x‖^2 ∂μ)≤‖Fq‖^2 := by
  have hiQ : Integrable (fun x => ‖Fq x‖^2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) Fq Fq
  have he : (fun x => ‖Fq x‖^2)=ᵐ[μ] fun x => ‖SmoothConnectionGauge.curvatureField A x‖^2 := by
    filter_upwards [hFq] with x hx
    rw [hx]
  have hiF := hiQ.congr he
  have hb (x : Domain) : φ x^2*‖SmoothConnectionGauge.curvatureField A x‖^2≤
      ‖SmoothConnectionGauge.curvatureField A x‖^2 := by
    have hp : φ x^2≤1 := by nlinarith [(φ).nonneg (x := x),(φ).le_one (x := x)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (sq_nonneg ‖SmoothConnectionGauge.curvatureField A x‖)
  have hm : AEStronglyMeasurable (fun x => φ x^2*‖SmoothConnectionGauge.curvatureField A x‖^2) μ :=
    ((φ).continuous.pow 2).aestronglyMeasurable.mul hiF.aestronglyMeasurable
  have hiφ : Integrable (fun x => φ x^2*‖SmoothConnectionGauge.curvatureField A x‖^2) μ :=
    hiF.mono' hm (Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hb x))
  calc
    _ ≤ ∫ x, ‖SmoothConnectionGauge.curvatureField A x‖^2 ∂μ := integral_mono hiφ hiF hb
    _ = ∫ x, ‖Fq x‖^2 ∂μ := integral_congr_ae he.symm
    _ = _ := (HilbertArrayLp.norm_sq_eq_integral μ Fq).symm

end
end YangMillsUniqueness.Geometry.MetricNestedBallSecondEstimate

namespace YangMillsUniqueness.Geometry.FixedRoughSmoothNestedBallSecondEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open MetricCurvatureSecondNormComparison MetricCurvatureSecondEstimate MetricNestedBallSecondEstimate
open JointSmoothCurvatureTimeVariation
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x∈G.carrier)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K⊆V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 j) (Ioo 0 T×ˢV))
  (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hLie : ∀ t∈Ioo 0 T,∀ x∈V,∀ j,B t x j∈G.lie)
  (hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.valueField (B t))
  (b : Domain) (r : ℝ) (hr : 0<r) (hBU : ball b r⊆(CompactBundleCover.patches i).U)
local notation "s" => CompactBundleCover.patches i
local notation "p" => CompactBundleCover.centers i
local notation "φ" => NestedBallCurvatureCutoff.phi b r hr
local notation "ψ" => NestedBallCurvatureCutoff.psi b r hr
local notation "η" => NestedBallCurvatureCutoff.eta b r hr
local notation "Fw" => fun t => MetricPatchSubdomain.mapLp s isOpen_ball hBU 2
  (MetricRoughGaugeLocalEquation.localCurvature G c i S hG (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))

include hV hKV hB hw hLie hImage hBU in
/-- Literal same-ball nested-cutoff second-curvature estimate. The
native-curvature highest coefficient is exact and is not absorbed. -/
theorem source_nested_second_le (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T)
    (hsmall : ‖Fw t‖≤CutoffVelocityAbsorptionConstants.curvatureThreshold (rank := rank) p s)
    (hnorm : ‖Fw t‖≤1) :
    secondEnergy p b r (B t) φ ≤
      velocityConstant p s*velocityEnergy p b r (B t) φ (velocity B t) +
        (quarticConstant p s*MetricNestedBallQuarticEstimate.leadingConstant p s)*‖Fw t‖^2*secondEnergy p b r (B t) ψ +
          lowerConstant (rank := rank) p s b r hr*
            (firstEnergy p b r (B t) φ+firstEnergy p b r (B t) ψ+firstEnergy p b r (B t) η)+
              remainder (rank := rank) p s b r hr := by
  have hA (a : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B t x a) (ball b r) :=
    (JointSmoothSourceVelocity.spatial_smooth B hB ht a).mono (hBU.trans ((s).patch_compact.trans hKV))
  have hL : ∀ x∈ball b r,∀ n,B t x n∈G.lie :=
    fun x hx n => hLie t ht x (hKV ((s).patch_compact (hBU hx))) n
  have hFq : Fw t =ᵐ[domainMeasure (ball b r)] SmoothConnectionGauge.curvatureField (B t) :=
    (MetricPatchSubdomain.mapLp_ae s isOpen_ball hBU 2 _).trans
      (ae_restrict_of_ae_restrict_of_subset hBU (ActualSourceCurvatureReaction.native_curvature_ae
        G c i S D hG u hV hKV B hB hw hImage ht))
  have hsφ := NestedBallCurvatureCutoff.phi_support_ball b r hr
  have hQ := MetricNestedBallSecondEstimate.quartic_le p s b r hr hBU (B t) hA (Fw t) G hL hFq hnorm
  have hF := (MetricNestedBallSecondEstimate.curvature_integral_le_norm_sq b r hr (B t) (Fw t) hFq).trans
    (show ‖Fw t‖^2≤1 by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
  have hE := MetricNestedBallAnnularEstimate.phi_error_le_psi p s b r hr hBU (B t) hA
  have hN := FixedRoughSmoothCurvatureSecondEstimate.source_second_le G c i S D hG u hV hKV B hB hw hLie hImage
    φ (φ).contDiff (φ).hasCompactSupport isOpen_ball hBU hsφ hT ht hsmall
  rw [secondCost_eq p s b r hBU (B t) φ hsφ,velocityCost_eq p b r (B t) φ hsφ (velocity B t),
    quarticCost_eq b r (B t) φ hsφ,curvatureCost_eq b r (B t) φ hsφ,
    firstCost_eq p s b r hBU (B t) φ hsφ,annularCost_eq p s b r hBU (B t) φ hsφ] at hN
  have hc := MetricCurvatureSecondEstimate.constants_nonneg (rank := rank) p s
  have h := assemble_single_ball hN hQ hF hE hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
    (sq_nonneg (CovariantSquaredNormGNS.interpolationConstant : ℝ))
    (psiLower_nonneg p s) (etaLower_nonneg p s b r hr) (MetricCurvatureAnnularEstimate.coefficient_nonneg p s φ)
    (firstEnergy_nonneg p s b r hBU (B t) φ) (firstEnergy_nonneg p s b r hBU (B t) ψ)
    (firstEnergy_nonneg p s b r hBU (B t) η)
  exact h

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothNestedBallSecondEstimate
