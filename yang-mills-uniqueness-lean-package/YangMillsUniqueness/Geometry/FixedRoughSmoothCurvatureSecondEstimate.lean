import YangMillsUniqueness.Geometry.MetricCurvatureDerivativeCutoffBounds

/-! Actual static full-curvature Hessian control for the same fixed-frame
smooth source, with the genuine quartic and annular remainders retained. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureSecondEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open MetricCurvatureDerivativeHodgeData MetricCurvatureNoether MetricChristoffelCurvature
open MetricOneFormWeitzenbock MetricOneFormCompactGreen MetricOneFormHodgeEnergy
open MetricCurvatureDerivativeHodgeBounds MetricCurvatureDerivativeCutoffHodge MetricCurvatureDerivativeCutoffBounds
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ}

theorem integral_five_le (F f₁ f₂ f₃ f₄ f₅ : Domain → ℝ) (a b c d e : ℝ)
    (hF : Integrable F volume) (h₁ : Integrable f₁ volume) (h₂ : Integrable f₂ volume)
    (h₃ : Integrable f₃ volume) (h₄ : Integrable f₄ volume) (h₅ : Integrable f₅ volume)
    (h : ∀ x, F x ≤ a*f₁ x+b*f₂ x+c*f₃ x+d*f₄ x+e*f₅ x) :
    (∫ x, F x) ≤ a*(∫ x, f₁ x)+b*(∫ x, f₂ x)+c*(∫ x, f₃ x)+d*(∫ x, f₄ x)+e*(∫ x, f₅ x) := by
  have ha := h₁.const_mul a
  have hb := h₂.const_mul b
  have hc := h₃.const_mul c
  have hd := h₄.const_mul d
  have he := h₅.const_mul e
  have h12 : Integrable (fun x => a*f₁ x+b*f₂ x) volume := ha.add hb
  have h123 : Integrable (fun x => a*f₁ x+b*f₂ x+c*f₃ x) volume := h12.add hc
  have h1234 : Integrable (fun x => a*f₁ x+b*f₂ x+c*f₃ x+d*f₄ x) volume := h123.add hd
  calc
    _ ≤ ∫ x, a*f₁ x+b*f₂ x+c*f₃ x+d*f₄ x+e*f₅ x :=
      integral_mono_ae hF ((((ha.add hb).add hc).add hd).add he) (Eventually.of_forall h)
    _ = _ := by
      rw [integral_add h1234 he,
        integral_add h123 hd, integral_add h12 hc, integral_add ha hb,
        integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul]

theorem integral_four_le (F f₁ f₂ f₃ f₄ : Domain → ℝ) (a b c d : ℝ)
    (hF : Integrable F volume) (h₁ : Integrable f₁ volume) (h₂ : Integrable f₂ volume)
    (h₃ : Integrable f₃ volume) (h₄ : Integrable f₄ volume)
    (h : ∀ x, F x ≤ a*f₁ x+b*f₂ x+c*f₃ x+d*f₄ x) :
    (∫ x, F x) ≤ a*(∫ x, f₁ x)+b*(∫ x, f₂ x)+c*(∫ x, f₃ x)+d*(∫ x, f₄ x) := by
  simpa only [zero_mul,add_zero,integral_zero] using integral_five_le F f₁ f₂ f₃ f₄ (fun _ => 0) a b c d 0
    hF h₁ h₂ h₃ h₄ (integrable_zero _ _ _) (by simpa only [zero_mul,add_zero] using h)

theorem assemble {N H C D Q F R E L CH CE CL eQ eF eR eE dD dQ dF dR dE cR : ℝ}
    (hN : N ≤ 2*CH*H+2*CH*C+CE*E+CL*L)
    (hH : H ≤ eQ*Q+eF*F+eR*R+eE*E)
    (hC : C ≤ dD*D+dQ*Q+dF*F+dR*R+dE*E) (hR : R ≤ cR*L)
    (hCH : 0 ≤ 2*CH) (hcR : 0 ≤ 2*CH*(eR+dR)) :
    N ≤ (2*CH*dD)*D + (2*CH*(eQ+dQ))*Q + (2*CH*(eF+dF))*F +
      (2*CH*(eR+dR)*cR+CL)*L + (2*CH*(eE+dE)+CE)*E := by
  have hh := mul_le_mul_of_nonneg_left hH hCH
  have hc := mul_le_mul_of_nonneg_left hC hCH
  have hr := mul_le_mul_of_nonneg_left hR hcR
  nlinarith only [hN,hh,hc,hr]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) (s : IntrinsicMetricPatch.Patch p)

def velocityConstant : ℝ := 64*MetricCurvatureSecondNormComparison.cutoffHodgeConstant p s*
  s.densityUpper*MetricCutoffCovariantGradient.twoFactor p s
def quarticConstant : ℝ := 2*MetricCurvatureSecondNormComparison.cutoffHodgeConstant p s*
  (6144*twoUpper p s+2048*s.densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2)
def curvatureConstant : ℝ := 2*MetricCurvatureSecondNormComparison.cutoffHodgeConstant p s*
  (1536*twoUpper p s*(backgroundTotal (rank := rank) p s)^2+
    512*s.densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*(backgroundTotal (rank := rank) p s)^2)
def firstConstant : ℝ := 2*MetricCurvatureSecondNormComparison.cutoffHodgeConstant p s*
  (196608*twoUpper p s*(NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2+
    8192*s.densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*
      (NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2)*MetricCurvatureSecondNormComparison.threeFactor p s+
        (MetricCurvatureSecondNormComparison.cutoffLowerConstant (rank := rank) p s+
          MetricCurvatureSecondNormComparison.cutoffHodgeConstant p s*lowerEnergyConstant (rank := rank) p s*valueComparison p s)
def annularConstant : ℝ := 2*MetricCurvatureSecondNormComparison.cutoffHodgeConstant p s*
  (3*twoUpper p s+2*s.densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2)+
    MetricCurvatureSecondNormComparison.cutoffErrorConstant p s

theorem hodgeConstant_nonneg : 0 ≤ MetricCurvatureSecondNormComparison.cutoffHodgeConstant p s := by
  have hd := s.densityUpper_pos
  have hi := s.inverseTraceBound_pos
  have hl := s.densityLower_pos
  unfold MetricCurvatureSecondNormComparison.cutoffHodgeConstant MetricCurvatureSecondNormComparison.fourFactor
    MetricCutoffCovariantGradient.twoFactor
  positivity

theorem constants_nonneg : 0 ≤ velocityConstant p s ∧ 0 ≤ quarticConstant p s ∧
    0 ≤ curvatureConstant (rank := rank) p s ∧ 0 ≤ firstConstant (rank := rank) p s ∧
      0 ≤ annularConstant p s := by
  have hH := hodgeConstant_nonneg p s
  have hT2 := twoUpper_nonneg p s
  have hd := s.densityUpper_pos
  have hi := s.inverseTraceBound_pos
  have hCtwo := MetricCutoffCovariantGradient.twoFactor_nonneg p s
  have hCthree : 0 ≤ MetricCurvatureSecondNormComparison.threeFactor p s :=
    div_nonneg (pow_nonneg s.traceBound_pos.le 3) s.densityLower_pos.le
  have hLE := lowerEnergyConstant_nonneg (rank := rank) p s
  have hVC : 0 ≤ valueComparison p s := mul_nonneg (oneUpper_nonneg p s) hCthree
  have hCL : 0 ≤ MetricCurvatureSecondNormComparison.cutoffLowerConstant (rank := rank) p s := by
    unfold MetricCurvatureSecondNormComparison.cutoffLowerConstant MetricCurvatureSecondNormComparison.fourFactor
      MetricCurvatureSecondNormComparison.gammaSquare
    positivity
  have hCE : 0 ≤ MetricCurvatureSecondNormComparison.cutoffErrorConstant p s := by
    unfold MetricCurvatureSecondNormComparison.cutoffErrorConstant MetricCurvatureSecondNormComparison.fourFactor
    positivity
  exact ⟨by unfold velocityConstant; positivity, by unfold quarticConstant; positivity,
    by unfold curvatureConstant; positivity, by unfold firstConstant; positivity,
    by unfold annularConstant; positivity⟩

def staticConstant : ℝ := 1+velocityConstant p s+quarticConstant p s+curvatureConstant (rank := rank) p s+
  firstConstant (rank := rank) p s+annularConstant p s

theorem staticConstant_pos : 0 < staticConstant (rank := rank) p s := by
  have h := constants_nonneg (rank := rank) p s
  unfold staticConstant
  linarith only [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]

variable (A : MatrixConnection rank) (φ : Domain → ℝ)
def velocityCost (P : MatrixConnection rank) : ℝ := ∫ x, φ x^2*gradientDensity p A P x
def quarticCost : ℝ := ∫ x, φ x^2*‖SmoothConnectionGauge.curvatureField A x‖^4
def curvatureCost : ℝ := ∫ x, φ x^2*‖SmoothConnectionGauge.curvatureField A x‖^2
def rawFirstCost : ℝ := ∫ x, φ x^2*MetricCurvatureSecondNormComparison.firstRaw p A x
def firstCost : ℝ := ∫ x, φ x^2*MetricCurvatureSecondNormComparison.firstDensity p A x ∂domainMeasure s.U
def annularCost : ℝ := ∫ x, MetricCurvatureSecondNormComparison.coordinateError p φ A x ∂domainMeasure s.U
def secondCost : ℝ := ∫ x, φ x^2*MetricCurvatureSecondNormComparison.secondDensity p A x ∂domainMeasure s.U

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem error_zero_off (hs : tsupport φ ⊆ s.U) {x : Domain} (hx : x ∉ s.U) :
    MetricCurvatureSecondNormComparison.coordinateError p φ A x = 0 := by
  have hn : x ∉ tsupport φ := fun h => hx (hs h)
  simp only [MetricCurvatureSecondNormComparison.coordinateError,testDerivative,
    fderiv_of_notMem_tsupport ℝ hn,zero_apply,zero_pow (by norm_num : 2≠0),
      Finset.sum_const_zero,zero_mul]

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem compact_density_zero_off (hs : tsupport φ ⊆ s.U) {x : Domain} (hx : x ∉ s.U) :
    exteriorDensitySum p A φ x = 0 ∧ codifferentialDensitySum p A φ x = 0 := by
  have hn : x ∉ tsupport φ := fun h => hx (hs h)
  have hcomp (i j n : Fin 4) : tsupport (fun y => MetricCurvatureSecondNormComparison.cutoffField p φ A i j y n) ⊆ tsupport φ :=
    (MetricOneFormHodgeCoercivity.component_support (cutoffArray p A φ i j) n).trans (cutoffArray_support p A φ i j)
  have hExt (i j m n : Fin 4) : exterior A (MetricCurvatureSecondNormComparison.cutoffField p φ A i j) x m n = 0 :=
    MetricOneFormHodgeEnergy.exterior_zero_off A _ (hcomp i j) hn m n
  have hD (i j m n : Fin 4) : oneDerivative (metric p) A (MetricCurvatureSecondNormComparison.cutoffField p φ A i j) x m n = 0 :=
    oneDerivative_zero_off (metric p) A _ (hcomp i j) hn m n
  constructor
  · simp only [exteriorDensitySum,exteriorDensity,ManifoldIntrinsicEnergy.tensorNormSq,hExt,inner_zero_left,
      mul_zero,Finset.sum_const_zero]
  · simp only [codifferentialDensitySum,codifferentialDensity,oneCodifferential,hD,smul_zero,
      Finset.sum_const_zero,neg_zero,norm_zero,zero_pow (by norm_num : 2≠0),mul_zero]

theorem cost_integrabilities (hA : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x n) s.U)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) (hs : tsupport φ ⊆ s.U)
    (P : MatrixConnection rank) (hP : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => P x n) s.U) :
    Integrable (fun x => φ x^2*gradientDensity p A P x) volume ∧
      Integrable (fun x => φ x^2*‖SmoothConnectionGauge.curvatureField A x‖^4) volume ∧
        Integrable (fun x => φ x^2*‖SmoothConnectionGauge.curvatureField A x‖^2) volume ∧
          Integrable (fun x => φ x^2*MetricCurvatureSecondNormComparison.firstRaw p A x) volume ∧
            Integrable (MetricCurvatureSecondNormComparison.coordinateError p φ A) volume := by
  have hF : ContinuousOn (SmoothConnectionGauge.curvatureField A) s.U := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply (PiLp.continuous_toLp 2 _).continuousAt.comp
    apply continuousAt_pi.mpr
    intro i
    apply (PiLp.continuous_toLp 2 _).continuousAt.comp
    apply continuousAt_pi.mpr
    intro j
    exact (curvature_smoothAt A (fun n => (hA n).contDiffAt (s.open_patch.mem_nhds hx)) i j).continuousAt
  have hErr : IntegrableOn (MetricCurvatureSecondNormComparison.coordinateError p φ A) s.U volume :=
    MetricCurvatureSecondNormComparison.coordinateError_integrable p s A hA φ hφ hcφ hs
  exact ⟨cutoff_gradient_integrable p s.open_patch s.patch_target A P hA hP φ hφ hcφ hs,
    compact_weighted_integrable s.open_patch φ hφ.continuous hcφ hs _ (hF.norm.pow 4),
    compact_weighted_integrable s.open_patch φ hφ.continuous hcφ hs _ (hF.norm.pow 2),
    compact_weighted_integrable s.open_patch φ hφ.continuous hcφ hs _ (MetricCurvatureSecondNormComparison.firstRaw_continuousOn p s A hA),
    hErr.integrable_of_forall_notMem_eq_zero (fun _x hx => error_zero_off p s A φ hs hx)⟩

theorem rawFirstCost_le (hA : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x n) s.U)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) (hs : tsupport φ ⊆ s.U) :
    rawFirstCost p A φ ≤ MetricCurvatureSecondNormComparison.threeFactor p s * firstCost p s A φ := by
  have hiRaw := compact_weighted_integrable s.open_patch φ hφ.continuous hcφ hs _
    (MetricCurvatureSecondNormComparison.firstRaw_continuousOn p s A hA)
  have hiFirst := MetricCurvatureSecondNormComparison.firstDensity_integrable p s A hA φ hφ hcφ hs
  have he : (∫ x, φ x^2*MetricCurvatureSecondNormComparison.firstRaw p A x ∂domainMeasure s.U) = rawFirstCost p A φ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),zero_pow (by norm_num : 2≠0),zero_mul])
  rw [← he]
  calc
    _ ≤ ∫ x, MetricCurvatureSecondNormComparison.threeFactor p s *
        (φ x^2*MetricCurvatureSecondNormComparison.firstDensity p A x) ∂domainMeasure s.U :=
      integral_mono_ae hiRaw.restrict (hiFirst.const_mul _) (by
        filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with x hx
        exact (mul_le_mul_of_nonneg_left (MetricCurvatureSecondNormComparison.firstRaw_le p s (s.patch_compact hx) A)
          (sq_nonneg (φ x))).trans_eq (by ring))
    _ = _ := integral_const_mul _ _

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem error_integral_eq (hs : tsupport φ ⊆ s.U) :
    (∫ x, MetricCurvatureSecondNormComparison.coordinateError p φ A x) = annularCost p s A φ := by
  unfold annularCost
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun _x hx => error_zero_off p s A φ hs hx)

end
end YangMillsUniqueness.Geometry.MetricCurvatureSecondEstimate

namespace YangMillsUniqueness.Geometry.FixedRoughSmoothCurvatureSecondEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open MetricCurvatureDerivativeHodgeData MetricCurvatureNoether MetricCurvatureSecondTrace
open MetricOneFormWeitzenbock MetricOneFormCompactGreen MetricCurvatureDerivativeHodgeBounds
open MetricCurvatureDerivativeCutoffHodge MetricCurvatureDerivativeCutoffBounds MetricCurvatureSecondEstimate
open JointSmoothCurvatureTimeVariation
open scoped Bundle Topology ENNReal ContDiff BigOperators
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
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x ∈ G.carrier)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K ⊆ V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × Domain => B z.1 z.2 j) (Ioo 0 T ×ˢ V))
  (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hLie : ∀ t ∈ Ioo 0 T, ∀ x ∈ V, ∀ j, B t x j ∈ G.lie)
  (hImage : ∀ t ∈ Ioo 0 T, MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.valueField (B t))
  (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
  {W : Set Domain} (hW : IsOpen W) (hWU : W ⊆ (CompactBundleCover.patches i).U) (hφW : tsupport φ ⊆ W)
local notation "s" => CompactBundleCover.patches i
local notation "p" => CompactBundleCover.centers i
local notation "Fw" => fun t => MetricPatchSubdomain.mapLp s hW hWU 2
  (MetricRoughGaugeLocalEquation.localCurvature G c i S hG (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))

include hV hKV hB hLie hφ hcφ in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem source_exterior_integral_le (hs : tsupport φ ⊆ (s).U) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (∫ x, exteriorDensitySum p (B t) φ x) ≤
      (6144*twoUpper p s)*quarticCost (B t) φ +
        (1536*twoUpper p s*(backgroundTotal (rank := rank) p s)^2)*curvatureCost (B t) φ +
          (196608*twoUpper p s*(NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2)*rawFirstCost p (B t) φ +
            (3*twoUpper p s)*annularCost p s (B t) φ := by
  have hA (a : Fin 4) := JointSmoothSourceVelocity.spatial_smooth B hB ht a
  have hAlocal (a : Fin 4) := (hA a).mono ((s).patch_compact.trans hKV)
  have hskew : ∀ x ∈ (s).U, ∀ n, (B t x n).transpose = -B t x n :=
    fun x hx n => G.lie_skew (hLie t ht x (hKV ((s).patch_compact hx)) n)
  have hi := cost_integrabilities p s (B t) φ hAlocal hφ hcφ hs (fun _ _ => 0) (fun _ => contDiffOn_const)
  have hiH := compact_integrabilities p s hV hKV (B t) hA φ hφ hcφ hs hskew
  have hiExt : Integrable (exteriorDensitySum p (B t) φ) volume :=
    integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => (hiH a b).2.1))
  have hext (x : Domain) : exteriorDensitySum p (B t) φ x ≤
      (6144*twoUpper p s)*(φ x^2*‖SmoothConnectionGauge.curvatureField (B t) x‖^4) +
        (1536*twoUpper p s*(backgroundTotal (rank := rank) p s)^2)*(φ x^2*‖SmoothConnectionGauge.curvatureField (B t) x‖^2) +
          (196608*twoUpper p s*(NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2)*
            (φ x^2*MetricCurvatureSecondNormComparison.firstRaw p (B t) x) +
              (3*twoUpper p s)*MetricCurvatureSecondNormComparison.coordinateError p φ (B t) x := by
    by_cases hx : x ∈ (s).U
    · exact exteriorDensitySum_le p s (B t) φ hx (hφ.differentiable (by simp) x)
        (fun a => (hA a).contDiffAt (hV.mem_nhds (hKV ((s).patch_compact hx))))
    · rw [(compact_density_zero_off p s (B t) φ hs hx).1]
      simp only [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),zero_pow (by norm_num : 2≠0),
        zero_mul,mul_zero,error_zero_off p s (B t) φ hs hx,add_zero,le_refl]
  have h := integral_four_le _ _ _ _ _ _ _ _ _ hiExt hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2 hext
  rw [error_integral_eq p s (B t) φ hs] at h
  exact h

include hV hKV hB hw hLie hImage hφ hcφ in
theorem source_codifferential_integral_le (hs : tsupport φ ⊆ (s).U) (hT : 0 < T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (∫ x, codifferentialDensitySum p (B t) φ x) ≤
      (32*(s).densityUpper*MetricCutoffCovariantGradient.twoFactor p s)*velocityCost p (B t) φ (velocity B t) +
        (2048*(s).densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2)*quarticCost (B t) φ +
          (512*(s).densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*
            (backgroundTotal (rank := rank) p s)^2)*curvatureCost (B t) φ +
              (8192*(s).densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*
                (NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2)*rawFirstCost p (B t) φ +
                  (2*(s).densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2)*annularCost p s (B t) φ := by
  have hA (a : Fin 4) := JointSmoothSourceVelocity.spatial_smooth B hB ht a
  have hAlocal (a : Fin 4) := (hA a).mono ((s).patch_compact.trans hKV)
  have hP (a : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => velocity B t x a) (s).U :=
    fun x hx => (FixedRoughSmoothVelocityEvolution.velocity_spatial_contDiffAt hV B hB ht
      (hKV ((s).patch_compact hx)) a).contDiffWithinAt
  have hskew : ∀ x ∈ (s).U, ∀ n, (B t x n).transpose = -B t x n :=
    fun x hx n => G.lie_skew (hLie t ht x (hKV ((s).patch_compact hx)) n)
  have hi := cost_integrabilities p s (B t) φ hAlocal hφ hcφ hs (velocity B t) hP
  have hiH := compact_integrabilities p s hV hKV (B t) hA φ hφ hcφ hs hskew
  have hiCod : Integrable (codifferentialDensitySum p (B t) φ) volume :=
    integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => (hiH a b).2.2.1))
  have hcod (x : Domain) : codifferentialDensitySum p (B t) φ x ≤
      (32*(s).densityUpper*MetricCutoffCovariantGradient.twoFactor p s)*
        (φ x^2*gradientDensity p (B t) (velocity B t) x) +
          (2048*(s).densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2)*
            (φ x^2*‖SmoothConnectionGauge.curvatureField (B t) x‖^4) +
              (512*(s).densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*
                (backgroundTotal (rank := rank) p s)^2)*(φ x^2*‖SmoothConnectionGauge.curvatureField (B t) x‖^2) +
                  (8192*(s).densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*
                    (NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2)*
                      (φ x^2*MetricCurvatureSecondNormComparison.firstRaw p (B t) x) +
                        (2*(s).densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2)*
                          MetricCurvatureSecondNormComparison.coordinateError p φ (B t) x := by
    by_cases hx : x ∈ (s).U
    · exact FixedRoughSmoothCurvatureDerivativeCutoffBounds.source_codifferentialDensitySum_le G c i S D hG u hV hKV B hB
        hw hLie hImage φ hT ht hx (hφ.differentiable (by simp) x)
    · rw [(compact_density_zero_off p s (B t) φ hs hx).2]
      simp only [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),zero_pow (by norm_num : 2≠0),
        zero_mul,mul_zero,error_zero_off p s (B t) φ hs hx,add_zero,le_refl]
  have h := integral_five_le _ _ _ _ _ _ _ _ _ _ _ hiCod hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2 hcod
  rw [error_integral_eq p s (B t) φ hs] at h
  exact h

include hV hKV hB hw hLie hImage hφ hcφ hW hWU hφW in
/-- Genuine static full-Hessian estimate for the actual same source.
The curvature quartic retains the literal square of the Hodge cutoff. -/
theorem source_second_le (hT : 0 < T) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hsmall : ‖Fw t‖ ≤ CutoffVelocityAbsorptionConstants.curvatureThreshold (rank := rank) p s) :
    secondCost p s (B t) φ ≤
      velocityConstant p s * velocityCost p (B t) φ (velocity B t) +
        quarticConstant p s * quarticCost (B t) φ +
          curvatureConstant (rank := rank) p s * curvatureCost (B t) φ +
            firstConstant (rank := rank) p s * firstCost p s (B t) φ +
              annularConstant p s * annularCost p s (B t) φ := by
  have hs : tsupport φ ⊆ (s).U := hφW.trans hWU
  have hA (a : Fin 4) := JointSmoothSourceVelocity.spatial_smooth B hB ht a
  have hAlocal (a : Fin 4) := (hA a).mono ((s).patch_compact.trans hKV)
  have hskew : ∀ x ∈ (s).U, ∀ n, (B t x n).transpose = -B t x n :=
    fun x hx n => G.lie_skew (hLie t ht x (hKV ((s).patch_compact hx)) n)
  have hFq : Fw t =ᵐ[domainMeasure W] SmoothConnectionGauge.curvatureField (B t) :=
    (MetricPatchSubdomain.mapLp_ae s hW hWU 2 _).trans
      (ae_restrict_of_ae_restrict_of_subset hWU (ActualSourceCurvatureReaction.native_curvature_ae
        G c i S D hG u hV hKV B hB hw hImage ht))
  have hExt := source_exterior_integral_le G c i hV hKV B hB hLie φ hφ hcφ hs ht
  have hCod := source_codifferential_integral_le G c i S D hG u hV hKV B hB hw hLie hImage φ hφ hcφ hs hT ht
  have hRaw := rawFirstCost_le p s (B t) φ hAlocal hφ hcφ hs
  have hN := cutoff_second_le_curldiv p s hV hKV (B t) hA φ hφ hcφ hs hW hWU hφW (Fw t) hFq hskew hsmall
  have hCH := hodgeConstant_nonneg p s
  have hT2 := twoUpper_nonneg p s
  have hd := (s).densityUpper_pos
  have hCR : 0 ≤ 2*MetricCurvatureSecondNormComparison.cutoffHodgeConstant p s *
      (196608*twoUpper p s*(NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2 +
        8192*(s).densityUpper*(MetricSourceCurvatureReactionEstimate.inverseTotal s)^2*
          (NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s)^2) := by positivity
  have h := assemble hN hExt hCod hRaw (mul_nonneg (show (0 : ℝ)≤2 by norm_num) hCH) hCR
  convert h using 1
  all_goals dsimp only [velocityConstant,quarticConstant,curvatureConstant,firstConstant,annularConstant,
    secondCost,velocityCost,quarticCost,curvatureCost,rawFirstCost,firstCost,annularCost]
  ring

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothCurvatureSecondEstimate
