import YangMillsUniqueness.Geometry.MetricCodifferentialFluxIdentity
import YangMillsUniqueness.Geometry.FixedRoughSmoothSourceEquation
import YangMillsUniqueness.Geometry.MetricFluxForcingIdentification
import YangMillsUniqueness.Geometry.MetricOneFormFluxCoefficients
import YangMillsUniqueness.Gauge.CompactOpenSmoothConnection
import YangMillsUniqueness.Spatial.OpenWeakGradientSubspace

/-! Recover the full pointwise metric Yang--Mills equation of the actual
jointly smooth fixed-rough-frame source on the same open working patch.
All curvature weak derivatives, L2 representatives, proper-Lie tests,
metric inversion and localization identities are constructed below. -/

namespace YangMillsUniqueness.Geometry.SmoothMetricSourceCurvatureData
noncomputable section
open MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment BallPoincare CoordinateCurvature
open scoped Topology ENNReal ContDiff
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]
  (hU : IsOpen U) (hK : IsCompact (closure U))
  (E : MatrixConnection rank) (hE : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (fun x => E x j))

include hE in
theorem smooth (i k : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x => curvature E x i k) :=
  CoordinateCovariant.contDiff_curvature E hE i k

def ordinaryField (i k : Fin 4) : Domain → CoefficientFiber rank :=
  coordinateGradient (fun x => curvature E x i k)

def covariantField (i k : Fin 4) (x : Domain) : CoefficientFiber rank :=
  ordinaryField E i k x+
    WeakNeumannSolver.coefficientBracket (SmoothConnectionGauge.valueField E x) (curvature E x i k)

include hE in
theorem continuous_ordinary (i k : Fin 4) : Continuous (ordinaryField E i k) :=
  continuous_coordinateGradient ((smooth E hE i k).of_le (by simp))

include hE in
theorem continuous_covariant (i k : Fin 4) : Continuous (covariantField E i k) :=
  (continuous_ordinary E hE i k).add
    ((WeakNeumannSolver.coefficientBracketBilin.continuous.comp
      (SmoothConnectionGauge.continuous_valueField E hE)).clm_apply (smooth E hE i k).continuous)

def values (i k : Fin 4) : Lp (MatrixFiber rank) 2 (domainMeasure U) :=
  CompactClosureContinuousLp.value hU.measurableSet hK 2 (fun x => curvature E x i k)
    (smooth E hE i k).continuous

def ordinary (i k : Fin 4) : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  CompactClosureContinuousLp.value hU.measurableSet hK 2 (ordinaryField E i k) (continuous_ordinary E hE i k)

def covariant (i k : Fin 4) : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  CompactClosureContinuousLp.value hU.measurableSet hK 2 (covariantField E i k) (continuous_covariant E hE i k)

theorem values_ae (i k : Fin 4) : values hU hK E hE i k =ᵐ[domainMeasure U]
    fun x => curvature E x i k := CompactClosureContinuousLp.value_ae _ _ _ _ _

theorem ordinary_ae (i k : Fin 4) : ordinary hU hK E hE i k =ᵐ[domainMeasure U]
    ordinaryField E i k := CompactClosureContinuousLp.value_ae _ _ _ _ _

theorem covariant_ae (i k : Fin 4) : covariant hU hK E hE i k =ᵐ[domainMeasure U]
    covariantField E i k := CompactClosureContinuousLp.value_ae _ _ _ _ _

theorem weakGradient (i k : Fin 4) : WeakGradient U
    (values hU hK E hE i k) (ordinary hU hK E hE i k) :=
  SmoothWeakGradient.weakGradient_congr
    (SmoothWeakGradient.weakGradient_coordinateGradient ((smooth E hE i k).of_le (by simp)) U)
    (values_ae hU hK E hE i k).symm (ordinary_ae hU hK E hE i k).symm

theorem covariantField_apply (i k n : Fin 4) (x : Domain) :
    covariantField E i k x n=CoordinateCovariant.derivative E (fun y => curvature E y i k) x n := by
  simp only [covariantField,PiLp.add_apply,ordinaryField,SmoothWeakGradient.coordinateGradient_apply,
    WeakNeumannSolver.coefficientBracket_apply,SmoothConnectionGauge.valueField,PiLp.toLp_apply,
    CoordinateCovariant.derivative]
  rw [EuclideanSpace.basisFun_apply]

theorem covariant_component_ae (i k : Fin 4) : ∀ᵐ x ∂domainMeasure U,∀ n,
    covariant hU hK E hE i k x n=CoordinateCovariant.derivative E (fun y => curvature E y i k) x n := by
  filter_upwards [covariant_ae hU hK E hE i k] with x hx
  intro n
  rw [hx,covariantField_apply]

theorem covariant_eq_ae (a : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (ha : a =ᵐ[domainMeasure U] SmoothConnectionGauge.valueField E) (i k : Fin 4) :
    covariant hU hK E hE i k =ᵐ[domainMeasure U] fun x => ordinary hU hK E hE i k x+
      WeakNeumannSolver.coefficientBracket (a x) (values hU hK E hE i k x) := by
  filter_upwards [covariant_ae hU hK E hE i k,ordinary_ae hU hK E hE i k,
    values_ae hU hK E hE i k,ha] with x hc hd hf ha
  rw [hc,hd,hf,ha]
  rfl

end
end YangMillsUniqueness.Geometry.SmoothMetricSourceCurvatureData

namespace YangMillsUniqueness.Geometry.MetricOneFormPointwiseInverse
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Topology ENNReal Bundle Matrix
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  (p : M)

theorem inverse_flux {x : Domain} (hx : x∈(chartAt Domain p).target) :
    ((MetricDensityPullback.density (metric p x))⁻¹ • (metric p x)ᵀ)*
      MetricDensityPullback.flux (metric p x)=1 := by
  have hg : IsUnit (metric p x).det := isUnit_iff_ne_zero.mpr (metric_posDef p hx).det_pos.ne'
  have hρ : MetricDensityPullback.density (metric p x)≠0 :=
    (ChartMetricGram.density_pos (metric_posDef p hx)).ne'
  rw [MetricDensityPullback.flux,Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hρ,one_smul]
  rw [← Matrix.transpose_mul,Matrix.nonsing_inv_mul _ hg,Matrix.transpose_one]

theorem oneField_injective {x : Domain} (hx : x∈(chartAt Domain p).target) :
    Function.Injective (ChartMetricPairingOperator.oneField (V := MatrixFiber rank) p x) := by
  intro a b hab
  rw [MetricOneFormFluxCoefficients.oneField_act p hx,MetricOneFormFluxCoefficients.oneField_act p hx] at hab
  have he := congrArg (MetricDensityPullback.act ((MetricDensityPullback.density (metric p x))⁻¹ •
    (metric p x)ᵀ)) hab
  simpa only [← MetricDensityPullback.act_mul,inverse_flux p hx,MetricDensityPullback.act_one] using he

theorem oneField_neg {x : Domain} (hx : x∈(chartAt Domain p).target) (v : CoefficientFiber rank) :
    ChartMetricPairingOperator.oneField p x (-v)=WithLp.toLp 2 (fun l : Fin 4 =>
      -(ChartMetricGram.density (metric p) x) • (∑ j : Fin 4,(metric p x)⁻¹ j l • v j)) := by
  rw [map_neg,MetricOneFormFluxCoefficients.oneField_act p hx,MetricDensityPullback.flux,
    MetricDensityPullback.act_smul]
  apply PiLp.ext
  intro l
  change -(MetricDensityPullback.density (metric p x) •
    (∑ j : Fin 4,(metric p x)⁻¹ j l • v j))=_
  simp only [PiLp.toLp_apply,neg_smul,MetricDensityPullback.density,ChartMetricGram.density]

end
end YangMillsUniqueness.Geometry.MetricOneFormPointwiseInverse

namespace YangMillsUniqueness.Geometry.SmoothMetricSourceEquationRecovery
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric MetricPatchCovariantPairing
open SmoothMetricSourceCurvatureData
open scoped Bundle Topology ENNReal ContDiff
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) (G : ClosedMatrixGroup rank)
  (E : MatrixConnection rank) (hE : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (fun x => E x j))
  (a q : OneSpace (rank := rank) s) (F : TwoSpace (rank := rank) s)
  (ha : a =ᵐ[domainMeasure s.U] SmoothConnectionGauge.valueField E)
  (hF : F =ᵐ[domainMeasure s.U] SmoothConnectionGauge.curvatureField E)
  (haLie : ∀ᵐ x ∂domainMeasure s.U,∀ j,a x j∈G.lie)
  (hqLie : ∀ᵐ x ∂domainMeasure s.U,∀ j,q x j∈G.lie)
  (hFLie : ∀ᵐ x ∂domainMeasure s.U,∀ i k,F x i k∈G.lie)
local notation "hK" => RoughFrameGeometricRealization.compact_closure s
local notation "f" => values s.open_patch hK E hE
local notation "D" => ordinary s.open_patch hK E hE
local notation "C" => covariant s.open_patch hK E hE

include hF in
omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem values_tensor_ae (i k : Fin 4) : f i k =ᵐ[domainMeasure s.U] fun x => F x i k := by
  filter_upwards [values_ae s.open_patch hK E hE i k,hF] with x hf hx
  rw [hf,hx]
  rfl

include hF in
omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem tensor_skew : ∀ᵐ x ∂domainMeasure s.U,∀ i k,F x i k= -F x k i := by
  filter_upwards [hF] with x hx
  rw [hx]
  intro i k
  exact CoordinateCurvature.curvature_skew E x k i

include hF hFLie in
omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem values_lie (i k : Fin 4) : ∀ᵐ x ∂domainMeasure s.U,f i k x∈G.lie := by
  filter_upwards [values_tensor_ae s E hE F hF i k,hFLie] with x he hm
  rw [he]
  exact hm i k

include hF hFLie in
omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem ordinary_lie (i k : Fin 4) : ∀ᵐ x ∂domainMeasure s.U,∀ n,D i k x n∈G.lie :=
  OpenWeakGradientSubspace.gradient_mem s.U G.lie s.open_patch (f i k) (D i k)
    (weakGradient s.open_patch hK E hE i k) (values_lie s G E hE F hF hFLie i k)

include ha hF haLie hFLie in
omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem covariant_lie (i k : Fin 4) : ∀ᵐ x ∂domainMeasure s.U,∀ n,C i k x n∈G.lie := by
  filter_upwards [covariant_eq_ae s.open_patch hK E hE a ha i k,
    ordinary_lie s G E hE F hF hFLie i k,values_lie s G E hE F hF hFLie i k,haLie]
    with x hc hd hf hm
  rw [hc]
  intro n
  change D i k x n+⁅a x n,f i k x⁆∈G.lie
  exact G.lie.add_mem (hd n) (G.bracket_mem (hm n) hf)

variable (hEq : ∀ (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ),
    tsupport φ⊆s.U → ∀ l,∀ v∈G.lie,
      MetricPatchWeakPairing.onePair s q (CompactSingleLieOneForm.value φ l v hφ hs (domainMeasure s.U) 2)+
      curvaturePair s F (CompactSingleLieOneForm.derivative φ l v hφ hs (domainMeasure s.U)) a
        (CompactSingleLieOneForm.value φ l v hφ hs (domainMeasure s.U) ∞)=0)

include ha hF haLie hqLie hFLie hEq in
theorem weighted_forcing : MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s q=MetricCurvatureFlux.divergence s f C :=
  MetricFluxForcingIdentification.weighted_forcing_eq_divergence s G F a q f D C
    (values_tensor_ae s E hE F hF) (tensor_skew s E F hF)
    (weakGradient s.open_patch hK E hE) (covariant_eq_ae s.open_patch hK E hE a ha)
    haLie hqLie (values_lie s G E hE F hF hFLie)
    (covariant_lie s G E hE a F ha hF haLie hFLie) hEq

def codifferentialField (x : Domain) : CoefficientFiber rank := WithLp.toLp 2 (fun j : Fin 4 =>
  JointSmoothMetricCodifferentialTime.curvatureCodifferential (metric p) E x j)

include hE in
theorem codifferential_smooth (j : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x =>
    JointSmoothMetricCodifferentialTime.curvatureCodifferential (metric p) E x j)
      (chartAt Domain p).target := by
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro k _
  exact (SmoothMetricFluxCoefficients.inverse_smooth (metric p) (metric_smooth_entry p)
    (fun _x hx => (metric_posDef p hx).det_pos.ne') i k).smul
      (NodeIntrinsicCurvatureDerivative.sourceFirst_smooth (p := p) E hE k j i)

include hE in
theorem codifferential_continuous : ContinuousOn (codifferentialField (p := p) E) s.U :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.mpr (fun j => ((codifferential_smooth E hE j).continuousOn).mono s.patch_target))

include hE ha hF haLie hqLie hFLie hEq in
theorem velocity_ae_codifferential : q =ᵐ[domainMeasure s.U] fun x => -codifferentialField (p := p) E x := by
  have he := weighted_forcing s G E hE a q F ha hF haLie hqLie hFLie hEq
  have hd := MetricCodifferentialFluxIdentity.divergence_eq_codifferential_ae p s E
    (fun x i k => CoordinateCurvature.curvature E x i k)
    (fun x _hx i k => CoordinateCurvature.curvature_skew E x k i) f C
    (values_ae s.open_patch hK E hE) (covariant_component_ae s.open_patch hK E hE)
  rw [← he] at hd
  filter_upwards [MetricPatchWeakPairing.oneOperator_ae s q,hd,
    ae_restrict_mem s.open_patch.measurableSet] with x hq hd hx
  apply MetricOneFormPointwiseInverse.oneField_injective p (s.patch_target hx)
  rw [← hq,hd,MetricOneFormPointwiseInverse.oneField_neg p (s.patch_target hx)]
  rfl

include hE ha hF haLie hqLie hFLie hEq in
theorem pointwise_eq (v : Domain → CoefficientFiber rank) (hv : ContinuousOn v s.U)
    (hq : q =ᵐ[domainMeasure s.U] v) :
    EqOn v (fun x => -codifferentialField (p := p) E x) s.U :=
  Measure.eqOn_open_of_ae_eq (hq.symm.trans
    (velocity_ae_codifferential s G E hE a q F ha hF haLie hqLie hFLie hEq)) s.open_patch
      hv (codifferential_continuous s E hE).neg

end
end YangMillsUniqueness.Geometry.SmoothMetricSourceEquationRecovery

namespace YangMillsUniqueness.Geometry.MetricCodifferentialGerm
noncomputable section
open Set Filter CoordinateCurvature CoordinateCovariant
open scoped Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} (A B : MatrixConnection rank) {x : EuclideanFour}

theorem curvature_germ
    (h : ∀ j,(fun y => A y j) =ᶠ[𝓝 x] fun y => B y j) (i k : Fin 4) :
    (fun y => curvature A y i k) =ᶠ[𝓝 x] fun y => curvature B y i k := by
  filter_upwards [h i,h k,(h i).fderiv (𝕜 := ℝ),(h k).fderiv (𝕜 := ℝ)]
    with y hi hk hdi hdk
  dsimp only [curvature,derivativeArray]
  rw [hdi,hdk,hi,hk]

theorem codifferential_eq (g : MetricChristoffelCurvature.MetricField)
    (h : ∀ j,(fun y => A y j) =ᶠ[𝓝 x] fun y => B y j) (j : Fin 4) :
    JointSmoothMetricCodifferentialTime.curvatureCodifferential g A x j=
      JointSmoothMetricCodifferentialTime.curvatureCodifferential g B x j := by
  have hF (i k : Fin 4) : curvature A x i k=curvature B x i k :=
    (curvature_germ A B h i k).self_of_nhds
  have hC (n i k : Fin 4) : derivative A (fun y => curvature A y i k) x n=
      derivative B (fun y => curvature B y i k) x n := by
    have ha : A x n=B x n := (h n).self_of_nhds
    dsimp only [derivative]
    rw [(curvature_germ A B h i k).fderiv_eq (𝕜 := ℝ),ha,hF]
  have hT (n i k : Fin 4) : MetricChristoffelCurvature.derivativeCurvature g A x n i k=
      MetricChristoffelCurvature.derivativeCurvature g B x n i k := by
    simp only [MetricChristoffelCurvature.derivativeCurvature,hC,hF]
  simp only [JointSmoothMetricCodifferentialTime.curvatureCodifferential,hT]

end
end YangMillsUniqueness.Geometry.MetricCodifferentialGerm

namespace YangMillsUniqueness.Geometry.ClosedMatrixGroup
noncomputable section
open Set Filter
open scoped Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} (G : ClosedMatrixGroup rank)

theorem lie_derivative_mem {f : ℝ → MatrixFiber rank} {v : MatrixFiber rank} {t : ℝ}
    (hd : HasDerivAt f v t) (hm : ∀ᶠ τ in 𝓝 t,f τ∈G.lie) : v∈G.lie := by
  apply G.closed_lie.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd)
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with τ hτ
  rw [slope_def_module]
  exact G.lie.smul_mem _ (G.lie.sub_mem hτ hm.self_of_nhds)

end
end YangMillsUniqueness.Geometry.ClosedMatrixGroup

namespace YangMillsUniqueness.Geometry.FixedRoughSmoothSourcePDE
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature WeakExterior ManifoldTangentMetric CocycleWeakFlowSetting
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
local notation "A" => (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG
  (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)))
local notation "F" => (fun t => MetricRoughGaugeLocalEquation.localCurvature G c i S hG
  (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))
local notation "q" => FixedRoughSmoothTimeVelocity.extendedSmoothVelocity G c i hV hKV B hB

variable (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hLie : ∀ t∈Ioo 0 T,∀ x∈V,∀ j,B t x j∈G.lie)
  (hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.valueField (B t))

def extension (t : ℝ) : MatrixConnection rank :=
  CompactPatchSmoothExtension.extend (s).compact hV hKV (B t)

include hB in
omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem extension_smooth {t : ℝ} (ht : t∈Ioo 0 T) (j : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => extension G c i hV hKV B t x j) :=
  CompactPatchSmoothExtension.extend_smooth (s).compact hV hKV (B t)
    (fun j => JointSmoothSourceVelocity.spatial_smooth B hB ht j) j

include hImage in
theorem extension_image_ae {t : ℝ} (ht : t∈Ioo 0 T) : A t =ᵐ[domainMeasure (s).U]
    SmoothConnectionGauge.valueField (extension G c i hV hKV B t) := by
  filter_upwards [hImage t ht,ae_restrict_mem (s).open_patch.measurableSet] with x he hx
  rw [he]
  apply PiLp.ext
  intro j
  exact (CompactPatchSmoothExtension.extend_eq (s).compact hV hKV (B t) ((s).patch_compact hx) j).symm

include hB hw hImage in
theorem extension_curvature_ae {t : ℝ} (ht : t∈Ioo 0 T) : F t =ᵐ[domainMeasure (s).U]
    SmoothConnectionGauge.curvatureField (extension G c i hV hKV B t) := by
  have hc := CompactRoughFrameSmoothImage.local_curvature_ae G c i S D hG (u.connection t)
    hw hV hKV (B t) (fun j => JointSmoothSourceVelocity.spatial_smooth B hB ht j) (hImage t ht)
  filter_upwards [hc,ae_restrict_mem (s).open_patch.measurableSet] with x he hx
  rw [he]
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro k
  exact (CompactPatchSmoothExtension.curvature_eq_on (s).compact hV hKV
    (s).open_patch (s).patch_compact (B t) hx j k).symm

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem velocity_field_ae {t : ℝ} (ht : t∈Ioo 0 T) : q t =ᵐ[domainMeasure (s).U]
    JointSmoothSourceVelocity.velocityField B t := by
  rw [FixedRoughSmoothTimeVelocity.extendedSmoothVelocity,PositiveTimeExtension.value,dite_eq_left ht]
  exact FixedRoughSmoothTimeVelocity.smoothVelocity_ae G c i hV hKV B hB ht

include hLie in
omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem velocity_lie {t : ℝ} (ht : t∈Ioo 0 T) : ∀ᵐ x ∂domainMeasure (s).U,∀ j,q t x j∈G.lie := by
  filter_upwards [velocity_field_ae G c i hV hKV B hB ht,
    ae_restrict_mem (s).open_patch.measurableSet] with x he hx
  rw [he]
  intro j
  have hd := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).hasFDerivAt.comp_hasDerivAt t
    (JointSmoothSourceVelocity.field_hasDerivAt hV B hB ht (hKV ((s).patch_compact hx)))
  apply G.lie_derivative_mem hd
  filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
  exact hLie τ hτ x (hKV ((s).patch_compact hx)) j

include hw hLie hImage in
theorem canonical_equation (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ⊆(s).U) (l : Fin 4) (v : MatrixFiber rank) (hv : v∈G.lie) :
    MetricPatchWeakPairing.onePair s (q t) (CompactSingleLieOneForm.value φ l v hφ hc (domainMeasure (s).U) 2)+
      MetricPatchCovariantPairing.curvaturePair s (F t)
        (CompactSingleLieOneForm.derivative φ l v hφ hc (domainMeasure (s).U)) (A t)
        (CompactSingleLieOneForm.value φ l v hφ hc (domainMeasure (s).U) ∞)=0 := by
  have hsource := FixedRoughSmoothSourceEquation.exists_all_time_equation G c i S D hG u hV hKV B hB
    hw hLie hImage hT (CompactSingleLieOneForm.field φ l v) (CompactSingleLieOneForm.smooth φ l v hφ)
    (CompactSingleLieOneForm.compact φ l v hc) ((CompactSingleLieOneForm.support_subset φ l v).trans hs)
    (CompactSingleLieOneForm.mem_lie φ l v G hv)
  rcases hsource with ⟨Q,L,P,hQ,hP,hL,_hCurv,hEq⟩
  have hQ' : Q=CompactSingleLieOneForm.value φ l v hφ hc (domainMeasure (s).U) 2 :=
    Lp.ext (hQ.trans (CompactSingleLieOneForm.value_ae φ l v hφ hc (domainMeasure (s).U) 2).symm)
  have hP' : P=CompactSingleLieOneForm.value φ l v hφ hc (domainMeasure (s).U) ∞ :=
    Lp.ext (hP.trans (CompactSingleLieOneForm.value_ae φ l v hφ hc (domainMeasure (s).U) ∞).symm)
  have hL' : L=CompactSingleLieOneForm.derivative φ l v hφ hc (domainMeasure (s).U) :=
    Lp.ext (hL.trans (CompactSmoothOneFormLp.derivative_ae (domainMeasure (s).U)
      (CompactSingleLieOneForm.field φ l v) (CompactSingleLieOneForm.smooth φ l v hφ)
      (CompactSingleLieOneForm.compact φ l v hc)).symm)
  have he := hEq t ht
  rw [hQ',hP',hL'] at he
  exact he

include hV hKV hB hw hLie hImage in
theorem velocity_extension_pointwise (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T) :
    EqOn (JointSmoothSourceVelocity.velocityField B t)
      (fun x => -SmoothMetricSourceEquationRecovery.codifferentialField
        (p := CompactBundleCover.centers i) (extension G c i hV hKV B t) x) (s).U := by
  apply SmoothMetricSourceEquationRecovery.pointwise_eq s G (extension G c i hV hKV B t)
    (extension_smooth G c i hV hKV B hB ht) (A t) (q t) (F t)
    (extension_image_ae G c i S D hG u hV hKV B hImage ht)
    (extension_curvature_ae G c i S D hG u hV hKV B hB hw hImage ht)
    (RoughFrameGeometricRealization.local_connection_mem_lie G c i S D hG hw
      (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)))
    (velocity_lie G c i hV hKV B hB hLie ht)
    (RoughFrameGeometricRealization.local_curvature_mem_lie G c i S hG
      (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))
    (canonical_equation G c i S D hG u hV hKV B hB hw hLie hImage hT ht)
  · intro x hx
    exact ((JointSmoothSourceVelocity.velocity_continuousAt hV B hB ht
      (hKV ((s).patch_compact hx))).comp
        (f := fun y : Domain => (t,y)) (x := x)
        (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  · exact velocity_field_ae G c i hV hKV B hB ht

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem extension_codifferential_eq (t : ℝ) {x : Domain} (hx : x∈(s).U) (j : Fin 4) :
    JointSmoothMetricCodifferentialTime.curvatureCodifferential (metric (CompactBundleCover.centers i))
      (extension G c i hV hKV B t) x j=
    JointSmoothMetricCodifferentialTime.curvatureCodifferential (metric (CompactBundleCover.centers i))
      (B t) x j := by
  apply MetricCodifferentialGerm.codifferential_eq
  intro k
  filter_upwards [(s).open_patch.mem_nhds hx] with y hy
  exact CompactPatchSmoothExtension.extend_eq (s).compact hV hKV (B t) ((s).patch_compact hy) k

include hV hKV hB hw hLie hImage in
theorem velocity_pointwise (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T) {x : Domain}
    (hx : x∈(s).U) (j : Fin 4) : JointSmoothSourceVelocity.velocityField B t x j=
      -JointSmoothMetricCodifferentialTime.curvatureCodifferential (metric (CompactBundleCover.centers i))
        (B t) x j := by
  have he := congrArg (fun H : CoefficientFiber rank => H j)
    (velocity_extension_pointwise G c i S D hG u hV hKV B hB hw hLie hImage hT ht hx)
  change JointSmoothSourceVelocity.velocityField B t x j=
    -JointSmoothMetricCodifferentialTime.curvatureCodifferential (metric (CompactBundleCover.centers i))
      (extension G c i hV hKV B t) x j at he
  rwa [extension_codifferential_eq G c i hV hKV B t hx j] at he

include hV hKV hB hw hLie hImage in
theorem source_yangMills (hT : 0<T) :
    JointSmoothMetricCodifferentialTime.SourceYangMills (U := Ioo 0 T×ˢ(s).U) B
      (metric (CompactBundleCover.centers i)) := by
  intro z hz j
  rw [JointSmoothCurvatureTimeVariation.velocity_eq_deriv_on B (isOpen_Ioo.prod hV) hB
    (show z∈Ioo 0 T×ˢV from ⟨hz.1,hKV ((s).patch_compact hz.2)⟩),
    ← JointSmoothSourceVelocity.velocityField_apply hV B hB hz.1 (hKV ((s).patch_compact hz.2)) j]
  exact velocity_pointwise G c i S D hG u hV hKV B hB hw hLie hImage hT hz.1 hz.2 j

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothSourcePDE
