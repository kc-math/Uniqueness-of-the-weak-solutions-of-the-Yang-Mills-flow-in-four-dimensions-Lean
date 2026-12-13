import YangMillsUniqueness.Geometry.FixedRoughSmoothIntrinsicFirstEnergy
import YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffVelocityComparison
import YangMillsUniqueness.Geometry.NormalizedOuterForcingCutoff
import YangMillsUniqueness.Geometry.GeometricNormalizedCutoffForcing
import YangMillsUniqueness.Geometry.GeometricPhysicalFirstHodgeEstimate
import YangMillsUniqueness.Geometry.FixedRoughSmoothWeightedVelocityEstimate

/-! The SAME canonical intrinsic first energy is pointwise controlled at
positive times by actual canonical source-P cutoff energy plus a genuine
finite curvature remainder. The original weak velocity is used only AE. -/
namespace YangMillsUniqueness.Geometry.FixedRoughSmoothIntrinsicFirstComparison
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private theorem scalar_comparison {E D P Q V A B C N R K : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hE : E≤A*D+R) (hD : D≤B*Q+C*V) (hQ : Q≤K*P) (hV : V≤N) :
    E≤(A*B*K)*P+(R+A*C*N) := by
  have hd := hD.trans (add_le_add (mul_le_mul_of_nonneg_left hQ hB) (mul_le_mul_of_nonneg_left hV hC))
  exact (hE.trans (add_le_add_left (mul_le_mul_of_nonneg_left hd hA) _)).trans_eq (by ring)

private theorem continuous_le_of_ae {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (h : ∀ᵐ t ∂volume.restrict U,f t≤g t) :
    ∀ t∈U,f t≤g t := by
  have he : (fun t => max (f t-g t) 0) =ᵐ[volume.restrict U] fun _ => (0 : ℝ) :=
    h.mono (fun _ ht => max_eq_right (sub_nonpos.mpr ht))
  have hpoint := Measure.eqOn_open_of_ae_eq he hU (continuous_max.comp_continuousOn ((hf.sub hg).prodMk continuousOn_const)) continuousOn_const
  intro t ht
  exact sub_nonpos.mp ((le_max_left (f t-g t) 0).trans_eq (hpoint ht))

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U,S x∈G.carrier)
  {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K⊆V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ×Domain => B w.1 w.2 j) (Ioo 0 T×ˢV))
  (hLie : ∀ t∈Ioo 0 T,∀ x∈V,∀ j,B t x j∈G.lie)
  (hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    ((setting G c).coefficient (u.connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
      SmoothConnectionGauge.valueField (B t))
variable {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)

variable {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)
  {a : Domain} (φ : ContDiffBump a)
  (hφ : tsupport φ⊆(GeometricNormalizedNativeComponents.window G c i hBU u O d).toWindow.image)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t)) (hr : 0<r)
local notation "s" => CompactBundleCover.patches i
local notation "d₀" => NormalizedSmallHodgeWindow.window O d (1/64 : ℝ)
local notation "e" => NormalizedInteriorTransitionWindow.inner d₀
local notation "κ" => NormalizedOuterForcingCutoff.cutoff d
local notation "hκ" => NormalizedOuterForcingCutoff.smooth d
local notation "Lχ" => NormalizedHodgeCutoff.derivativeBound e (NormalizedTwoFormPrincipalHodge.workingBall q)
local notation "A₀" => GeometricPhysicalFirstHodgeEstimate.divergenceCoefficient G c i hBU u O d φ hφ
local notation "R₀" => GeometricPhysicalFirstHodgeEstimate.curvatureRemainder G c i hBU u O d φ hφ
local notation "C₀" => NormalizedDifferenceFluxOperators.curvatureConstant (rank := rank) e (L := Lχ)
local notation "N₀" => GeometricPhysicalFirstHodgeEstimate.normalizedCoefficient G c i hBU u O d*
  (GeometricPhysicalFirstHodgeEstimate.curvatureBound G c i hBU u)^2
local notation "Eφ" => GeometricPhysicalIntrinsicFirstTime.cutoffFirstEnergy G c i hBU u O φ hpositive hr
local notation "EP" => JointSmoothMetricCutoffVelocityEnergy.energy hV B hB s hKV κ
  (Continuous.continuousOn (ContDiff.continuous (NormalizedOuterForcingCutoff.smooth d)))

def velocityCoefficient : ℝ := A₀*(8*‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) e‖^2)*
  ((s).traceBound/(s).densityLower)
def remainder : ℝ := R₀+A₀*C₀*N₀

include hImage in
theorem energy_le_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    Eφ t≤velocityCoefficient G c i hBU u O d φ hφ*EP t+remainder G c i hBU u O d φ hφ := by
  have hD := GeometricNormalizedCutoffForcing.divergence_energy_le_ae G c i hBU u O d hpositive hr
    κ (hκ).continuous (fun _ hx => NormalizedOuterForcingCutoff.one_on_inner d hx)
  have hP := FixedRoughSmoothCutoffVelocityComparison.weighted_velocity_sq_le_energy_ae G c i hBU S D hG u
    hV hKV B hB hImage κ (hκ).continuous hT
  filter_upwards [hD,hP,ae_restrict_mem measurableSet_Ioo] with t hd hp ht
  have hE := GeometricPhysicalFirstHodgeEstimate.cutoffFirstEnergy_le_divergence_add_remainder
    G c i hBU u O d φ hφ hpositive hr ⟨ht.1,ht.2.le⟩
  have hVal := GeometricPhysicalFirstHodgeEstimate.normalized_value_energy_le G c i hBU u O d ⟨ht.1,ht.2.le⟩
  exact scalar_comparison (GeometricPhysicalFirstHodgeEstimate.divergenceCoefficient_nonneg G c i hBU u O d φ hφ)
    (by positivity) (NormalizedDifferenceFluxOperators.curvatureConstant_nonneg (rank := rank) e (L := Lχ)) hE hd hp hVal

include hw hLie hImage in
theorem energy_le {t : ℝ} (ht : t∈Ioo 0 T) :
    Eφ t≤velocityCoefficient G c i hBU u O d φ hφ*EP t+remainder G c i hBU u O d φ hφ := by
  have hE := FixedRoughSmoothIntrinsicFirstEnergy.cutoffFirstEnergy_continuousOn G c i hBU u S D hw hG
    hV hKV B hB hLie hImage O hpositive hr φ
  have hP := WeightedCutoffVelocityInputs.energy_continuousOn hV B hB s hKV κ hκ
  exact continuous_le_of_ae isOpen_Ioo hE ((continuousOn_const.mul hP).add continuousOn_const)
    (energy_le_ae G c i hBU u S D hG hV hKV B hB hImage O d φ hφ hpositive hr) t ht

include hw hV hKV hB hLie hImage d hφ in
theorem weighted_trace_zero {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T)
    (hsmall : ∀ t∈Ioo 0 τ,
      ‖MetricPatchSubdomain.mapLp s isOpen_ball hBU 2
        (MetricRoughGaugeLocalEquation.localCurvature G c i S hG
          (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))‖≤
        CutoffVelocityAbsorptionConstants.curvatureThreshold (rank := rank) (CompactBundleCover.centers i) s) :
    Tendsto (fun t => t*Eφ t) (𝓝[Icc 0 τ] 0) (𝓝 0) := by
  have hP := FixedRoughSmoothWeightedVelocityEstimate.weighted_energy_trace_zero G c i S D hG u
    hV hKV B hB hImage κ hκ hw hLie (NormalizedOuterForcingCutoff.compact_support d)
    isOpen_ball hBU (NormalizedOuterForcingCutoff.support_ball d) hτ0 hτT hsmall
  have hR : Tendsto (fun t : ℝ => t*remainder G c i hBU u O d φ hφ) (𝓝[Icc 0 τ] 0) (𝓝 0) := by
    simpa only [Pi.mul_def,id_eq,zero_mul] using ((continuousWithinAt_id.mul continuousWithinAt_const).tendsto :
      Tendsto ((id : ℝ → ℝ) * fun _ => remainder G c i hBU u O d φ hφ) (𝓝[Icc 0 τ] 0)
        (𝓝 ((0 : ℝ)*remainder G c i hBU u O d φ hφ)))
  have hUpper : Tendsto
      (fun t => velocityCoefficient G c i hBU u O d φ hφ*(t*EP t)+t*remainder G c i hBU u O d φ hφ)
      (𝓝[Icc 0 τ] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_add] using (hP.const_mul (velocityCoefficient G c i hBU u O d φ hφ)).add hR
  apply squeeze_zero' _ _ hUpper
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg ht.1 (GeometricPhysicalIntrinsicFirstTime.cutoffFirstEnergy_bounds G c i hBU u O φ hpositive hr t).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    by_cases hz : t=0
    · simp only [hz,zero_mul,mul_zero,add_zero,le_refl]
    · have hp : t∈Ioo 0 T := ⟨lt_of_le_of_ne ht.1 (Ne.symm hz),ht.2.trans_lt hτT⟩
      exact (mul_le_mul_of_nonneg_left
        (energy_le G c i hBU u S D hw hG hV hKV B hB hLie hImage O d φ hφ hpositive hr hp) ht.1).trans_eq (by ring)

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothIntrinsicFirstComparison

