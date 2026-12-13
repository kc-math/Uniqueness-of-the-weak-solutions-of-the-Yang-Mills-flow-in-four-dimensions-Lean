import YangMillsUniqueness.Geometry.JointSmoothIntrinsicFirstEnergy
import YangMillsUniqueness.Geometry.GeometricPhysicalIntrinsicFirstTime
import YangMillsUniqueness.Geometry.SmoothMetricSourceEquationRecovery
import YangMillsUniqueness.Geometry.GeometricPhysicalBallFixedOrbit

/-! Actual positive-time coherence and continuity of the SAME constructed
node cutoff first energy in a fixed proper jointly smooth source frame. -/
namespace YangMillsUniqueness.Geometry.FixedRoughSmoothIntrinsicFirstEnergy
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open IntrinsicFourTensorChartTransport IntrinsicNodeSourceIndependence
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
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
local notation "s" => CompactBundleCover.patches i
local notation "E" => FixedRoughSmoothSourcePDE.extension G c i hV hKV B

include hB hImage in
theorem fixed_source_equation (t : Icc (0 : ℝ) T) (ht : (t : ℝ)∈Ioo 0 T) :
    (OpenBallGroupGauge.inverse G hBU S D hw hG).gauged
      (GeometricPhysicalBallPath.connectionPath G c i hBU u t)=
        SmoothConnectionGauge.valueLp b r (E t) (fun j => FixedRoughSmoothSourcePDE.extension_smooth G c i hV hKV B hB ht j) := by
  rw [GeometricPhysicalBallSmoothOrbit.inverse_image_eq G c i hBU u S D hw hG t]
  apply Lp.ext
  filter_upwards [OpenBallRestriction.map_ae hBU 2
      (MetricRoughGaugeLocalEquation.localConnection G c i S D hG ((setting G c).coefficient (u.connection t))),
    OpenBallRestriction.transfer_ae hBU
      (FixedRoughSmoothSourcePDE.extension_image_ae G c i S D hG u hV hKV B hImage ht),
    SmoothConnectionGauge.valueLp_ae b r (E t) (fun j => FixedRoughSmoothSourcePDE.extension_smooth G c i hV hKV B hB ht j)]
    with x hr hi he
  exact hr.trans (hi.trans he.symm)

variable {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)

def source (t : Icc (0 : ℝ) T) (ht : (t : ℝ)∈Ioo 0 T) : NodeSource (O.node t) where
  gauge := OpenBallGroupGauge.inverse G hBU S D hw hG
  image := E t
  smooth := fun j => FixedRoughSmoothSourcePDE.extension_smooth G c i hV hKV B hB ht j
  lie := CompactPatchSmoothExtension.extend_lie (s).compact hV hKV G (B t) (hLie t ht)
  equation := by
    rw [O.physical]
    exact fixed_source_equation G c i hBU u S D hw hG hV hKV B hB hImage t ht

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem extension_firstSourceDensity_eq (t : ℝ) {x : Domain} (hx : x∈(s).U) :
    firstSourceDensity (p := CompactBundleCover.centers i) (E t) x=
      firstSourceDensity (p := CompactBundleCover.centers i) (B t) x := by
  have hn : ∀ᶠ w : ℝ×Domain in 𝓝 ((0 : ℝ),x),w.2∈(s).U :=
    continuousAt_snd.eventually ((s).open_patch.mem_nhds hx)
  have hEq (j : Fin 4) : (fun w : ℝ×Domain => E t w.2 j) =ᶠ[𝓝 ((0 : ℝ),x)] fun w => B t w.2 j := by
    filter_upwards [hn] with w hw
    exact CompactPatchSmoothExtension.extend_eq (s).compact hV hKV (B t) ((s).patch_compact hw) j
  have hder (n j k : Fin 4) := (JointSmoothCurvatureTimeVariation.intrinsic_germ
    (A := fun _ => E t) (B := fun _ => B t) hEq (metric (CompactBundleCover.centers i)) n j k).eq_of_nhds
  have he : (fun n j k => MetricChristoffelCurvature.derivativeCurvature
      (metric (CompactBundleCover.centers i)) (E t) x n j k)=
      fun n j k => MetricChristoffelCurvature.derivativeCurvature
        (metric (CompactBundleCover.centers i)) (B t) x n j k :=
    funext (fun n => funext (fun j => funext (fun k => hder n j k)))
  change MetricChristoffelCurvature.derivativeCurvature (metric (CompactBundleCover.centers i)) (E t) x=
    MetricChristoffelCurvature.derivativeCurvature (metric (CompactBundleCover.centers i)) (B t) x at he
  unfold firstSourceDensity
  rw [he]

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t)) (hr : 0<r)
  {a : Domain} (φ : ContDiffBump a)
local notation "child" => MetricPatchSubdomain.patch s isOpen_ball hBU

include hw hLie hImage in
theorem cutoffFirstEnergy_eq_source {t : ℝ} (ht : t∈Ioo 0 T) :
    GeometricPhysicalIntrinsicFirstTime.cutoffFirstEnergy G c i hBU u O φ hpositive hr t=
      JointSmoothIntrinsicFirstEnergy.energy hV B hB (CompactBundleCover.centers i) child hKV φ φ.continuous.continuousOn t := by
  let τ : Icc (0 : ℝ) T := ⟨t,ht.1.le,ht.2.le⟩
  let Q := source G c i hBU u S D hw hG hV hKV B hB hLie hImage O τ ht
  have he := GeometricAuxiliaryIntrinsicScalarTime.nativeFirstEnergy_source_Icc s hBU O hpositive hr
    (fun x => φ x^2) (φ.continuous.pow 2).continuousOn τ ht.1 Q
  rw [JointSmoothIntrinsicFirstEnergy.energy_eq_integral hV B hB (CompactBundleCover.centers i) child hKV φ φ.continuous.continuousOn ht]
  change GeometricPhysicalIntrinsicFirstTime.cutoffFirstEnergy G c i hBU u O φ hpositive hr t=_ at he
  exact he.trans (integral_congr_ae (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact congrArg (fun z : ℝ => RiemannianChartVolume.density (CompactBundleCover.centers i) x*φ x^2*z)
      (extension_firstSourceDensity_eq G c i hV hKV B t (hBU hx))))

include hw hV hKV B hB hLie hImage in
theorem cutoffFirstEnergy_continuousOn :
    ContinuousOn (GeometricPhysicalIntrinsicFirstTime.cutoffFirstEnergy G c i hBU u O φ hpositive hr) (Ioo 0 T) :=
  (JointSmoothIntrinsicFirstEnergy.energy_continuousOn hV B hB (CompactBundleCover.centers i) child hKV φ φ.continuous.continuousOn).congr
    (fun _ ht => cutoffFirstEnergy_eq_source G c i hBU u S D hw hG hV hKV B hB hLie hImage O hpositive hr φ ht)

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothIntrinsicFirstEnergy
