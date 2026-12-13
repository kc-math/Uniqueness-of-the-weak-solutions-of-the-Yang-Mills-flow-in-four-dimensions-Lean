import YangMillsUniqueness.Geometry.JointSmoothMetricCutoffVelocityEnergy
import YangMillsUniqueness.Geometry.FixedRoughSmoothTimeVelocity
import YangMillsUniqueness.Geometry.GeometricPhysicalBallPath

/-! The original weak velocity, used ONLY at AE times, is controlled after
the SAME scalar cutoff by the canonical smooth-source metric P energy. -/
namespace YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffVelocityComparison
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private theorem square_coercive {a A Y m n : ℝ} (ha : 0<a) (hA : 0<A)
    (hm : 0≤m) (hn : m≤n) (hE : (a/A)*n^2≤Y) : m^2≤(A/a)*Y := by
  calc
    _ ≤ n^2 := pow_le_pow_left₀ hm hn 2
    _ = (A/a)*((a/A)*n^2) := by field_simp [ha.ne',hA.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (div_pos hA ha).le

private theorem norm_eq_of_reps {rank : ℕ} {v r p a w : CoefficientFiber rank}
    {S : MatrixFiber rank} {κ : ℝ} (hm : v=κ • p) (hv : p=a) (hp : r=κ • w)
    (hw : w=GaugeForcing.action S S a) (hS : S*MatrixFiber.transpose S=1) : ‖v‖=‖r‖ := by
  rw [hm,hv,hp,hw,norm_smul,norm_smul,GaugeForcing.norm_action _ _ _ hS hS]

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U,S x∈G.carrier)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K⊆V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ×Domain => B w.1 w.2 j) (Ioo 0 T×ˢV))
  (hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    ((setting G c).coefficient (u.connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
      SmoothConnectionGauge.valueField (B t))
  (κ : Domain → ℝ) (hκ : Continuous κ)
local notation "s" => CompactBundleCover.patches i
local notation "Ri" => FixedOrthogonalConjugationInverse.inverseValue S
local notation "hS" => (hG.mono fun x hx => G.orthogonal (S x) hx)
local notation "hRi" => FixedOrthogonalConjugationInverse.inverse_orthogonal S hS
local notation "W" => (fun t => RoughFrameTimeRealization.linear G c i S hG (u.velocity t))
local notation "A" => (fun t => CocycleIntrinsicL2Space.localValue G c i (u.velocity t))
local notation "Pκ" => JointSmoothMetricCutoffVelocityEnergy.path hV B hB s hKV κ hκ.continuousOn

include hImage in
theorem weighted_velocity_norm_le_ae (hT : 0<T) : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ‖SmoothBallMultiplier.multiply b r κ hκ (GeometricPhysicalBallPath.velocity G c i hBU u t)‖≤‖Pκ t‖ := by
  filter_upwards [FixedRoughSmoothTimeVelocity.ae_velocity_eq G c i S D hG u hV hKV B hB hImage hT,
    ae_restrict_mem measurableSet_Ioo] with t ht hpos
  have hW := FixedRoughSmoothTimeVelocity.smoothVelocity_ae G c i hV hKV B hB hpos
  rw [ht hpos] at hW
  have hact := FixedOrthogonalConjugation.coefficient_ae Ri hRi (A t)
  change W t =ᵐ[domainMeasure (s).U] fun x => GaugeForcing.action (Ri x) (Ri x) (A t x) at hact
  have hn : ‖SmoothBallMultiplier.multiply b r κ hκ (GeometricPhysicalBallPath.velocity G c i hBU u t)‖=
      ‖OpenBallRestriction.map hBU 2 (Pκ t)‖ := by
    simp only [Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [SmoothBallMultiplier.multiply_ae b r κ hκ (GeometricPhysicalBallPath.velocity G c i hBU u t),
      OpenBallRestriction.map_ae hBU 2 (A t),OpenBallRestriction.map_ae hBU 2 (Pκ t),
      OpenBallRestriction.transfer_ae hBU (JointSmoothMetricCutoffVelocityEnergy.path_ae hV B hB s hKV κ hκ.continuousOn hpos),
      OpenBallRestriction.transfer_ae hBU hW,OpenBallRestriction.transfer_ae hBU hact,
      OpenBallRestriction.transfer_ae hBU hRi] with x hm hv hp hq hw ha hs
    change (GeometricPhysicalBallPath.velocity G c i hBU u t) x=A t x at hv
    exact norm_eq_of_reps hm hv (hp.trans hq) (hw.symm.trans ha) hs
  exact hn.trans_le (OpenBallRestriction.norm_map_le hBU 2 (Pκ t))

include hImage in
theorem weighted_velocity_sq_le_energy_ae (hT : 0<T) : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ‖SmoothBallMultiplier.multiply b r κ hκ (GeometricPhysicalBallPath.velocity G c i hBU u t)‖^2≤
      ((s).traceBound/(s).densityLower)*JointSmoothMetricCutoffVelocityEnergy.energy hV B hB s hKV κ hκ.continuousOn t := by
  filter_upwards [weighted_velocity_norm_le_ae G c i hBU S D hG u hV hKV B hB hImage κ hκ hT] with t ht
  exact square_coercive (s).densityLower_pos (s).traceBound_pos (norm_nonneg _) ht
    ((s).one_integrable_and_bounds (Pκ t)).2.1

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffVelocityComparison
