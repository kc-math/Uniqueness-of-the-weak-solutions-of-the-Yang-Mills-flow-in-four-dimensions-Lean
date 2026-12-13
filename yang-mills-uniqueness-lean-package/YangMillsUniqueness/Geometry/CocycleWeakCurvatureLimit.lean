import YangMillsUniqueness.Geometry.CocycleCurvatureGraphLift
import YangMillsUniqueness.Spatial.WeakCurvatureWeakLimit

/-! Actual intrinsic strong-coefficient / weak-curvature limits satisfy
the SAME global weak-curvature graph. No Model or source continuity is
required. The native reference and actual restriction maps are retained. -/
namespace YangMillsUniqueness.Geometry.CocycleWeakCurvatureLimit
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment WeakExterior ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)
local notation "datum" => CocycleCanonicalFrames.frameData G c

private def total (i : Index G c) (a : Coefficient G c) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (patches i).U) :=
  BundleFiniteCurvatureConnection.localConnectionLp G datum i ((CocycleIntrinsicL2Space.equivalence G c).symm a)

private theorem total_ae (i : Index G c) (a : Coefficient G c) :
    total G c i a=ᵐ[domainMeasure (patches i).U]
      BundleFiniteCurvatureConnection.localConnection G datum i ((CocycleIntrinsicL2Space.equivalence G c).symm a) :=
  BundleFiniteCurvatureConnection.localConnectionLp_ae G datum i _

private theorem continuous_total (i : Index G c) : Continuous (total G c i) := by
  change Continuous (fun a : Coefficient G c=>BundleFiniteCurvatureConnection.referenceLp G datum i+
    CocycleIntrinsicL2Space.localValue G c i a)
  exact continuous_const.add (CocycleIntrinsicL2Space.localValue G c i).continuous

/-- Every canonical native weak equation is a consequence of the
intrinsic limits, the actual reference and the true bounded restrictions. -/
theorem has_weak_curvature {κ : Type*} {l : Filter κ} [NeBot l]
    {a : κ→Coefficient G c} {F : κ→Curvature G c} {a₀ : Coefficient G c} {F₀ : Curvature G c}
    (hc : ∀ᶠ n in l,CocycleCurvatureGraphLift.HasWeakCurvature G c (a n) (F n))
    (ha : Tendsto a l (𝓝 a₀))
    (hF : ∀ Z : Curvature G c,Tendsto (fun n=>inner ℝ (F n) Z) l (𝓝 (inner ℝ F₀ Z))) :
    CocycleCurvatureGraphLift.HasWeakCurvature G c a₀ F₀ := by
  intro i
  have hi : ∀ᶠ n in l,WeakCurvature (patches i).U (total G c i (a n))
      (CocycleIntrinsicTwoFormL2Space.localValue G c i (F n)) := by
    filter_upwards [hc] with n hn
    exact WeakCurvature.congr (hn i) (Filter.EventuallyEq.symm (total_ae G c i (a n)))
      (Eventually.of_forall fun _=>rfl)
  have he := WeakCurvatureWeakLimit.weak_curvature hi
    (((continuous_total G c i).tendsto a₀).comp ha)
    (fun Z=>WeakTimeDerivative.map_weak_limit (CocycleIntrinsicTwoFormL2Space.localValue G c i) hF Z)
  exact WeakCurvature.congr he (total_ae G c i a₀) (Eventually.of_forall fun _=>rfl)

/-- The actual finite-curvature connection's unique curvature is forced
by strong intrinsic coefficient and weak intrinsic curvature limits. -/
theorem curvature_forced {κ : Type*} {l : Filter κ} [NeBot l]
    (A : κ→Connection G c) (A₀ : Connection G c) {F₀ : Curvature G c}
    (ha : Tendsto (fun n=>(setting G c).coefficient (A n)) l (𝓝 ((setting G c).coefficient A₀)))
    (hF : ∀ Z : Curvature G c,Tendsto (fun n=>inner ℝ ((setting G c).curvature (A n)) Z)
      l (𝓝 (inner ℝ F₀ Z))) : F₀=(setting G c).curvature A₀ :=
  CocycleCurvatureGraphLift.unique_curvature G c
    (has_weak_curvature G c (Eventually.of_forall fun n=>CocycleCurvatureGraphLift.hasWeakCurvature G c (A n)) ha hF)
    (CocycleCurvatureGraphLift.hasWeakCurvature G c A₀)

/-- For the actual H1 initial connection, the weak limit is literally its
already constructed global curvature, with the intrinsic half convention. -/
theorem initial_curvature_forced {κ : Type*} {l : Filter κ} [NeBot l]
    (A : κ→Connection G c) (z : Initial G c) {F₀ : Curvature G c}
    (ha : Tendsto (fun n=>(setting G c).coefficient (A n)) l (𝓝 (CocycleIntrinsicL2Space.h1Coefficient G c z)))
    (hF : ∀ Z : Curvature G c,Tendsto (fun n=>inner ℝ ((setting G c).curvature (A n)) Z)
      l (𝓝 (inner ℝ F₀ Z))) : F₀=(setting G c).curvature ((setting G c).initialEmbedding z) :=
  CocycleCurvatureGraphLift.initial_curvature_forced G c z
    (has_weak_curvature G c (Eventually.of_forall fun n=>CocycleCurvatureGraphLift.hasWeakCurvature G c (A n)) ha hF) rfl

end
end YangMillsUniqueness.Geometry.CocycleWeakCurvatureLimit
