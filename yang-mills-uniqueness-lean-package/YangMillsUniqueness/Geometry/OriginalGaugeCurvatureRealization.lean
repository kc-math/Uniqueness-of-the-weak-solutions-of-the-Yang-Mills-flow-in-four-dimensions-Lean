import YangMillsUniqueness.Geometry.CocycleGaugeTwoFormAction
import YangMillsUniqueness.Geometry.OriginalGaugeNativeWeakCurvature
import YangMillsUniqueness.Geometry.OriginalSmoothSourceCurvatureTime
import YangMillsUniqueness.Geometry.CocycleCurvatureGraphLift

/-! RAW physical coefficients satisfying the literal original fixed-S0
relation have genuine all-time positive curvature. Global admission and
positive intrinsic curvature continuity are conclusions, not premises. -/
namespace YangMillsUniqueness.Geometry.OriginalGaugeCurvatureRealization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

section Curvature
variable {rank : ℕ} {M ι : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {J : Set ℝ} (s : OriginalPrincipalSmoothSourceDifference.Data G c J) (hJ : IsOpen J)
  (R : CocycleProperH1Gauge.Space G c)

def curvature (t : ℝ) : Curvature G c :=
  CocycleGaugeTwoFormAction.actionL G c R
    ((setting G c).curvature (OriginalSmoothSourceConnection.connection G c s hJ t))

theorem curvature_native (i : Index G c) {t : ℝ} (ht : t∈J) :
    CocycleIntrinsicTwoFormL2Space.localValue G c i (curvature G c s hJ R t)=
      OriginalGaugeNativeWeakCurvature.nativeCurvature G c s R i ht := by
  rw [curvature,CocycleGaugeTwoFormAction.actionL_localValue,
    OriginalSmoothSourceConnection.native_curvature_eq G c s hJ i ht]
  rfl

theorem curvature_continuousOn : ContinuousOn (curvature G c s hJ R) J := by
  apply CocycleGaugeTwoFormAction.continuousOn_action G c R
  intro t ht
  exact (OriginalSmoothSourceCurvatureTime.curvature_hasDerivAt G c s hJ ht).continuousAt.continuousWithinAt
end Curvature

section Original
variable {rank : ℕ} {M Z ι A : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [TopologicalSpace Z]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
variable (atlas : PrincipalAtlasFiniteRefinement.Atlas G (PrincipalBundleAtlas.cocycle G proj d) A)
  (B0 : ∀ x : M,CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d) x)
  (hB0 : ∀ᵐ x∂RiemannianVolume.volume,(show MatrixFiber rank from B0 x)∈G.carrier)
  (R : CocycleProperH1Gauge.Space G (PrincipalBundleAtlas.cocycle G proj d))
  (hR : ∀ᵐ x∂RiemannianVolume.volume,
    CocycleProperH1Gauge.representative G (PrincipalBundleAtlas.cocycle G proj d) R x=B0 x)
  (g0 : ∀ j : A,WeakSobolevClosed.weakGraph (rank := rank) (atlas.patches j).U)
  (hg0 : ∀ j,MatrixH1Restriction.value (atlas.patches j).U (g0 j)
    =ᵐ[domainMeasure (atlas.patches j).U] fun y=>
      ((CocycleAdjointBundles.ambientCore G (PrincipalBundleAtlas.cocycle G proj d)).localTriv
        (atlas.frameIndex j)).continuousLinearMapAt ℝ ((chartAt Domain (atlas.centers j)).symm y)
          (B0 ((chartAt Domain (atlas.centers j)).symm y)))
  {J : Set ℝ} (s : OriginalPrincipalSmoothSourceDifference.Data G (PrincipalBundleAtlas.cocycle G proj d) J)
  (hJ : IsOpen J) (a : ℝ→Coefficient G (PrincipalBundleAtlas.cocycle G proj d))
  (he : ∀ t∈J,OriginalGaugeNativeWeakCurvature.OriginalEquation G proj d atlas g0 s (a t) (t := t))

include hB0 hR hg0 hJ he in
theorem hasWeakCurvature {t : ℝ} (ht : t∈J) :
    CocycleCurvatureGraphLift.HasWeakCurvature G c (a t) (curvature G c s hJ R t) := by
  intro i
  rw [curvature_native G c s hJ R i ht]
  exact OriginalGaugeNativeWeakCurvature.native_graph_of_original_total G proj d atlas
    B0 hB0 R hR g0 hg0 s hJ (a t) ht (he t ht) i

def point (t : ℝ) (ht : t∈J) : Connection G c :=
  CocycleCurvatureGraphLift.lift G c (a t) (curvature G c s hJ R t)
    (hasWeakCurvature G proj d atlas B0 hB0 R hR g0 hg0 s hJ a he ht)

theorem point_coefficient (t : ℝ) (ht : t∈J) :
    (setting G c).coefficient (point G proj d atlas B0 hB0 R hR g0 hg0 s hJ a he t ht)=a t :=
  CocycleCurvatureGraphLift.coefficient_lift G c _ _ _

theorem point_curvature (t : ℝ) (ht : t∈J) :
    (setting G c).curvature (point G proj d atlas B0 hB0 R hR g0 hg0 s hJ a he t ht)=
      curvature G c s hJ R t :=
  CocycleCurvatureGraphLift.curvature_lift G c _ _ _

def curve (z0 : Initial G c) (t : ℝ) : Connection G c := by
  classical
  exact if ht : t∈J then point G proj d atlas B0 hB0 R hR g0 hg0 s hJ a he t ht
    else (setting G c).initialEmbedding z0

theorem curve_coefficient (z0 : Initial G c) {t : ℝ} (ht : t∈J) :
    (setting G c).coefficient (curve G proj d atlas B0 hB0 R hR g0 hg0 s hJ a he z0 t)=a t := by
  rw [curve,dite_eq_left ht,point_coefficient]

theorem curve_curvature (z0 : Initial G c) {t : ℝ} (ht : t∈J) :
    (setting G c).curvature (curve G proj d atlas B0 hB0 R hR g0 hg0 s hJ a he z0 t)=
      curvature G c s hJ R t := by
  rw [curve,dite_eq_left ht,point_curvature]

theorem curve_initial (z0 : Initial G c) (hzero : (0 : ℝ)∉J) :
    curve G proj d atlas B0 hB0 R hR g0 hg0 s hJ a he z0 0=(setting G c).initialEmbedding z0 := by
  rw [curve,dite_eq_right hzero]

theorem curve_curvature_continuousOn (z0 : Initial G c) :
    ContinuousOn (fun t=>(setting G c).curvature
      (curve G proj d atlas B0 hB0 R hR g0 hg0 s hJ a he z0 t)) J := by
  apply (curvature_continuousOn G c s hJ R).congr
  intro t ht
  exact curve_curvature G proj d atlas B0 hB0 R hR g0 hg0 s hJ a he z0 ht

include hB0 hR hg0 hJ he in
theorem exists_connection_curve (z0 : Initial G c) (hzero : (0 : ℝ)∉J)
    (h0 : a 0=(setting G c).coefficient ((setting G c).initialEmbedding z0)) :
    ∃ X : ℝ→Connection G c,
      X 0=(setting G c).initialEmbedding z0 ∧
      (∀ t∈insert 0 J,(setting G c).coefficient (X t)=a t) ∧
      (∀ t∈J,(setting G c).curvature (X t)=curvature G c s hJ R t) ∧
      ContinuousOn (fun t=>(setting G c).curvature (X t)) J := by
  refine ⟨curve G proj d atlas B0 hB0 R hR g0 hg0 s hJ a he z0,
    curve_initial G proj d atlas B0 hB0 R hR g0 hg0 s hJ a he z0 hzero,?_,
    fun _ ht=>curve_curvature G proj d atlas B0 hB0 R hR g0 hg0 s hJ a he z0 ht,
    curve_curvature_continuousOn G proj d atlas B0 hB0 R hR g0 hg0 s hJ a he z0⟩
  intro t ht
  rcases ht with ht | ht
  · subst t
    rw [curve_initial G proj d atlas B0 hB0 R hR g0 hg0 s hJ a he z0 hzero]
    exact h0.symm
  · exact curve_coefficient G proj d atlas B0 hB0 R hR g0 hg0 s hJ a he z0 ht
end Original
end
end YangMillsUniqueness.Geometry.OriginalGaugeCurvatureRealization
