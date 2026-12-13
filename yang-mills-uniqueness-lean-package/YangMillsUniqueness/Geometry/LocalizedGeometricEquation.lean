import YangMillsUniqueness.Geometry.CovariantTestLocality
import YangMillsUniqueness.Geometry.GeometricFlowEquation

/-! The actual global metric-volume weak equation localizes to the support
of a genuine smooth Lie bundle test. This uses locality of d_A at bare L2
connections, not an assumed pointwise support law for weak derivatives.
Euclidean compact-support scalar/array tests therefore give genuine local
weak equations. Conversion of these integrals to coordinate density and
extension to the eventual weak comparison tests are separate steps. -/

namespace YangMillsUniqueness.Geometry.LocalizedGeometricEquation
noncomputable section
open Bundle Manifold MeasureTheory Set Function Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

def coefficientDensity (a : Coefficient G c) (ψ : Test G c) (x : M) : ℝ :=
  ∑ j : Fin 4, CompactReferenceMetric.form (rank := rank) x
    (CocycleAdjointBundles.embed G c x (CocycleIntrinsicL2Space.oneForm G c a x (orthonormalFrame x j)))
    (ψ.oneForm x (orthonormalFrame x j))

def curvatureDensity (a : Coefficient G c) (F : Curvature G c) (ψ : Test G c) (x : M) : ℝ :=
  (1/2 : ℝ)*(∑ j : Fin 4, ∑ k : Fin 4, CompactReferenceMetric.form (rank := rank) x
    (CocycleAdjointBundles.embed G c x
      (CocycleIntrinsicTwoFormL2Space.twoForm G c F x (orthonormalFrame x j) (orthonormalFrame x k)))
    (PrincipalCovariantTest.tensor G (CocycleCanonicalFrames.frameData G c)
      ((CocycleIntrinsicL2Space.equivalence G c).symm a) ψ x (orthonormalFrame x j) (orthonormalFrame x k)))

omit [T2Space M] in
theorem testPair_restrict (a : Coefficient G c) (ψ : Test G c) {K : Set M} (hK : IsClosed K)
    (hψ : ∀ x∉K, ψ.oneForm x=0) :
    testPair G c a ψ=∫ x in K, coefficientDensity G c a ψ x ∂RiemannianVolume.volume := by
  change (∫ x, coefficientDensity G c a ψ x ∂RiemannianVolume.volume)=_
  calc
    _ = ∫ x, K.indicator (coefficientDensity G c a ψ) x ∂RiemannianVolume.volume := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        by_cases hx : x∈K
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          simp only [coefficientDensity,hψ x hx,zero_apply,map_zero,Finset.sum_const_zero])
    _ = _ := integral_indicator hK.measurableSet

theorem curvaturePair_restrict (a : Coefficient G c) (F : Curvature G c) (ψ : Test G c)
    {K : Set M} (hK : IsClosed K) (hψ : ∀ x∉K, ψ.oneForm x=0) :
    curvaturePair G c a F ψ=∫ x in K, curvatureDensity G c a F ψ x ∂RiemannianVolume.volume := by
  change (∫ x, curvatureDensity G c a F ψ x ∂RiemannianVolume.volume)=_
  have hz := CovariantTestLocality.tensor_supported_in_closed G (CocycleCanonicalFrames.frameData G c)
    ((CocycleIntrinsicL2Space.equivalence G c).symm a) ψ hK hψ
  calc
    _ = ∫ x, K.indicator (curvatureDensity G c a F ψ) x ∂RiemannianVolume.volume := by
      apply integral_congr_ae
      filter_upwards [hz] with x hxzero
      by_cases hx : x∈K
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        simp only [curvatureDensity,hxzero hx,zero_apply,map_zero,
          Finset.sum_const_zero,mul_zero]
    _ = _ := integral_indicator hK.measurableSet

theorem distributional_restrict {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (hPDE : DistributionalFlow G c a F T) (ψ : Test G c) {K : Set M} (hK : IsClosed K)
    (hψ : ∀ x∉K, ψ.oneForm x=0) (θ : ℝ → ℝ) (hθ : Model.IsTimeTest T θ) :
    (∫ t in Icc 0 T,
      (∫ x in K, coefficientDensity G c (a t) ψ x ∂RiemannianVolume.volume)*deriv θ t-
      (∫ x in K, curvatureDensity G c (a t) (F t) ψ x ∂RiemannianVolume.volume)*θ t)=0 := by
  have hp := hPDE ψ θ hθ
  simpa only [testPair_restrict G c _ ψ hK hψ,curvaturePair_restrict G c _ _ ψ hK hψ] using hp

theorem localized_distributional {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (hPDE : DistributionalFlow G c a F T) (i : Index G c)
    (η : Domain → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcompact : HasCompactSupport η)
    (htarget : tsupport η⊆(chartAt Domain (CompactBundleCover.centers i)).target)
    (hframe : MapsTo (chartAt Domain (CompactBundleCover.centers i)).symm (tsupport η)
      (CompactBundleCover.frames i).baseSet)
    (q : Domain → Fin 4 → MatrixFiber rank) (hq : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun y => q y j))
    (hLie : ∀ y∈tsupport η, ∀ j, q y j∈G.lie)
    (θ : ℝ → ℝ) (hθ : Model.IsTimeTest T θ) :
    let ψ := LocalizedSmoothLieTest.test G (CocycleCanonicalFrames.frameData G c) i (CompactBundleCover.centers i)
      η hη hcompact htarget hframe q hq hLie
    let K := (chartAt Domain (CompactBundleCover.centers i)).symm '' tsupport η
    (∫ t in Icc 0 T,
      (∫ x in K, coefficientDensity G c (a t) ψ x ∂RiemannianVolume.volume)*deriv θ t-
      (∫ x in K, curvatureDensity G c (a t) (F t) ψ x ∂RiemannianVolume.volume)*θ t)=0 := by
  dsimp only
  have hK : IsClosed ((chartAt Domain (CompactBundleCover.centers i)).symm '' tsupport η) :=
    (hcompact.image_of_continuousOn
      ((chartAt Domain (CompactBundleCover.centers i)).symm.continuousOn.mono htarget)).isClosed
  exact distributional_restrict G c hPDE _ hK
    (fun _ hx => LocalizedSmoothLieTest.zero_outside G (CocycleCanonicalFrames.frameData G c)
      i (CompactBundleCover.centers i) η hη hcompact htarget hframe q hq hLie hx) θ hθ

end
end YangMillsUniqueness.Geometry.LocalizedGeometricEquation
