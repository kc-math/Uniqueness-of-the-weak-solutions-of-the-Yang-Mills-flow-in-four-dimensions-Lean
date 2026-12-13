import YangMillsUniqueness.Geometry.MetricCoordinateWeakEquation
import YangMillsUniqueness.Geometry.LocalizedCovariantTestFormula

/-! The literal inverse-metric coordinate weak flow equation for the
constructed compact-support scalar/array tests. The displayed operator
contains the actual cutoff derivatives and the total reference-plus-L2
physical potential. No PDE is inferred for arbitrary curves. -/

namespace YangMillsUniqueness.Geometry.LocalizedMetricFlowEquation
noncomputable section
open Bundle Manifold MeasureTheory Set Function Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
open GeometricVariationalDensity
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

def test (i : Index G c) (η : Domain → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcompact : HasCompactSupport η) (hU : tsupport η⊆(CompactBundleCover.patches i).U)
    (q : Domain → Fin 4 → MatrixFiber rank) (hq : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun y => q y j))
    (hLie : ∀ y∈tsupport η, ∀ j, q y j∈G.lie) : Test G c :=
  LocalizedSmoothLieTest.test G (CocycleCanonicalFrames.frameData G c) i (CompactBundleCover.centers i)
    η hη hcompact (fun _ hy => (CompactBundleCover.patches i).patch_target (hU hy))
    (fun _ hy => CompactBundleCover.frame_domain i (hU hy)) q hq hLie

def coordinateOperator (i : Index G c) (a : Coefficient G c) (η : Domain → ℝ)
    (q : Domain → Fin 4 → MatrixFiber rank) (y : Domain) (j k : Fin 4) : MatrixFiber rank :=
  ((fderiv ℝ η y (EuclideanSpace.basisFun (Fin 4) ℝ j)) • q y k+
    η y • fderiv ℝ (fun z => q z k) y (EuclideanSpace.basisFun (Fin 4) ℝ j))-
  ((fderiv ℝ η y (EuclideanSpace.basisFun (Fin 4) ℝ k)) • q y j+
    η y • fderiv ℝ (fun z => q z j) y (EuclideanSpace.basisFun (Fin 4) ℝ k))+
  ⁅BundleFiniteCurvatureConnection.localConnection G (CocycleCanonicalFrames.frameData G c) i
    ((CocycleIntrinsicL2Space.equivalence G c).symm a) y j,η y • q y k⁆-
  ⁅BundleFiniteCurvatureConnection.localConnection G (CocycleCanonicalFrames.frameData G c) i
    ((CocycleIntrinsicL2Space.equivalence G c).symm a) y k,η y • q y j⁆

def oneIntegrand (i : Index G c) (b : Coefficient G c) (η : Domain → ℝ)
    (q : Domain → Fin 4 → MatrixFiber rank) (y : Domain) : ℝ :=
  ∑ j : Fin 4, ∑ k : Fin 4, (metric (CompactBundleCover.centers i) y)⁻¹ j k*
    inner ℝ (CocycleIntrinsicL2Space.localValue G c i b y j) (η y • q y k)

def curvatureIntegrand (i : Index G c) (a : Coefficient G c) (F : Curvature G c) (η : Domain → ℝ)
    (q : Domain → Fin 4 → MatrixFiber rank) (y : Domain) : ℝ :=
  (1/2 : ℝ)*(∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4,
    ((metric (CompactBundleCover.centers i) y)⁻¹ j k*(metric (CompactBundleCover.centers i) y)⁻¹ l m)*
      inner ℝ (CocycleIntrinsicTwoFormL2Space.localValue G c i F y j l)
        (coordinateOperator G c i a η q y k m))

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem test_coordinates (i : Index G c) (η : Domain → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcompact : HasCompactSupport η) (hU : tsupport η⊆(CompactBundleCover.patches i).U)
    (q : Domain → Fin 4 → MatrixFiber rank) (hq : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun y => q y j))
    (hLie : ∀ y∈tsupport η, ∀ j, q y j∈G.lie) {y : Domain} (hy : y∈(CompactBundleCover.patches i).U)
    (j : Fin 4) :
    BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i) (CompactBundleCover.centers i)
      (test G c i η hη hcompact hU q hq hLie).oneForm y j=η y • q y j :=
  LocalizedSmoothLieTest.coefficients G (CocycleCanonicalFrames.frameData G c) i (CompactBundleCover.centers i)
    η hη hcompact _ _ q hq hLie ((CompactBundleCover.patches i).patch_target hy)
    (CompactBundleCover.frame_domain i hy) j

theorem covariant_coordinates (i : Index G c) (η : Domain → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcompact : HasCompactSupport η) (hU : tsupport η⊆(CompactBundleCover.patches i).U)
    (q : Domain → Fin 4 → MatrixFiber rank) (hq : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun y => q y j))
    (hLie : ∀ y∈tsupport η, ∀ j, q y j∈G.lie) (a : Coefficient G c) :
    ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches i).U, ∀ j k : Fin 4,
      PrincipalCovariantTest.localValue G (CocycleCanonicalFrames.frameData G c)
        ((CocycleIntrinsicL2Space.equivalence G c).symm a) (test G c i η hη hcompact hU q hq hLie) i y j k=
        coordinateOperator G c i a η q y j k :=
  LocalizedCovariantTestFormula.local_covariant_formula G (CocycleCanonicalFrames.frameData G c)
    i η hη hcompact _ _ q hq hLie ((CocycleIntrinsicL2Space.equivalence G c).symm a)

theorem local_metric_distributional {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (hPDE : DistributionalFlow G c a F T) (i : Index G c)
    (η : Domain → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcompact : HasCompactSupport η)
    (hU : tsupport η⊆(CompactBundleCover.patches i).U)
    (q : Domain → Fin 4 → MatrixFiber rank) (hq : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun y => q y j))
    (hLie : ∀ y∈tsupport η, ∀ j, q y j∈G.lie) (θ : ℝ → ℝ) (hθ : Model.IsTimeTest T θ) :
    (∫ t in Icc 0 T,
      (∫ y in tsupport η, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
        oneIntegrand G c i (a t) η q y)*deriv θ t-
      (∫ y in tsupport η, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
        curvatureIntegrand G c i (a t) (F t) η q y)*θ t)=0 := by
  let ψ := test G c i η hη hcompact hU q hq hLie
  have hs : ∀ x∉(chartAt Domain (CompactBundleCover.centers i)).symm '' tsupport η, ψ.oneForm x=0 := by
    intro x hx
    exact LocalizedSmoothLieTest.zero_outside G (CocycleCanonicalFrames.frameData G c) i (CompactBundleCover.centers i)
      η hη hcompact _ _ q hq hLie hx
  have he₁ (b : Coefficient G c) :
      (∫ y in tsupport η, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
        oneCoordinateDensity G c i b ψ y)=
      ∫ y in tsupport η, RiemannianChartVolume.density (CompactBundleCover.centers i) y*oneIntegrand G c i b η q y := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hcompact.measurableSet] with y hy
    simp only [oneCoordinateDensity,oneIntegrand,ψ]
    simp_rw [test_coordinates G c i η hη hcompact hU q hq hLie (hU hy)]
  have he₂ (b : Coefficient G c) (H : Curvature G c) :
      (∫ y in tsupport η, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
        curvatureCoordinateDensity G c i b H ψ y)=
      ∫ y in tsupport η, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
        curvatureIntegrand G c i b H η q y := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hU
      (covariant_coordinates G c i η hη hcompact hU q hq hLie b)] with y hy
    simp only [curvatureCoordinateDensity,curvatureIntegrand,ψ,hy]
  have h := MetricCoordinateWeakEquation.distributional_coordinates G c hPDE i hcompact hU ψ hs θ hθ
  simpa only [he₁,he₂] using h

end
end YangMillsUniqueness.Geometry.LocalizedMetricFlowEquation
