import YangMillsUniqueness.Geometry.GeometricNormalizedNativeComponents

/-! Actual normalized windows use the SAME chart at every radius.
Radius refinements therefore preserve both source and physical-image
inclusion. The actual selected native Hodge core is a strict child;
cutoff inverse supports can be placed in a fixed parent core. -/
namespace YangMillsUniqueness.Geometry.NormalizedWindowRefinement
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Spatial Gauge WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {p q : M} {b : Domain} {r : ℝ}

theorem source_subset (f d : NormalizedChartTransitionWindow.Data p q b r) (h : f.radius≤d.radius) :
    (NormalizedChartTransitionWindow.window f).U⊆(NormalizedChartTransitionWindow.window d).U :=
  ball_subset_ball h

theorem image_subset (f d : NormalizedChartTransitionWindow.Data p q b r) (h : f.radius≤d.radius) :
    (NormalizedChartTransitionWindow.window f).toWindow.image⊆(NormalizedChartTransitionWindow.window d).toWindow.image :=
  Set.image_mono (source_subset f d h)

theorem inverse_image_subset (f d : NormalizedChartTransitionWindow.Data p q b r) {K : Set Domain}
    (hK : K⊆(NormalizedChartTransitionWindow.window f).toWindow.image) :
    (NormalizedChartTransitionWindow.window d).chart.symm '' K⊆(NormalizedChartTransitionWindow.window f).U := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := hK hx
  have hz : (NormalizedChartTransitionWindow.window d).chart.symm x=y := by
    rw [←he]
    exact (NormalizedChartTransitionWindow.window f).chart.left_inv
      ((NormalizedChartTransitionWindow.window f).patch_source hy)
  rw [hz]
  exact hy

theorem core_metric_subset (d : NormalizedChartTransitionWindow.Data p q b r)
    {δ : ℝ} (s : NormalizedTwoFormFluxSmallness.SmallBall q δ) :
    (NormalizedChartTransitionWindow.window (NormalizedCutoffCore.window d s)).U⊆ball (0 : Domain) (s.radius/4) := by
  apply ball_subset_ball
  change NormalizedHodgeCutoff.radius d s/4≤s.radius/4
  have hm : NormalizedHodgeCutoff.radius d s≤s.radius/8 := min_le_right _ _
  linarith [s.positive]

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {rank : ℕ} {T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (d : NormalizedChartTransitionWindow.Data p q b r)

def nativeCore : NormalizedChartTransitionWindow.Data p q b r :=
  NormalizedCutoffCore.window
    (NormalizedInteriorTransitionWindow.inner (NormalizedSmallHodgeWindow.window O d (1/64 : ℝ)))
    (NormalizedTwoFormPrincipalHodge.workingBall q)

theorem nativeCore_radius_lt : (nativeCore O d).radius<d.radius := by
  let a := NormalizedSmallHodgeWindow.window O d (1/64 : ℝ)
  have hi : (NormalizedInteriorTransitionWindow.inner a).radius<a.radius := by
    rw [NormalizedInteriorTransitionWindow.inner_radius]
    linarith [a.positive]
  exact (NormalizedCutoffCore.radius_lt (NormalizedInteriorTransitionWindow.inner a)
    (NormalizedTwoFormPrincipalHodge.workingBall q)).trans
    (hi.trans (NormalizedSmallHodgeWindow.window_radius O d (1/64 : ℝ)))

theorem nativeCore_image_subset :
    (NormalizedChartTransitionWindow.window (nativeCore O d)).toWindow.image⊆
      (NormalizedChartTransitionWindow.window d).toWindow.image :=
  image_subset _ _ (nativeCore_radius_lt O d).le

end
end YangMillsUniqueness.Geometry.NormalizedWindowRefinement
